/* Turns a screenshot of the old Google Sheet lineup into the same grid of cells the Excel and PDF readers make,
   so the importer's own review, name matching and checks do the rest. Pure functions plus a canvas step; the text
   itself is read by the app's on-device reader (Tesseract), which is passed in. Nothing is uploaded.
   Sheet layout: Lineup Spot | Batter Sex | Name | inning 1..n (| counts we ignore). */
(function (root) {
  "use strict";
  const POS = ["P", "C", "1B", "2B", "3B", "SS", "LF", "LC", "RC", "RF"];
  const FIX = { IB: "1B", LB: "1B", TB: "1B", "|B": "1B", "18": "1B", "28": "2B", ZB: "2B", "38": "3B", "5S": "SS", S5: "SS", "55": "SS", $$: "SS", "S$": "SS", "$S": "SS", LE: "LF", RE: "RF", "1F": "LF", IF: "LF", "1C": "LC", IC: "LC", PC: "RC" };
  const TRIM_END = /[▾▼▿⌄˅~_"'`’.,:;|\[\]{}()¥]+$/g;

  /* A cell as a spot: a field position, "EH" for the bench, or "" when it can't be told. */
  function posOf(raw) {
    let t = String(raw || "").toUpperCase().replace(TRIM_END, "").replace(/^[|\[\]{}()]+/, "").trim();
    if (!t) return "";
    if (/^EH/.test(t) || /^E[HN]-?[FM]$/.test(t)) return "EH";
    const tries = [t];
    if (/[VY]$/.test(t) && t.length > 1) tries.push(t.slice(0, -1)); // the dropdown arrow read as a letter
    for (const x of tries) { if (POS.indexOf(x) >= 0) return x; if (FIX[x]) return FIX[x]; }
    return "";
  }
  const isArrow = t => /^[▾▼▿⌄˅vVyY¥~]$/.test(t);
  function sexOf(t) {
    t = String(t || "").replace(/[^A-Za-z]/g, "");
    if (/^f[ea]m?[ao]?l[ea]?$/i.test(t) || /^female$/i.test(t)) return "F";
    if (/^m[ao]?[il1]e$/i.test(t) || /^male$/i.test(t) || /^wale$/i.test(t) || /^vale$/i.test(t)) return "M";
    return "";
  }

  /* ---------- OCR words to lines ---------- */
  const cx = w => (w.x0 + w.x1) / 2;
  function groupLines(words) {
    const ws = words.filter(w => w && String(w.t).trim()).slice().sort((a, b) => (a.y0 + a.y1) - (b.y0 + b.y1));
    const lines = [];
    ws.forEach(w => {
      const cy = (w.y0 + w.y1) / 2, h = Math.max(4, w.y1 - w.y0);
      let r = null;
      for (let i = lines.length - 1; i >= 0 && i >= lines.length - 3; i--) if (Math.abs(lines[i].cy - cy) < Math.max(h, lines[i].h) * 0.55) { r = lines[i]; break; }
      if (!r) { r = { cy: cy, h: h, ws: [] }; lines.push(r); }
      r.ws.push(w); r.cy = r.ws.reduce((s, x) => s + (x.y0 + x.y1) / 2, 0) / r.ws.length; r.h = Math.max(r.h, h);
    });
    lines.forEach(l => l.ws.sort((a, b) => a.x0 - b.x0));
    return lines;
  }

  /* Inning columns from the header numbers 1 2 3 ...; gaps where the reader missed a number are filled by spacing. */
  function findColumns(lines, wanted) {
    let best = null;
    lines.forEach((l, li) => {
      const nums = l.ws.filter(w => /^[1-9]$/.test(String(w.t).trim())).map(w => ({ n: +String(w.t).trim(), x: cx(w) }));
      if (nums.length < 3) return;
      for (let s = 0; s < nums.length; s++) {
        const run = [nums[s]];
        for (let k = s + 1; k < nums.length; k++) {
          const prev = run[run.length - 1];
          if (nums[k].n > prev.n && nums[k].n - prev.n <= 2) run.push(nums[k]); else if (nums[k].n <= prev.n) break;
        }
        if (run.length < 3) continue;
        const step = (run[run.length - 1].x - run[0].x) / (run[run.length - 1].n - run[0].n);
        if (!(step > 0)) continue;
        const ok = run.every(p => Math.abs(run[0].x + (p.n - run[0].n) * step - p.x) < step * 0.3);
        if (ok && (!best || run.length > best.run.length)) best = { li: li, run: run, step: step };
      }
    });
    if (!best) return null;
    const first = best.run[0];
    const last = Math.max(best.run[best.run.length - 1].n, wanted || 0, 3);
    const cols = [];
    for (let n = 1; n <= Math.min(12, last); n++) cols.push(first.x + (n - first.n) * best.step);
    return { header: best.li, cols: cols, step: best.step };
  }

  /* Fallback when the header numbers weren't read: the spot cells in the player rows line up in columns, so find them there. */
  function columnsFromCells(lines, wanted) {
    const data = []; let firstData = -1;
    lines.forEach((l, li) => { const si = l.ws.findIndex(w => sexOf(w.t)); if (si >= 0) { if (firstData < 0) firstData = li; data.push({ l: l, si: si }); } });
    if (data.length < 3) return null;
    const cs = [];
    data.forEach(d => d.l.ws.forEach((w, k) => { if (k > d.si && posOf(w.t)) cs.push(cx(w)); }));
    if (cs.length < 6) return null;
    cs.sort((a, b) => a - b);
    const lo = cs[0], hi = cs[cs.length - 1];
    const gap = wanted > 1 ? Math.max(8, 0.35 * (hi - lo) / (wanted - 1)) : 24;
    let groups = [[cs[0]]];
    for (let i = 1; i < cs.length; i++) { if (cs[i] - cs[i - 1] > gap) groups.push([cs[i]]); else groups[groups.length - 1].push(cs[i]); }
    // a column the sheet really uses has a spot in many rows; stray hits (a name that looks like a spot) are dropped
    groups = groups.filter(g => g.length >= Math.max(2, Math.floor(data.length * 0.25)));
    if (groups.length < 3) return null;
    const mid = g => g.reduce((a, b) => a + b, 0) / g.length;
    let cols = groups.map(mid);
    const first = cols[0], last = cols[cols.length - 1];
    const n = wanted > 0 ? Math.min(12, wanted) : cols.length;
    if (cols.length !== n && n >= 3) { cols = []; for (let i = 0; i < n; i++) cols.push(first + (last - first) * i / (n - 1)); }
    const step = cols.length > 1 ? (cols[cols.length - 1] - cols[0]) / (cols.length - 1) : 60;
    return { header: Math.max(0, firstData - 1), cols: cols, step: step, guessed: true };
  }

  function cleanName(parts) {
    return parts.join(" ").replace(/\s+/g, " ").replace(/\s*,\s*/g, ", ")
      .replace(/^([^\s.,]{2,})\.\s+/, "$1, ") // "Oro. Ruben": the comma read as a period
      .replace(/[\s,.]+$/, "").trim();
  }

  /* words: [{t, x0, y0, x1, y1}] in image pixels. Returns { rows, n, date, opp } like the PDF reader, or null. */
  function wordsToGrid(words, opts) {
    opts = opts || {};
    const lines = groupLines(words);
    let wanted = opts.innings || 0;
    lines.forEach(l => { const m = /\((\d{1,2})\s*Inn/i.exec(l.ws.map(w => w.t).join(" ")); if (m) wanted = +m[1]; });
    const ci = findColumns(lines, wanted) || columnsFromCells(lines, wanted);
    if (!ci) return null;
    const n = ci.cols.length, firstLeft = ci.cols[0] - ci.step / 2, lastRight = ci.cols[n - 1] + ci.step / 2;
    const head = lines[ci.header].ws;
    const hName = head.find(w => /^name$/i.test(String(w.t).trim())), hSex = head.filter(w => /^sex$/i.test(String(w.t).trim()))[0];
    // Names start where the Name column starts: halfway between the end of "Sex" and the start of "Name".
    const nameLeft = hName && hSex ? (hSex.x1 + hName.x0) / 2 : hName ? hName.x0 - ci.step * 0.2 : -Infinity;
    const out = [];
    lines.forEach((l, li) => {
      if (li <= ci.header) return;
      let sex = "", sexW = null; const nameWords = [], pos = [];
      l.ws.forEach(w => {
        const t = String(w.t).trim(), x = cx(w);
        if (x >= firstLeft) {
          if (x > lastRight) return;
          const p = posOf(t); if (!p) return;
          const c = Math.round((x - ci.cols[0]) / ci.step);
          if (c >= 0 && c < n && !pos[c]) pos[c] = p;
          return;
        }
        if (x < nameLeft || nameLeft === -Infinity) {
          const s = sexOf(t); if (s && !sex) { sex = s; sexW = w; return; }
          if (nameLeft !== -Infinity) return; // spot number or stray mark
        }
        if (nameLeft === -Infinity && sexW === null && !sexOf(t)) return; // no header to go by: wait for the sex word
        if (isArrow(t) || /^[\d|\[\]{}()]+$/.test(t)) return;
        nameWords.push(t.replace(/[▾▼▿⌄˅]+$/, ""));
      });
      const real = pos.filter(Boolean).length, name = cleanName(nameWords);
      if (!sex && !(name && real >= 2)) return; // not a lineup row
      const row = [String(out.length + 1), sex === "F" ? "Female" : sex === "M" ? "Male" : "", name];
      for (let i = 0; i < n; i++) row.push(pos[i] || "");
      out.push(row);
    });
    if (!out.length) return null;
    // Header row first, shaped the way the importer looks for it.
    const header = ["Lineup Spot", "Batter Sex", "Name"].concat(Array.from({ length: n }, (_, i) => String(i + 1)));
    return { rows: [header].concat(out), n: n };
  }

  /* ---------- Browser: prepare the picture, read it, build the grid ---------- */
  function decode(file) {
    if (root.createImageBitmap) return root.createImageBitmap(file);
    return new Promise((res, rej) => { const u = URL.createObjectURL(file), im = new Image(); im.onload = () => { URL.revokeObjectURL(u); res(im); }; im.onerror = () => { URL.revokeObjectURL(u); rej(new Error("image")); }; im.src = u; });
  }
  // Small screenshots are scaled up (the reader wants big text); light fills go to white, dark fills to black.
  async function prep(file) {
    const img = await decode(file), w0 = img.width, h0 = img.height;
    if (!(w0 > 40 && h0 > 40)) throw new Error("image");
    const sc = Math.max(1, Math.min(3, 2600 / w0, Math.sqrt(16e6 / (w0 * h0))));
    const w = Math.round(w0 * sc), h = Math.round(h0 * sc);
    const cv = document.createElement("canvas"); cv.width = w; cv.height = h;
    const ctx = cv.getContext("2d", { willReadFrequently: true });
    ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = "high";
    ctx.drawImage(img, 0, 0, w, h); if (img.close) img.close();
    const d = ctx.getImageData(0, 0, w, h), a = d.data; let sum = 0;
    for (let i = 0; i < a.length; i += 4) sum += 0.299 * a[i] + 0.587 * a[i + 1] + 0.114 * a[i + 2];
    const inv = sum / (a.length / 4) < 110; // a dark-mode screenshot: flip it to dark text on light
    for (let i = 0; i < a.length; i += 4) {
      let y = 0.299 * a[i] + 0.587 * a[i + 1] + 0.114 * a[i + 2]; if (inv) y = 255 - y;
      const v = y > 175 ? 255 : y < 90 ? 0 : Math.min(255, Math.round((y - 90) * 3));
      a[i] = a[i + 1] = a[i + 2] = v; a[i + 3] = 255;
    }
    ctx.putImageData(d, 0, 0);
    return cv;
  }
  /* file: an image. getWorker(): promise of a ready Tesseract worker. step(text): progress for the screen. */
  async function read(file, getWorker, opts, step) {
    step = step || function () {};
    step("Preparing the screenshot");
    const cv = await prep(file);
    step("Loading the text reader");
    const wk = await getWorker();
    await wk.setParameters({ tessedit_pageseg_mode: "11", preserve_interword_spaces: "1" });
    step("Reading the screenshot");
    const r = await wk.recognize(cv);
    const words = ((r && r.data && r.data.words) || []).map(w => ({ t: w.text, x0: w.bbox.x0, y0: w.bbox.y0, x1: w.bbox.x1, y1: w.bbox.y1 }));
    if (opts && opts.onWords) opts.onWords(words);
    return wordsToGrid(words, opts);
  }

  const api = { wordsToGrid: wordsToGrid, read: read, posOf: posOf };
  if (typeof module === "object" && module.exports) module.exports = api; else root.SHOTGRID = api;
})(typeof window !== "undefined" ? window : globalThis);
