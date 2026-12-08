/* Reads a lineup out of the team's Google Sheet: a screenshot (OCR, run in the browser) or cells pasted from it.
   Sheet layout: Lineup Spot | Batter Sex | Name | (gap) | inning 1..6 | (gap) | Position Assignments counts. */
(function (root) {
  "use strict";
  const POS = ["P", "C", "1B", "2B", "3B", "SS", "LF", "LC", "RC", "RF"];
  const OCR_BASE = "vendor/tesseract/";

  /* ---------- Tokens ---------- */
  const FIX = { IB: "1B", LB: "1B", TB: "1B", "18": "1B", "|B": "1B", "28": "2B", ZB: "2B", "38": "3B", "5S": "SS", S5: "SS", "55": "SS", $$: "SS", "S$": "SS", "$S": "SS", LE: "LF", RE: "RF", "1F": "LF", IF: "LF", "1C": "LC", IC: "LC" };
  function posOf(raw) {
    let t = String(raw || "").toUpperCase().replace(/[▾▼¥~_"'`’.,:;|\[\]{}()]+$/g, "").replace(/^[|\[\]{}()]+/g, "").trim();
    if (!t) return null;
    if (/^EH/.test(t) || /^EN-?[FM]/.test(t)) return "EH";
    const tries = [t];
    if (/[VY]$/.test(t)) tries.push(t.slice(0, -1));
    for (const x of tries) {
      if (POS.indexOf(x) >= 0) return x;
      if (FIX[x]) return FIX[x];
    }
    return null;
  }
  const isArrow = t => /^[▾▼vVyY¥~]$/.test(t);
  const sexOf = t => /^(fe|fa|fo)?ma?le?$/i.test(t) || /^[wvm]a[il1]e$/i.test(t) ? (/^f/i.test(t) ? "F" : "M") : null;

  /* ---------- Pasted cells (tab separated, straight from Sheets) ---------- */
  function parseText(text) {
    const lines = String(text || "").replace(/\r/g, "").split("\n").filter(l => l.trim());
    const rows = [];
    let innings = 0;
    lines.forEach(line => {
      const c = line.split("\t").map(s => s.trim());
      const si = c.findIndex(x => /^(male|female)$/i.test(x));
      if (si < 0) return;
      const sex = /^f/i.test(c[si]) ? "F" : "M";
      const name = c[si + 1] || "";
      const rest = c.slice(si + 2);
      while (rest.length && !rest[0] && !posOf(rest[1] || "") && rest.length > 6) rest.shift();
      if (rest.length && !rest[0] && rest.length > 6) rest.shift();
      const pos = [];
      for (let k = 0; k < rest.length && pos.length < 12; k++) {
        const v = rest[k];
        if (/^\d+$/.test(v)) break;
        pos.push(v ? posOf(v) || "" : "");
      }
      while (pos.length && !pos[pos.length - 1]) pos.pop();
      innings = Math.max(innings, pos.length);
      rows.push({ sex: sex, name: name, pos: pos });
    });
    return { rows: rows, innings: innings };
  }

  /* ---------- OCR words to rows ---------- */
  function groupRows(words) {
    const ws = words.filter(w => w.t && w.t.trim()).slice().sort((a, b) => (a.y0 + a.y1) - (b.y0 + b.y1));
    const rows = [];
    ws.forEach(w => {
      const cy = (w.y0 + w.y1) / 2; const h = Math.max(4, w.y1 - w.y0);
      let r = null;
      for (let i = rows.length - 1; i >= 0 && i >= rows.length - 3; i--) if (Math.abs(rows[i].cy - cy) < Math.max(h, rows[i].h) * 0.55) { r = rows[i]; break; }
      if (!r) { r = { cy: cy, h: h, ws: [] }; rows.push(r); }
      r.ws.push(w); r.cy = r.ws.reduce((s, x) => s + (x.y0 + x.y1) / 2, 0) / r.ws.length; r.h = Math.max(r.h, h);
    });
    rows.forEach(r => r.ws.sort((a, b) => a.x0 - b.x0));
    return rows;
  }
  const cx = w => (w.x0 + w.x1) / 2;

  /* Inning columns from the header row "1 2 3 4 5 6", spacing filled in where OCR missed a number. */
  function findColumns(rows, wanted) {
    let best = null;
    rows.forEach((r, ri) => {
      const nums = r.ws.filter(w => /^[1-9]$/.test(w.t.trim())).map(w => ({ n: +w.t.trim(), x: cx(w) }));
      if (nums.length < 3) return;
      // keep the longest run of increasing labels with steady spacing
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
        if (ok && (!best || run.length > best.run.length)) best = { ri: ri, run: run, step: step };
      }
    });
    if (!best) return null;
    const first = best.run[0];
    const lastLabel = Math.max(best.run[best.run.length - 1].n, wanted || 0);
    const cols = [];
    for (let n = 1; n <= lastLabel; n++) cols.push(first.x + (n - first.n) * best.step);
    return { headerRow: best.ri, cols: cols, step: best.step };
  }

  function parseWords(words, opts) {
    opts = opts || {};
    const rows = groupRows(words);
    let wanted = opts.innings || 0;
    rows.forEach(r => { const m = /\((\d{1,2})\s*Inn/i.exec(r.ws.map(w => w.t).join(" ")); if (m) wanted = +m[1]; });
    const colInfo = findColumns(rows, wanted);
    const out = [];
    rows.forEach((r, ri) => {
      if (colInfo && ri <= colInfo.headerRow) return;
      const sexIdx = r.ws.findIndex(w => sexOf(w.t.trim()));
      if (sexIdx < 0) return;
      const sex = sexOf(r.ws[sexIdx].t.trim());
      const sexRight = r.ws[sexIdx].x1;
      const firstColLeft = colInfo ? colInfo.cols[0] - colInfo.step / 2 : Infinity;
      const nameWords = []; const pos = [];
      const lastColRight = colInfo ? colInfo.cols[colInfo.cols.length - 1] + colInfo.step / 2 : Infinity;
      let seq = colInfo ? null : [];
      r.ws.forEach((w, k) => {
        if (k <= sexIdx) return;
        const t = w.t.trim(); const x = cx(w);
        if (colInfo && x >= firstColLeft) {
          if (x > lastColRight) return;
          const p = posOf(t); if (!p) return;
          const c = Math.round((x - colInfo.cols[0]) / colInfo.step);
          if (c >= 0 && c < colInfo.cols.length && !pos[c]) pos[c] = p;
          return;
        }
        if (x <= sexRight) return;
        if (seq) {
          const p = posOf(t);
          if (p && (nameWords.length || seq.length)) { if (seq.length < 12) seq.push(p); return; }
          if (seq.length) return;
        }
        if (isArrow(t) || /^[\d|\[\]{}()]+$/.test(t)) return;
        nameWords.push(t.replace(/[▾▼]+$/, ""));
      });
      if (seq) seq.forEach((p, i) => { pos[i] = p; });
      const n = colInfo ? colInfo.cols.length : pos.length;
      const arr = []; for (let i = 0; i < n; i++) arr.push(pos[i] || "");
      const name = nameWords.join(" ").replace(/\s+/g, " ").replace(/\s*,\s*/g, ", ").replace(/^([^\s.,]{2,})\.\s+/, "$1, ").replace(/[\s,.]+$/, "").trim();
      out.push({ sex: sex, name: name, pos: arr });
    });
    return { rows: out, innings: colInfo ? colInfo.cols.length : out.reduce((m, r) => Math.max(m, r.pos.length), 0), columns: !!colInfo };
  }

  /* ---------- Image prep + OCR (browser only) ---------- */
  function loadScript(src) {
    return new Promise((res, rej) => { const s = document.createElement("script"); s.src = src; s.onload = res; s.onerror = () => rej(new Error("Couldn't load the text reader.")); document.head.appendChild(s); });
  }
  let libP = null;
  function lib() {
    if (!libP) libP = (root.Tesseract ? Promise.resolve() : loadScript(OCR_BASE + "tesseract.min.js")).then(() => root.Tesseract).catch(e => { libP = null; throw e; });
    return libP;
  }
  function decode(file) {
    if (root.createImageBitmap) return root.createImageBitmap(file);
    return new Promise((res, rej) => { const u = URL.createObjectURL(file); const im = new Image(); im.onload = () => { URL.revokeObjectURL(u); res(im); }; im.onerror = () => { URL.revokeObjectURL(u); rej(new Error("That file isn't an image.")); }; im.src = u; });
  }
  /* Scale small screenshots up (OCR wants big text), gray them, and push light fills to white. */
  async function prep(file) {
    const img = await decode(file);
    const w0 = img.width, h0 = img.height;
    const scale = Math.max(1, Math.min(3, 2600 / w0, 16e6 / (w0 * h0)));
    const w = Math.round(w0 * scale), h = Math.round(h0 * scale);
    const cv = document.createElement("canvas"); cv.width = w; cv.height = h;
    const ctx = cv.getContext("2d", { willReadFrequently: true });
    ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = "high";
    ctx.drawImage(img, 0, 0, w, h);
    if (img.close) img.close();
    const d = ctx.getImageData(0, 0, w, h); const a = d.data;
    for (let i = 0; i < a.length; i += 4) {
      const y = 0.299 * a[i] + 0.587 * a[i + 1] + 0.114 * a[i + 2];
      const v = y > 175 ? 255 : y < 90 ? 0 : Math.round((y - 90) * 3);
      a[i] = a[i + 1] = a[i + 2] = v > 255 ? 255 : v; a[i + 3] = 255;
    }
    ctx.putImageData(d, 0, 0);
    return cv;
  }
  async function readImage(file, opts, onStep) {
    opts = opts || {};
    const step = onStep || function () {};
    step("Loading the text reader");
    const T = await lib();
    const worker = await T.createWorker("eng", 1, {
      workerPath: OCR_BASE + "worker.min.js", corePath: OCR_BASE, langPath: OCR_BASE, workerBlobURL: false,
      logger: m => { if (m && m.status === "recognizing text") step("Reading the screenshot", m.progress); }
    });
    try {
      step("Preparing the image");
      const cv = await prep(file);
      await worker.setParameters({ tessedit_pageseg_mode: "11", preserve_interword_spaces: "1" });
      step("Reading the screenshot", 0);
      const r = await worker.recognize(cv);
      const words = (r.data.words || []).map(w => ({ t: w.text, x0: w.bbox.x0, y0: w.bbox.y0, x1: w.bbox.x1, y1: w.bbox.y1, c: w.confidence }));
      return parseWords(words, opts);
    } finally { worker.terminate(); }
  }

  /* ---------- Matching names to the roster ---------- */
  const norm = s => String(s || "").toLowerCase().normalize("NFKD").replace(/\p{M}/gu, "").replace(/[^a-z ]+/g, " ").replace(/\s+/g, " ").trim();
  function lev(a, b) {
    if (a === b) return 0; if (!a.length) return b.length; if (!b.length) return a.length;
    let prev = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) {
      const cur = [i];
      for (let j = 1; j <= b.length; j++) cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
      prev = cur;
    }
    return prev[b.length];
  }
  const sim = (a, b) => { const m = Math.max(a.length, b.length); return m ? 1 - lev(a, b) / m : 0; };
  function forms(name) {
    const s = String(name || "").trim(); const i = s.indexOf(",");
    const first = i >= 0 ? s.slice(i + 1) : s.split(/\s+/)[0];
    const last = i >= 0 ? s.slice(0, i) : s.split(/\s+/).slice(1).join(" ");
    const f = norm(first), l = norm(last);
    return { full: [norm(f + " " + l), norm(l + " " + f)], first: f, last: l };
  }
  /* players: [{id, name, sex}]. Returns the best id with a score 0..1, or null. */
  function matchName(text, players, sex, taken) {
    const t = norm(text); if (!t || t.length < 2) return null;
    let best = null;
    players.forEach(p => {
      if (taken && taken.has(p.id)) return;
      const f = forms(p.name);
      let s = Math.max(sim(t, f.full[0]), sim(t, f.full[1]));
      if (f.first && t === f.first) s = Math.max(s, 0.86);
      if (f.first && f.last && t.indexOf(" ") < 0) s = Math.max(s, sim(t, f.first) * 0.9, sim(t, f.last) * 0.85);
      if (sex && p.sex && p.sex !== "U" && p.sex !== sex) s -= 0.08;
      if (!best || s > best.s) best = { id: p.id, s: s };
    });
    return best && best.s >= 0.6 ? best : null;
  }
  function matchAll(rows, players) {
    // greedy by confidence so two rows never take the same player
    const cand = rows.map((r, i) => ({ i: i, m: matchName(r.name, players, r.sex) })).filter(x => x.m).sort((a, b) => b.m.s - a.m.s);
    const taken = new Set(); const res = rows.map(() => null);
    cand.forEach(c => {
      let m = c.m;
      if (taken.has(m.id)) m = matchName(rows[c.i].name, players, rows[c.i].sex, taken);
      if (m) { taken.add(m.id); res[c.i] = m; }
    });
    return res;
  }

  const api = { parseText: parseText, parseWords: parseWords, readImage: readImage, matchName: matchName, matchAll: matchAll, posOf: posOf };
  if (typeof module === "object" && module.exports) module.exports = api; else root.SHEETIMPORT = api;
})(typeof window !== "undefined" ? window : globalThis);
