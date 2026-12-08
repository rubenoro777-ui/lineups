
/*ALG-START*/
// Pure lineup algorithms: no DOM, no app state. Shared by the page and its tests.
const ALG = (function () {
  const FIELD = ["P", "C", "1B", "2B", "3B", "SS", "LF", "LC", "RC", "RF"];
  const isField = p => FIELD.indexOf(p) >= 0;
  const OPEN = { RC: 0, LC: 1, RF: 2, LF: 3, "2B": 5, "1B": 6, "3B": 6, SS: 7, C: 8, P: 9 };

  // Min-cost assignment for a square cost matrix; returns row -> column.
  function hungarian(cost) {
    const n = cost.length, INF = 1e15;
    const u = new Array(n + 1).fill(0), v = new Array(n + 1).fill(0), p = new Array(n + 1).fill(0), way = new Array(n + 1).fill(0);
    for (let i = 1; i <= n; i++) {
      p[0] = i; let j0 = 0;
      const minv = new Array(n + 1).fill(INF), used = new Array(n + 1).fill(false);
      do {
        used[j0] = true; const i0 = p[j0]; let delta = INF, j1 = 0;
        for (let j = 1; j <= n; j++) {
          if (used[j]) continue;
          const cur = cost[i0 - 1][j - 1] - u[i0] - v[j];
          if (cur < minv[j]) { minv[j] = cur; way[j] = j0; }
          if (minv[j] < delta) { delta = minv[j]; j1 = j; }
        }
        for (let j = 0; j <= n; j++) { if (used[j]) { u[p[j]] += delta; v[j] -= delta; } else minv[j] -= delta; }
        j0 = j1;
      } while (p[j0] !== 0);
      do { const j1 = way[j0]; p[j0] = p[j1]; j0 = j1; } while (j0);
    }
    const ans = new Array(n).fill(-1);
    for (let j = 1; j <= n; j++) if (p[j]) ans[p[j] - 1] = j - 1;
    return ans;
  }

  // Keep men in their order and women in theirs; pull a woman up only when needed so no run of men passes `max`.
  // With `wrap`, the run from the bottom of the order back to the top counts too.
  function spaceOrder(items, isMan, max, wrap) {
    const men = items.filter(isMan), wom = items.filter(x => !isMan(x));
    if (!men.length || !wom.length) return items.slice();
    const at = new Map(items.map((x, i) => [x, i]));
    const feas = (Ml, Wl, r, lead, L) => {
      if (r > max) return false;
      if (!wrap) return Ml <= (max - r) + Wl * max;
      if (lead) return Wl >= 1 && Ml <= Wl * max - r;
      return Ml <= (max - r) + Wl * max - L;
    };
    // Too few women to keep every run within `max`: spread the men as evenly as possible (e.g. 10 men and 3 women
    // make runs of 4, 3 and 3) instead of letting one long run build up. Men and women keep their own order.
    if (!feas(men.length, wom.length, 0, true, 0)) {
      const W = wom.length, slots = wrap ? W : W + 1, base = Math.floor(men.length / slots), extra = men.length % slots;
      const out = []; let a = 0;
      for (let k = 0; k < slots; k++) { const len = base + (k < extra ? 1 : 0); for (let j = 0; j < len; j++) out.push(men[a++]); if (k < W) out.push(wom[k]); }
      return out;
    }
    const res = []; let mi = 0, wi = 0, r = 0, lead = true, L = 0;
    while (mi < men.length || wi < wom.length) {
      const m = men[mi], w = wom[wi];
      const Ml = men.length - mi, Wl = wom.length - wi;
      const canM = m !== undefined && feas(Ml - 1, Wl, r + 1, lead, L);
      const canW = w !== undefined && feas(Ml, Wl - 1, 0, false, lead ? r : L);
      const preferW = w !== undefined && (m === undefined || at.get(w) < at.get(m));
      let takeW = preferW ? (canW || !canM) : (!canM && canW);
      if (m === undefined) takeW = true;
      if (w === undefined) takeW = false;
      if (takeW) { if (lead) { L = r; lead = false; } res.push(w); wi++; r = 0; }
      else { res.push(m); mi++; r++; }
    }
    return res;
  }

  // Runs of men longer than `max`; each run is a list of order indexes.
  function spacingRuns(isManArr, max, wrap) {
    const n = isManArr.length;
    if (!n || isManArr.every(Boolean) || !isManArr.some(Boolean)) return [];
    const start = wrap ? (isManArr.indexOf(false) + 1) % n : 0;
    const runs = []; let run = [];
    for (let c = 0; c < n; c++) {
      const i = (start + c) % n;
      if (isManArr[i]) run.push(i); else { if (run.length > max) runs.push(run); run = []; }
    }
    if (run.length > max) runs.push(run);
    return runs;
  }

  // What each player has done in earlier games, newest weighted most (each older game counts 0.8x).
  // games: [{id, date, order:[{p, pos[]}]}]. Only games dated before `before` count.
  function learn(games, before, excludeId) {
    const list = games.filter(g => g.id !== excludeId && g.date && (!before || g.date < before)).sort((a, b) => b.date.localeCompare(a.date));
    const H = {};
    list.forEach((g, k) => {
      const w = Math.pow(0.8, k), n = g.order.length;
      g.order.forEach((e, idx) => {
        const h = H[e.p] || (H[e.p] = { pos: {}, raw: {}, tot: 0, sit: 0, spot: 0, spotW: 0, games: 0 });
        h.games++; h.spot += w * (n > 1 ? idx / (n - 1) : 0.5); h.spotW += w;
        e.pos.forEach(p => { if (isField(p)) { h.pos[p] = (h.pos[p] || 0) + w; h.raw[p] = (h.raw[p] || 0) + 1; h.tot += w; } else if (p === "EH") h.sit += w; });
      });
    });
    Object.keys(H).forEach(id => {
      const h = H[id]; h.share = {};
      Object.keys(h.pos).forEach(q => { h.share[q] = h.pos[q] / h.tot; });
      h.conf = Math.min(1, h.tot / 10);
      h.sitPct = h.sit + h.tot ? h.sit / (h.sit + h.tot) : 0;
      h.avgSpot = h.spotW ? h.spot / h.spotW : 0.5;
    });
    const ids = Object.keys(H).filter(id => H[id].conf >= 0.3);
    const meanSit = ids.length ? ids.reduce((a, id) => a + H[id].sitPct, 0) / ids.length : 0;
    return { games: list.length, last: list.length ? list[0].date : "", H: H, recent: list.slice(0, 3).map(g => new Set(g.order.map(e => e.p))), meanSit: meanSit };
  }
  // Playing time a player is owed going into a game (Normal and Easy only): +1 for missing the last game, +0.6 and +0.4
  // for the two before, plus how far their season sit share runs above the team's (each 10 points over = +0.5).
  function owed(L, id) {
    if (!L || !L.recent) return 0;
    let o = 0; [1, 0.6, 0.4].forEach((w, k) => { if (L.recent[k] && !L.recent[k].has(id)) o += w; });
    const h = L.H[id]; if (h) o += 5 * (h.sitPct - L.meanSit) * h.conf;
    return Math.max(-1.5, Math.min(3, o));
  }

  // Depth chart: for each spot, the players tagged ★ or ✓ there, in order. The captain's saved order comes first (saved[q],
  // player ids); anyone else tagged there follows, ★ before ✓, then the captain's fielding rating, then most innings played
  // there (recent games count more).
  // players: [{id, tags: {q: "S"|"R"|...}, w: {q: weighted innings}, exp}]
  function depthChart(players, saved) {
    const out = {};
    FIELD.forEach(q => {
      const ok = players.filter(p => p.tags && (p.tags[q] === "S" || p.tags[q] === "R"));
      const byId = new Map(ok.map(p => [p.id, p])); const mine = ((saved && saved[q]) || []).filter(id => byId.has(id));
      const rest = ok.filter(p => mine.indexOf(p.id) < 0).sort((a, b) => (a.tags[q] === "S" ? 0 : 1) - (b.tags[q] === "S" ? 0 : 1) || (b.exp || 0) - (a.exp || 0) || ((b.w && b.w[q]) || 0) - ((a.w && a.w[q]) || 0) || (a.id < b.id ? -1 : 1));
      out[q] = mine.concat(rest.map(p => p.id));
    });
    return out;
  }
  // How good a player is at a spot, 0 to 5. A rating set on the player (x.rate) wins; otherwise the listed order sets it
  // (1st = 5, 2nd = 4, 3rd = 3, later = 2) and saved games adjust it: a spot they really play counts as 4+, and a listed
  // backup spot they have hardly ever played drops to 2. A spot that is neither listed nor played is 0.
  function skillOf(x, q) {
    if (x.rate && x.rate[q]) return x.rate[q];
    const r = x.positions.indexOf(q); const h = x.hist && x.hist.conf >= 0.5 ? (x.hist.share[q] || 0) : -1;
    if (r < 0) return !x.positions.length ? 2 : h >= 0.25 ? 4 : h >= 0.1 ? 2 : 0;
    let s = [5, 4, 3, 2][Math.min(r, 3)];
    if (r >= 1 && h >= 0.25) s = Math.max(s, 4);
    if (r >= 2 && h >= 0 && h < 0.1) s = Math.min(s, 2);
    return s;
  }
  // Cost of a skill level when nothing level-specific is set: index = skill 0..5.
  const SK_DEFAULT = [8, 8, 4.5, 3.5, 2.5, 0];
  // Cost of putting player x at position q in inning i (lower is better).
  // The spot rating decides most of it (see skillOf); experience, past games and variety adjust it.
  function posCost(x, q, i, o) {
    if (x.dnp.indexOf(q) >= 0) return 1e6;
    // Captain's call (⚑): never chosen on its own. Only when nothing else fills the spot, and then before an Off spot.
    if (x.call && x.call.indexOf(q) >= 0) return 5e5;
    const r = x.positions.indexOf(q); const sk = skillOf(x, q); const listed = r >= 0 || !!(x.rate && x.rate[q]);
    const prog = o.n > 1 ? i / (o.n - 1) : 0;
    // Core players play their ★ Primary spot in the last 2 innings, unless the captain lets them move (cflex).
    if (o.cw && x.core && !x.cflex && o.n >= 4 && i >= o.n - 2 && sk < 5) return 20000 + (o.sk || SK_DEFAULT)[sk];
    let c = (o.sk || SK_DEFAULT)[sk];
    // Normal games: the later the inning, the more everyone is held to their best spots.
    if (o.lateP && sk < 5) c *= 1 + o.lateP * prog;
    const bq = sk < 5 && o.pq != null ? o.pq : 1;
    // ew: how much experience wins a contested spot. hw: how much past games pull a player back to the
    // same spot (negative = whoever played it most gives others a turn).
    const ew = o.ew != null ? o.ew : 1;
    if (x.sub) c += 2.5;
    if (listed) c -= 0.6 * ew * x.exp * bq;
    // o.hm: a player 1st on today's depth chart at a spot (their home) is the last one moved off it, and the better
    // their rating the more it costs, so a second shortstop goes to the outfield before the first one does.
    if (o.hm && x.drk) { const home = FIELD.filter(h => x.drk[h] === 0); if (home.length && home.indexOf(q) < 0) c += o.hm * Math.max(0.25, (x.exp - 3) * (x.exp - 3)); }
    if ((q === "P" || q === "SS" || q === "C") && listed) c -= 0.3 * ew * x.exp * bq; // a bonus for listed spots only: an unlisted catcher is never a good idea just because he is experienced
    if (x.hist && o.histW) c -= (o.hw != null ? o.hw : 1) * o.histW * x.hist.conf * (x.hist.share[q] || 0);
    // Variety: random nudge so Auto-fill gives a different mix each time; staying put matters less too.
    const v = o.variety || 0;
    if (i > 0 && x.pos[i - 1] === q) c -= 2.5 * (o.stick != null ? o.stick : v ? 0.4 : 1);
    // Sharing (easy games): each inning already played at a spot costs more while someone else here lists it,
    // and a player who hasn't had their usual spot yet this game gets first call on it.
    if (o.share) {
      let k = 0; for (let j = 0; j < i; j++) if (x.pos[j] === q) k++;
      const others = ((o.listers && o.listers[q]) || 0) - (listed ? 1 : 0);
      if (others > 0) c += o.share * k;
      if (r === 0 && k === 0) c -= o.turn || 0;
    }
    // Depth chart: 2nd (among the players here today) costs o.dw, 3rd or lower twice that.
    if (o.dw && x.drk && x.drk[q] > 0) c += o.dw * Math.min(2, x.drk[q]);
    // Women rotate: each inning a woman has played a spot costs more while another woman on the field
    // has it as ★ or ✓ too, so the women trade their shared spots instead of holding one all game.
    if (o.wsh && x.sex === "F" && o.wlisters) {
      let k = 0; for (let j = 0; j < i; j++) if (x.pos[j] === q) k++;
      const others = (o.wlisters[q] || 0) - (skillOf(x, q) >= 4 ? 1 : 0);
      if (others > 0) c += o.wsh * k;
    }
    // "Core" players (experience 4+) get a much smaller nudge so they stay near their usual spots.
    if (v) c += v * Math.random() * (o.core && x.exp >= 4 ? 0.25 : 1);
    return c;
  }

  // Rebuild innings `from`..n-1 in place. rows: {pos[], sex, inj, maxInn, exp, positions[], dnp[], idx}.
  // Innings before `from` stay as they are; "OUT" (left the game) is never touched.
  function planDefense(rows, o) {
    const n = o.n, menMax = Math.max(0, 10 - o.minW);
    rows.forEach(x => { for (let i = o.from; i < n; i++) if (x.pos[i] !== "OUT") x.pos[i] = ""; });
    // Level games plan each player's total sits first (Q), then place them inning by inning. Q goes out one bench seat at
    // a time to whoever is cheapest to sit (subs first, then the level's mix of fairness and experience), with a hard cap
    // (o.cap) on any healthy regular. If the roster is too big for the cap, it rises to the smallest value that works.
    const fw = o.fw != null ? o.fw : 0.5; const ev = x => fw * x.exp + (1 - fw) * (x.bexp != null ? x.bexp : x.exp);
    // Starters: the best ten from the depth chart for the last inning (tags first, then depth order, enough women).
    // They finish the game; on Tough the rest take the sits first. Core and late-game players are picked first, so the
    // players who finish never outnumber the spots (that would force someone into a 4th sit).
    let starters = null;
    if (rows.some(x => x.drk)) {
      const last = n - 1, E = rows.filter(x => x.pos[last] !== "OUT" && x.inj === "healthy");
      const W = E.filter(x => x.sex === "F"), M = E.filter(x => x.sex !== "F");
      const f = Math.min(10, W.length + Math.min(M.length, menMax)), sN = E.length - f, reqW = Math.min(o.minW, W.length);
      const lo = Math.max(0, M.length - menMax, sN - (W.length - reqW));
      const fc = (x, q) => { if (x.dnp.indexOf(q) >= 0 || (x.call && x.call.indexOf(q) >= 0)) return 1e6; const k = skillOf(x, q); const r = x.drk && x.drk[q] >= 0 ? x.drk[q] : 6; return (k >= 5 ? 0 : k === 4 ? 3 : k === 3 ? 40 : 1e4) + 10 * r - ((o.cw && x.core) || (o.lgw && x.lg) ? 500 : 0); };
      const cost = E.map(x => FIELD.map(q => fc(x, q)).concat(Array.from({ length: sN }, (_, b) => (b < lo && x.sex === "F") ? 1e7 : 0)));
      for (let d = f; d < 10; d++) cost.push(FIELD.map(() => 0).concat(Array(sN).fill(1e7)));
      const asg = hungarian(cost); starters = new Set(E.filter((x, r) => asg[r] < 10));
    }
    // Who finishes the game (o.fin): the depth chart starters (o.stw / o.fst), or with no depth chart players rated 3.5+.
    const finOf = x => !!o.fin && ((o.cw && x.core) || (o.lgw && x.lg) || ((o.stw || o.fst) && starters ? starters.has(x) : ev(x) >= 3.5));
    // Players who will have to sit the last inning anyway (everyone else there finishes): one of their planned sits
    // is held for it, so it isn't spent earlier and then topped up.
    const held = new Set();
    if (o.fin && n - 1 >= o.from) {
      const pr = rows.filter(x => x.pos[n - 1] !== "OUT" && x.inj === "healthy"), nf = pr.filter(x => !finOf(x));
      const w = rows.filter(x => x.pos[n - 1] !== "OUT" && x.inj !== "batonly" && x.sex === "F").length, all = rows.filter(x => x.pos[n - 1] !== "OUT" && x.inj !== "batonly").length;
      const sL = Math.max(0, all - Math.min(10, w + Math.min(all - w, menMax))), wCan = Math.max(0, w - Math.min(o.minW, w));
      const nfM = nf.filter(x => x.sex !== "F"), nfW = nf.filter(x => x.sex === "F");
      if (nfM.length && nfM.length <= sL - Math.min(nfW.length, wCan)) nfM.forEach(x => held.add(x));
    }
    let capN = null, Q = null;
    if (o.cap != null && o.sfair != null) {
      const pool = rows.filter(x => x.inj === "healthy" || x.sub), avail = new Map(pool.map(x => [x, 0]));
      const sat0 = x => { let c = 0; for (let k = 0; k < o.from; k++) if (x.pos[k] === "EH") c++; return c; };
      let seats = 0, wSeats = 0;
      for (let i = o.from; i < n; i++) {
        const pr = rows.filter(x => x.pos[i] !== "OUT" && x.inj !== "batonly"); const w = pr.filter(x => x.sex === "F").length;
        seats += Math.max(0, pr.length - Math.min(10, w + Math.min(pr.length - w, menMax))); wSeats += Math.max(0, w - Math.min(o.minW, w));
        pr.forEach(x => { if (avail.has(x)) avail.set(x, avail.get(x) + 1); });
      }
      // Injured players with an innings limit take some seats themselves.
      rows.filter(x => x.inj === "limited").forEach(x => {
        let fd = 0, av = 0; for (let k = 0; k < n; k++) { if (k < o.from && isField(x.pos[k])) fd++; if (k >= o.from && x.pos[k] !== "OUT") av++; }
        const t = Math.max(0, av - Math.max(0, x.maxInn - fd)); seats -= t; if (x.sex === "F") wSeats -= t;
      });
      const reg = pool.filter(x => !x.sub), subSeats = pool.filter(x => x.sub).reduce((a, x) => a + avail.get(x), 0);
      const past = reg.reduce((a, x) => a + sat0(x), 0);
      capN = Math.max(o.cap, Math.ceil(Math.max(0, seats + past - subSeats) / Math.max(1, reg.length)));
      Q = new Map(pool.map(x => [x, sat0(x)])); const plan = new Map(pool.map(x => [x, 0]));
      const jit = new Map(pool.map(x => [x, (o.variety ? o.variety * 0.8 * Math.random() : 0) - x.idx * 0.01]));
      const pri = x => {
        const k = Q.get(x), e = ev(x);
        if (x.sub) return -1e5 + k;
        let c = o.sfair * k + o.sexp * e + o.capw * Math.max(0, k - o.maxSits + 1) + 5000 * Math.max(0, k - capN + 1) + (o.lowb && e < 3 ? o.lowb * (3 - e) : 0);
        if (x.hist && o.histW && !o.sexp) c += (o.hs != null ? o.hs : 14) * x.hist.sitPct * x.hist.conf;
        if (o.ow) c += o.ow * (x.owed || 0);
        if (o.stw && starters && starters.has(x)) c += o.stw;
        // o.cw: core players (the captain's must-haves on defense) take fewer of the planned sits.
        // Core players take 1 sit, 2 at most (the quota only; they never sit back-to-back, see the bench cost).
        if (o.cw && x.core) c += k < 1 ? -1e4 : k >= 2 ? 5000 : o.cw;
        // o.nw: players new in the last couple of games take fewer sits (the captain's Auto-fill option).
        if (o.nw && x.isnew) c += o.nw;
        return c + jit.get(x);
      };
      // Last-inning sits that are certain (see held) are booked first; the rest of the plan fills the earlier innings.
      held.forEach(x => { if (Q.has(x) && plan.get(x) < avail.get(x) && seats > 0) { Q.set(x, Q.get(x) + 1); plan.set(x, plan.get(x) + 1); seats--; } });
      let ws = 0;
      for (let t = 0; t < seats; t++) {
        let best = null, bc = Infinity;
        pool.forEach(x => { if (plan.get(x) >= avail.get(x) || (x.sex === "F" && ws >= wSeats)) return; const c = pri(x); if (c < bc) { bc = c; best = x; } });
        if (!best) break;
        Q.set(best, Q.get(best) + 1); plan.set(best, plan.get(best) + 1); if (best.sex === "F") ws++;
      }
    }
    for (let i = o.from; i < n; i++) {
      const R = n - i;
      const fielded = x => { let c = 0; for (let k = 0; k < i; k++) if (isField(x.pos[k])) c++; return c; };
      const sat = x => { let c = 0; for (let k = 0; k < i; k++) if (x.pos[k] === "EH") c++; return c; };
      const present = rows.filter(x => x.pos[i] !== "OUT");
      const E = present.filter(x => x.inj !== "batonly" && !(x.inj === "limited" && fielded(x) >= x.maxInn));
      present.forEach(x => { if (E.indexOf(x) < 0) x.pos[i] = "EH"; });
      const W = E.filter(x => x.sex === "F"), M = E.filter(x => x.sex !== "F");
      const f = Math.min(10, W.length + Math.min(M.length, menMax));
      const s = E.length - f;
      const reqW = Math.min(o.minW, W.length);
      // `lo` bench seats are men-only so no more than menMax men field; the other s - lo seats
      // never exceed the women who can sit, so reqW women always field.
      const lo = Math.max(0, M.length - menMax, s - (W.length - reqW));
      // Cost of sitting this inning: fairness first (each earlier sit costs 10, a sit past the
      // bench max costs 1000), then position fit decides between equally fair choices.
      const benchCost = x => {
        const prev = i > 0 && x.pos[i - 1] === "EH";
        if (x.inj === "limited") {
          const need = R - (x.maxInn - fielded(x));
          if (need >= R) return -1e4;
          if (need > 0) return -(30 * need / R) + (prev ? 20 : 0);
        }
        const ss = sat(x);
        // Level-driven model (see LEVELS): sit weight per past sit, experience weight, a soft cap past the bench max,
        // a lean toward sitting subs, and extra playing time for players rated under 3.
        // Planned sits (Q): a player sits when their plan says so. Players still owed as many sits as innings left
        // must sit; the rest lean by level: o.late > 0 rests the better players early so they finish the game.
        if (Q && Q.has(x)) {
          const left = Q.get(x) - ss, e = ev(x), prog = n > 1 ? i / (n - 1) : 0;
          // Better players (o.late, rating over 3) take their planned sits in the first half; one they haven't used
          // by then is dropped, so they are never forced out late.
          // o.fin: players who finish the game take their sits before the last inning. On Tough (o.stw) that's the depth chart
          // starters; otherwise players rated 3.5+ (fielding counts most).
          const early = (o.late && e > 3) || (o.lgw && x.lg), fin = finOf(x), H = Math.ceil(n / 2), hold = held.has(x) && i < n - 1 ? 1 : 0;
          const cor = !!(o.cw && x.core), cwin = n >= 4 ? n - 2 : n - 1, lwin = H + (o.lgw && x.lg && n >= 5 ? 1 : 0);
          const D = cor ? (early ? Math.min(cwin, lwin) : cwin) - i : early ? lwin - i : fin ? n - 1 - i : R - hold; const leftE = left - hold;
          const shape = (o.late ? o.late * (e - 3) * (2 * prog - 1) : 0) + (o.lgw && x.lg ? o.lgw * (2 * prog - 1) : 0) + (fin && i === n - 1 ? o.fin : 0);
          // A sit beyond the plan goes first to whoever is over their plan least and owed the least time.
          if (leftE <= 0 || D <= 0) return 300 + shape + 20 * Math.max(0, -leftE) + (o.ow ? 2 * o.ow * (x.owed || 0) : 0) + 5000 * Math.max(0, ss + hold - capN + 1) + (prev ? (o.spr != null ? o.spr : 4) + (cor ? 6000 : 0) : 0) + (cor ? 3000 + (i >= cwin ? 3e4 : 0) + (ss >= 2 ? 5000 : 0) : 0) - x.idx * 0.01;
          // o.spr: a second sit in a row costs this much, so sits spread out (sit, play, sit).
          const must = prev ? !cor && leftE >= D : 2 * leftE - 1 >= D;
          return shape - (o.lp != null ? o.lp : 40) * leftE / D - (must ? 1e4 + (cor ? 500 : 0) : 0) + (prev ? (o.spr != null ? o.spr : 4) + (cor ? 6000 : 0) : 0) - x.idx * 0.01 + (o.variety ? o.variety * 0.8 * Math.random() : 0);
        }
        if (o.sfair != null) {
          const e = ev(x);
          // Normal games: experienced players rest early and play late; newer players play early and rest late.
          const shape = (o.late ? o.late * (e - 3) * (2 * (o.n > 1 ? i / (o.n - 1) : 0) - 1) : 0) + (o.lgw && x.lg ? o.lgw * (2 * (o.n > 1 ? i / (o.n - 1) : 0) - 1) : 0);
          let c2 = shape + o.sfair * ss + o.sexp * e + o.capw * Math.max(0, ss - o.maxSits + 1) + (prev ? (o.spr != null ? o.spr : 4) : 0) + (o.ow ? o.ow * (x.owed || 0) : 0) + (o.nw && x.isnew ? o.nw : 0) + (o.cw && x.core ? (i >= (o.n >= 4 ? o.n - 2 : o.n - 1) ? 3e4 : ss >= 2 ? 5000 : ss < 1 ? -o.cw * (i >= o.n - 3 ? 250 : 0.5) : o.cw) + (prev ? 3000 : 0) : 0) - (x.sub ? o.subw : 0) + (o.lowb && e < 3 ? o.lowb * (3 - e) : 0);
          if (x.hist && o.histW && !o.sexp) c2 += (o.hs != null ? o.hs : 14) * x.hist.sitPct * x.hist.conf;
          return c2 - x.idx * 0.01 + (o.variety ? o.variety * 0.8 * Math.random() : 0);
        }
        // Each sit past the bench max costs more than the last, so when the roster is big enough that
        // someone must exceed the max, the extra sits are shared out instead of piling onto a few players.
        let c = 1000 * Math.max(0, ss - o.maxSits + 1) + (prev ? 4 : 0);
        c += o.strategy === "experience" ? x.exp * 10 + ss * 2 : o.strategy === "newer" ? ss * 10 - x.exp * 3 : ss * 10 + x.exp * 0.5;
        // Season balance: whoever sat more in earlier games is a little less likely to sit now.
        if (o.strategy !== "experience" && x.hist && o.histW) c += 14 * x.hist.sitPct * x.hist.conf;
        return c - x.idx * 0.01 + (o.variety ? o.variety * 0.8 * Math.random() : 0);
      };
      const BIG = 1e7;
      // Who here could play each spot (listed, not marked "should not play"), for sharing in easy games.
      let oi = o;
      if (o.share) { const listers = {}; E.forEach(x => x.positions.forEach(q => { if (x.dnp.indexOf(q) < 0) listers[q] = (listers[q] || 0) + 1; })); oi = Object.assign({}, o, { listers: listers }); }
      if (o.wsh) { const wl = {}; W.forEach(x => FIELD.forEach(q => { if (x.dnp.indexOf(q) < 0 && skillOf(x, q) >= 4) wl[q] = (wl[q] || 0) + 1; })); oi = Object.assign({}, oi, { wlisters: wl }); }
      const cost = E.map(x => FIELD.map(q => posCost(x, q, i, oi)).concat(Array.from({ length: s }, (_, b) => (b < lo && x.sex === "F") ? BIG : benchCost(x))));
      for (let d = f; d < 10; d++) cost.push(FIELD.map(q => 400 + OPEN[q]).concat(Array(s).fill(BIG)));
      const asg = hungarian(cost);
      E.forEach((x, r) => { x.pos[i] = asg[r] < 10 ? FIELD[asg[r]] : "EH"; });
    }
  }


  // Volo score screenshots: pull (date, score) pairs out of the text read from the image. Pure text in, rows out, so it is testable.
  // Dates: "Sun, Nov 16", "November 16, 2026", "16 Nov", "11/16". Scores: "12-5", "W 12-5", "L 5 - 12", or two stacked team lines that end in a number.
  // Our side comes from W / L (win means ours is the larger), else from where our team name sits; otherwise it is flagged to check.
  const VOL_MON = { jan: 1, feb: 2, mar: 3, apr: 4, may: 5, jun: 6, jul: 7, aug: 8, sep: 9, oct: 10, nov: 11, dec: 12 };
  function volDate(line) {
    let m = /\b(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s*(\d{1,2})(?:st|nd|rd|th)?\b(?:\s*,?\s*(20\d\d))?/i.exec(line);
    if (m) { const mo = VOL_MON[m[1].toLowerCase()], d = +m[2]; if (d >= 1 && d <= 31) return { m: mo, d: d, y: m[3] ? +m[3] : 0 }; }
    m = /\b(\d{1,2})(?:st|nd|rd|th)?\s+(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\b(?:\s*,?\s*(20\d\d))?/i.exec(line);
    if (m) { const d = +m[1]; if (d >= 1 && d <= 31) return { m: VOL_MON[m[2].toLowerCase()], d: d, y: m[3] ? +m[3] : 0 }; }
    m = /(?:^|[^\d:])(\d{1,2})\/(\d{1,2})(?:\/(\d{2,4}))?(?!\d)/.exec(line);
    if (m && +m[1] >= 1 && +m[1] <= 12 && +m[2] >= 1 && +m[2] <= 31) { const y = m[3] ? (+m[3] < 100 ? 2000 + +m[3] : +m[3]) : 0; return { m: +m[1], d: +m[2], y: y }; }
    return null;
  }
  // Volo's phone schedule: "Week 2 - October 20" headers, then each game is two stacked rows
  // ("8:00pm Team A  score" over "Field 2 Team B  score"). Reads one picture's text into cards; volVote settles them across pictures.
  const volKey = n => String(n || "").toLowerCase().replace(/[^a-z]/g, "").slice(0, 6);
  function volScoreTok(t) {
    if (/^\d{1,2}$/.test(t)) return +t;
    const m = /^[A-Za-z@©®¢&]{1,2}(\d{1,2})$/.exec(t); if (m) return +m[1];
    if (t === "n" || t === "N") return 11; if (t === "s" || t === "S") return 5; if (t === "l" || t === "I" || t === "|") return 1;
    return null;
  }
  // "(0) 8:00pm @® Diamond Dogs © 29" -> { name: "Diamond Dogs", score: 29 }; leaves out the icons the OCR sees around the trophy.
  function volSide(rest) {
    const tk = rest.split(/\s+/).filter(Boolean); if (tk.length < 2) return null;
    const score = volScoreTok(tk.pop()); if (score === null || score > 99) return null;
    while (tk.length > 1 && (/^[^A-Za-z]{1,3}$/.test(tk[tk.length - 1]) || /^[A-Z]{1,2}$/.test(tk[tk.length - 1]) || /^[A-Za-z]?[^A-Za-z0-9]{1,3}$/.test(tk[tk.length - 1]))) tk.pop();
    while (tk.length > 1 && /^[^A-Za-z0-9]{1,3}$/.test(tk[0])) tk.shift();
    const name = tk.join(" ").replace(/^[^A-Za-z0-9]+/, "").trim(); const key = volKey(name);
    return key.length >= 2 ? { name: name, key: key, score: score } : null;
  }
  function volCards(text) {
    const lines = String(text || "").split(/\r?\n/).map(l => l.replace(/[|_~]+/g, " ").replace(/\s+/g, " ").trim()).filter(Boolean);
    let own = "", date = null; const cards = [];
    lines.forEach((l, i) => { if (/\bgames\b.{0,4}\bschedule\b/i.test(l) && i > 0 && !own) { const o = volSide(lines[i - 1] + " 0"); own = o ? o.key : volKey(lines[i - 1]); } });
    for (let i = 0; i < lines.length; i++) {
      const l = lines[i], t = /\d{1,2}:\d{2}\s*[ap]m\b\.?\s*(.*)$/i.exec(l);
      if (t) {
        const nx = lines[i + 1], f = nx && /\bfield\s*\d+\b\s*(.*)$/i.exec(nx);
        const a = volSide(t[1]), b = f && volSide(f[1]);
        if (date && a && b && a.key !== b.key) cards.push({ date: date, a: a, b: b, own: own });
        continue;
      }
      if (/w\s*e+\s*k\b/i.test(l) || /^\W*[vw]?week/i.test(l)) { const dm = /[-–—=]\s*(.+)$/.exec(l); date = dm ? volDate(dm[1]) : null; }
    }
    return cards;
  }
  // Same game read in many frames: the most common reading wins (a 2-digit score losing a digit loses to the full reading on a tie).
  function volVote(cards, ownName) {
    const own = (() => { const c = {}; cards.forEach(x => { if (x.own) c[x.own] = (c[x.own] || 0) + 1; }); const b = Object.keys(c).sort((p, q) => c[q] - c[p])[0]; return b || volKey(ownName); })();
    const games = new Map();
    cards.forEach(c => {
      const mine = c.a.key === own ? c.a : c.b.key === own ? c.b : null; if (!mine) return;
      const opp = mine === c.a ? c.b : c.a, k = c.date.m + "/" + c.date.d + "|" + opp.key; let g = games.get(k);
      if (!g) games.set(k, g = { date: c.date, names: new Map(), votes: new Map() });
      g.names.set(opp.name, (g.names.get(opp.name) || 0) + 1);
      const v = mine.score + "-" + opp.score; g.votes.set(v, (g.votes.get(v) || 0) + 1);
    });
    const byDay = new Map();
    games.forEach((g, k) => {
      const best = [...g.votes.entries()].sort((p, q) => q[1] - p[1] || (q[0].length - p[0].length))[0]; const sc = best[0].split("-").map(Number);
      const row = { date: g.date, us: sc[0], them: sc[1], how: "team", line: "vs " + [...g.names.entries()].sort((p, q) => q[1] - p[1] || p[0].length - q[0].length)[0][0].slice(0, 40), n: best[1] }, day = g.date.m + "/" + g.date.d;
      const old = byDay.get(day); if (!old || row.n > old.n) byDay.set(day, row);
    });
    return [...byDay.values()].sort((p, q) => p.date.m - q.date.m || p.date.d - q.date.d);
  }
  function volRows(text, ownName) {
    const lines = String(text || "").split(/\r?\n/).map(l => l.replace(/[|_~]+/g, " ").replace(/\s+/g, " ").trim()).filter(Boolean);
    const words = String(ownName || "").toLowerCase().split(/[^a-z]+/).filter(w => w.length >= 4 && w !== "team");
    const hasOwn = l => { const t = l.toLowerCase(); return words.some(w => t.indexOf(w) >= 0); };
    const rows = []; let cur = null; const used = new Set();
    const push = (a, b, res, line, own) => {
      if (!(a >= 0 && a <= 99 && b >= 0 && b <= 99)) return;
      let us = a, them = b, how = "check";
      if (res === "W") { us = Math.max(a, b); them = Math.min(a, b); how = "result"; }
      else if (res === "L") { us = Math.min(a, b); them = Math.max(a, b); how = "result"; }
      else if (res === "T") { how = "result"; }
      else if (own === 1) { how = "name"; } else if (own === 2) { us = b; them = a; how = "name"; }
      rows.push({ date: cur, us: us, them: them, how: how, line: line.slice(0, 90) });
    };
    lines.forEach((line, i) => {
      if (used.has(i)) return;
      const d = volDate(line); if (d) cur = d;
      // "W 12-5", "L 5-12", "12 - 5": dash or "to" between two numbers (a time like 7:00 is not a score).
      const sc = /(?:\b(W|L|T|Win|Won|Loss|Lost|Tie)\b\.?\s*:?\s*)?(?<![\d:\/-])(\d{1,2})\s*(?:[-–—−]|\bto\b)\s*(\d{1,2})(?![\d:\/]|-\d)/i.exec(line);
      if (sc) {
        const r = sc[1] ? ({ w: "W", won: "W", win: "W", l: "L", lost: "L", loss: "L", t: "T", tie: "T" })[sc[1].toLowerCase()] : "";
        const before = line.slice(0, sc.index).toLowerCase(), after = line.slice(sc.index + sc[0].length).toLowerCase();
        const own = words.some(w => before.indexOf(w) >= 0) ? 1 : words.some(w => after.indexOf(w) >= 0) ? 2 : 0;
        push(+sc[2], +sc[3], r, line, own); return;
      }
      // Stacked teams: "Arroz con Coronas 12" over "Opponent 5" (either order).
      const tail = /(?:^|\s)(\d{1,2})$/.exec(line);
      if (tail && !d) {
        const nb = [i + 1, i - 1].find(j => lines[j] !== undefined && !used.has(j) && /[A-Za-z]{3}.*(?:^|\s)\d{1,2}$/.test(lines[j]) && !volDate(lines[j]));
        if (nb !== undefined && (hasOwn(line) || hasOwn(lines[nb]))) {
          const t2 = /(?:^|\s)(\d{1,2})$/.exec(lines[nb]); const mine = hasOwn(line) ? +tail[1] : +t2[1], theirs = hasOwn(line) ? +t2[1] : +tail[1];
          used.add(i); used.add(nb); push(mine, theirs, "", line + " / " + lines[nb], 1);
        }
      }
    });
    return rows;
  }

  return { FIELD, hungarian, spaceOrder, spacingRuns, planDefense, learn, skillOf, owed, depthChart, volDate, volRows, volCards, volVote };
})();
/*ALG-END*/

(function () {
  "use strict";

  /* ---------- Constants ---------- */
  const FIELD = ALG.FIELD;
  const VALID = new Set(FIELD.concat(["EH", "OUT", ""]));
  const POSNAME = { P: "pitcher", C: "catcher", "1B": "first base", "2B": "second base", "3B": "third base", SS: "shortstop", LF: "left field", LC: "left center", RC: "right center", RF: "right field", EH: "bench, still bats", OUT: "left the game" };
  const FITNAME = { primary: "★ Primary", alt: "✓ Regular", backup: "△ Backup", call: "⚑ Captain's call", unlisted: "New spot", bench: "Bench", dnp: "✕ Off", out: "Out", blank: "Not set" };
  // What each tag means, for the legends on the player pop-up, the tags page and under lineup grids.
  const TAG_INFO = [["S", "★", "Primary", "Their spot. Auto-fill's first choice."], ["R", "✓", "Regular", "Plays it well. Any inning."], ["B", "△", "Backup", "Can cover. Auto-fill uses it only to fill a gap."], ["M", "⚑", "Captain's call", "Only you put them here. Auto-fill never does."], ["X", "✕", "Off", "Never plays here."]];
  function tagLegendHtml() { return `<ul class="tglegend">${TAG_INFO.map(t => `<li><span class="tgsym tg-${t[0].toLowerCase()}" aria-hidden="true">${t[1]}</span><span><b>${t[2]}</b>: ${t[3]}</span></li>`).join("")}</ul>`; }
  // Under a lineup grid: the colors a cell can have.
  function fitLegendHtml() { return `<span class="legend"><span class="fit-primary">★ Primary</span><span class="fit-alt">✓ Regular</span><span class="fit-backup">△ Backup</span><span class="fit-call">⚑ Your call</span><span class="fit-dnp">✕ Off</span><span class="fit-bench">Bench</span></span>`; }
  // Top-center of each fielder's name pin on the 360-wide field drawing (also used for the PDF diamonds).
  const SPOT = { P: [180, 220], C: [180, 286], "1B": [292, 168], "2B": [234, 124], SS: [126, 124], "3B": [68, 168], LF: [62, 92], LC: [128, 50], RC: [232, 50], RF: [298, 92] };
  const DEFAULTS = { teamName: "Arroz con Coronas", innings: 6, maxMenInRow: 3, wrapOrder: true, minWomenOnField: 3, maxSits: 2, sitStrategy: "even", histWeight: 2, level: "normal", seasonStart: "" };
  const HIST_W = [0, 2, 4, 6];
  // Game levels: how hard to lean on the usual lineup. The coach picks one per game when filling it in.
  const LEVELS = [
    { k: "tough", label: "Tough opponent", desc: "The depth chart decides: the top player at each spot starts and finishes the game. Everyone else takes the sits, spread out, and nobody sits more than 3 innings. Past sits don't count here. Women who aren't first on the chart share the time.", p: { variety: 0.4, stick: 1, sk: [130, 120, 110, 90, 4, 0], core: false, strategy: "experience", rw: 1, bw: 1.2, bj: 0, cap: 3, fin: 60, spr: 300, stw: 40, dw: 5, hm: 40, cw: 50, lgw: 150, lp: 8, wsh: 3, sfair: 3, sexp: 10, capw: 4, subw: 40, lowb: 0, rk: 1.5, pq: 0.4, hq: 3.5, fw: 0.7, ew: 1.5 } },
    { k: "normal", label: "Normal", desc: "Innings are spread evenly: nobody sits more than 3, and sits are spread out (sit one, play one). Players who missed recent games or sat a lot this season play more. Your best players finish the game. Mostly usual spots, △ Backup only to fill a gap, and the women trade their shared spots. Subs sit before regulars.", p: { variety: 3, stick: 0.4, sk: [70, 50, 18, 90, 3, 0], core: false, strategy: "", rw: 1, bw: 1, bj: 0, cap: 3, fin: 60, fst: 1, spr: 300, ow: 8, hm: 40, cw: 30, lgw: 150, lp: 30, wsh: 5, sfair: 10, sexp: 2, capw: 20, subw: 60, lowb: 6, lateP: 2, fw: 0.7 } },
    { k: "easy", label: "Easy game", desc: "Everyone gets turns: players who share a usual spot split it (two pitchers each pitch), regulars rotate to their other spots and sit a little more, and the batting order loosens up for newer hitters. Experience is ignored: everyone gets about the same time, in their usual spots, and players who sat more in past games or missed recent ones play more now and bat higher. Subs sit before regulars. Nobody is put in a spot marked Should not play.", p: { variety: 3, stick: 1, sk: [60, 45, 12, 90, 2, 0], ow: 10, spr: 600, cw: 20, lgw: 150, core: false, ew: 0.4, hw: -0.5, share: 1.2, turn: 3, strategy: "newer", rw: 1, bw: 0.3, bj: 3, sfair: 10, sexp: 0, capw: 120, subw: 80, lowb: 0, hs: 160, bs: 25 } }
  ];
  const levelOf = k => LEVELS.find(l => l.k === k) || LEVELS[1];
  const HIST_LABEL = ["Off", "Light", "Normal", "Strong"];
  const LS_KEY = "acc-lineups-local-v1";
  const PREF_KEY = "acc-lineups-prefs-v1";
  const JSPDF_URL = "https://cdnjs.cloudflare.com/ajax/libs/jspdf/2.5.1/jspdf.umd.min.js";
  const PLATE = '<svg class="plate" width="22" height="22" viewBox="0 0 24 24" aria-hidden="true"><path d="M4 3h16v9.5L12 21 4 12.5z"/></svg>';
  const PLATE_BIG = '<svg class="plate" width="40" height="40" viewBox="0 0 24 24" aria-hidden="true"><path d="M4 3h16v9.5L12 21 4 12.5z"/></svg>';

  /* ---------- State ---------- */
  const S = {
    mode: "connecting", players: new Map(), games: new Map(), settings: Object.assign({}, DEFAULTS),
    got: { players: false, games: false, settings: false }, confirmed: new Set(),
    slow: false, liveErr: false, canWrite: false, writeKnown: true, rev: -1,
    pending: new Set(), deleted: new Set(), lastSaved: 0, saveErr: false, touchedAt: {},
    dragging: false, needRender: false, pointerDown: false, focusId: null, suppressClick: false,
    ui: { newOpen: false, ng: null, pick: null, inn: 0, confirm: null, copyText: null, copyFocus: false, pdfUrl: null, sort: "name", since: "",
      np: { name: "", sex: "", pos: "" }, qa: null, openPl: null, rb: null, pd: null }
  };
  const U = { gid: null, stack: [] };
  try { S.ui.me = localStorage.getItem("acc-lineups-me") || ""; S.ui.helpOff = localStorage.getItem("acc-lineups-help-off") === "1"; } catch (e) { /* storage blocked */ }
  let prefs = { auto: false };
  try { const p = JSON.parse(localStorage.getItem(PREF_KEY) || "null"); if (p && typeof p === "object") prefs = Object.assign(prefs, p); } catch (e) { /* storage blocked: defaults */ }
  function savePrefs() { try { localStorage.setItem(PREF_KEY, JSON.stringify(prefs)); } catch (e) { /* storage blocked */ } }

  /* ---------- Helpers ---------- */
  const esc = s => String(s == null ? "" : s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const clone = o => JSON.parse(JSON.stringify(o));
  const range = n => Array.from({ length: n }, (_, i) => i);
  const rid = n => Math.random().toString(36).slice(2, 2 + n);
  const sleep = ms => new Promise(r => setTimeout(r, ms));
  const isDate = s => typeof s === "string" && /^\d{4}-\d{2}-\d{2}$/.test(s);
  const isField = p => FIELD.indexOf(p) >= 0;
  const plural = (n, one, many) => (n === 1 ? one : many);
  function clampInt(v, lo, hi, def) { const n = parseInt(v, 10); return Number.isFinite(n) ? Math.min(hi, Math.max(lo, n)) : def; }
  function fit(arr, n) { const out = []; for (let i = 0; i < n; i++) { const v = String(arr && arr[i] != null ? arr[i] : ""); out.push(VALID.has(v) ? v : ""); } return out; }
  function listText(a) { return a.length <= 2 ? a.join(" and ") : a.slice(0, -1).join(", ") + " and " + a[a.length - 1]; }
  function opts(lo, hi, cur, blankLabel) { let h = blankLabel != null ? `<option value=""${!cur ? " selected" : ""}>${blankLabel}</option>` : ""; for (let k = lo; k <= hi; k++) h += `<option value="${k}"${k === cur ? " selected" : ""}>${k}</option>`; return h; }
  function posOpts(cur, blankLabel) { return `<option value="">${blankLabel}</option>` + FIELD.map(p => `<option value="${p}"${p === cur ? " selected" : ""}>${p}</option>`).join(""); }

  function parseD(s) { if (!isDate(s)) return null; const p = s.split("-").map(Number); return new Date(p[0], p[1] - 1, p[2]); }
  function isoD(d) { return d.getFullYear() + "-" + String(d.getMonth() + 1).padStart(2, "0") + "-" + String(d.getDate()).padStart(2, "0"); }
  function todayIso() { return isoD(new Date()); }
  function fmtLong(s) { const d = parseD(s); return d ? d.toLocaleDateString("en-US", { weekday: "short", month: "short", day: "numeric", year: "numeric" }) : "Date not set"; }
  function stubParts(s) { const d = parseD(s); if (!d) return { dow: "TBD", day: "?", mon: "" }; return { dow: d.toLocaleDateString("en-US", { weekday: "short" }).toUpperCase(), day: String(d.getDate()), mon: d.toLocaleDateString("en-US", { month: "short" }) + " " + String(d.getFullYear()).slice(2) }; }
  // A new lineup is dated today: you make it the day you play (or before, by picking the date).
  function defaultNextDate() { return todayIso(); }
  function defaultNextDateOld(last) {
    const t = new Date(); t.setHours(0, 0, 0, 0);
    const d = last ? parseD(last.date) : null;
    if (!d) return isoD(t);
    const n = new Date(d); n.setDate(n.getDate() + 7);
    if (n >= t) return isoD(n);
    const x = new Date(t); while (x.getDay() !== d.getDay()) x.setDate(x.getDate() + 1);
    return isoD(x);
  }

  function splitName(name) {
    const s = String(name || "").trim(); const i = s.indexOf(",");
    if (i >= 0) return { first: s.slice(i + 1).trim(), last: s.slice(0, i).trim() };
    const parts = s.split(/\s+/); return { first: parts[0] || "", last: parts.slice(1).join(" ") };
  }
  // Subs are placeholder players: sub-m, sub-m2, sub-m3 ... and sub-f, sub-f2 ... made the first time a game needs that many.
  const SUB_RE = /^sub-([mf])(\d*)$/;
  const MAX_SUBS = 5;
  // In a game, subs are numbered Sub 1, Sub 2, ... (women's subs first, then men's), so two subs never share a name.
  // The number stays put when the batting order moves. Outside a game they read "Woman sub 2" / "Man sub".
  const subOrder = (a, b) => { const x = SUB_RE.exec(a), y = SUB_RE.exec(b); return (x[1] === y[1] ? 0 : x[1] === "f" ? -1 : 1) || ((Number(x[2]) || 1) - (Number(y[2]) || 1)); };
  // Numbers saved with the game (g.subs) win, so adding a sub never renumbers the others; a new sub takes the lowest free number.
  function subNums(g) {
    const ids = g.order.map(e => e.p).filter(p => SUB_RE.test(p)); const fixed = g.subs || {}; const out = {}, used = new Set();
    ids.forEach(id => { const n = fixed[id]; if (n && !used.has(n)) { out[id] = n; used.add(n); } });
    let k = 1; ids.slice().sort(subOrder).forEach(id => { if (out[id]) return; while (used.has(k)) k++; out[id] = k; used.add(k); });
    return out;
  }
  function subNo(id, g) { return g ? subNums(g)[id] || 0 : 0; }
  function normSubs(d) { const o = {}; if (d && typeof d === "object" && !Array.isArray(d)) Object.keys(d).forEach(k => { const n = d[k]; if (SUB_RE.test(k) && Number.isInteger(n) && n >= 1 && n <= 2 * MAX_SUBS) o[k] = n; }); return o; }
  function routeGame() { const r = route(); return r.id ? S.games.get(r.id) || null : null; }
  function subLabel(id, g) {
    const m = SUB_RE.exec(id); if (!m) return id;
    const n = subNo(id, g === undefined ? routeGame() : g);
    if (n) return "Sub " + n;
    const k = Number(m[2]) || 1; return (m[1] === "f" ? "Woman sub" : "Man sub") + (k > 1 ? " " + k : "");
  }
  // A sub's name as a badge ("SUB" + number); anyone else's name as plain text.
  function nmHtml(pid, name) {
    const m = SUB_RE.test(pid) && /^Sub (\d+)$/.exec(name || "");
    return m ? `<span class="subnm"><span class="subnm-k">Sub</span><b>${m[1]}</b></span>` : esc(name);
  }
  function subId(sex, k) { return "sub-" + sex.toLowerCase() + (k > 1 ? k : ""); }
  function fullName(pl) { if (!pl) return "Removed player"; if (pl.id && SUB_RE.test(pl.id)) return subLabel(pl.id); const n = splitName(pl.name); return [n.first, n.last].filter(Boolean).join(" ") || "Unnamed"; }
  const byFull = (a, b) => fullName(a).localeCompare(fullName(b));
  function sexKey(pid) { const p = S.players.get(pid); return p ? p.sex : "U"; }
  function sexLabel(k) { return k === "F" ? "Female" : k === "M" ? "Male" : "Not set"; }
  function nameMap(g) {
    const firsts = {}; const info = new Map();
    g.order.forEach(e => {
      if (SUB_RE.test(e.p)) return;
      const pl = S.players.get(e.p); const nm = pl ? splitName(pl.name) : { first: "Removed", last: "" };
      const f = nm.first || (pl && pl.name) || "Unnamed"; const k = f.toLowerCase();
      (firsts[k] = firsts[k] || []).push(e.p); info.set(e.p, { f: f, last: nm.last });
    });
    const m = new Map();
    g.order.forEach(e => {
      const x = info.get(e.p);
      m.set(e.p, !x ? subLabel(e.p, g) : firsts[x.f.toLowerCase()].length > 1 && x.last ? x.f + " " + x.last[0] + "." : x.f);
    });
    return m;
  }
  function slug(s) { return String(s).toLowerCase().normalize("NFKD").replace(/\p{M}/gu, "").replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 40); }
  function teamName() { return (S.settings.teamName || "").trim() || DEFAULTS.teamName; }
  function fitOf(pl, p) {
    if (p === "EH") return "bench";
    if (p === "OUT") return "out";
    if (!p) return "blank";
    if (!pl) return "alt";
    if (pl.tags) return { S: "primary", R: "alt", B: "backup", M: "call" }[pl.tags[p]] || "dnp";
    if (pl.dnp.indexOf(p) >= 0) return "dnp";
    const r = pl.positions.indexOf(p);
    if (r === 0) return "primary";
    if (r > 0 || !pl.positions.length) return "alt";
    return "unlisted";
  }
  function injTag(pl) { if (!pl) return ""; if (pl.injury === "batonly") return "Bat only"; if (pl.injury === "limited") return "Lim " + pl.maxInnings; return ""; }
  function miniPos(pl) {
    if (!pl) return "";
    if (pl.tags) {
      const sym = { S: "★", R: "✓", B: "△", M: "⚑" };
      const qs = ["S", "R", "B", "M"].reduce((a, k) => a.concat(FIELD.filter(q => pl.tags[q] === k)), []);
      return qs.length ? `<span class="mini">${qs.map(q => `<span class="${pl.tags[q] === "S" ? "p1" : ""}">${q} ${sym[pl.tags[q]]}</span>`).join("")}</span>` : "";
    }
    const a = pl.positions.map((p, k) => `<span class="${k === 0 ? "p1" : ""}">${p}</span>`).join("");
    const b = pl.dnp.length ? `<span class="no">✕ ${pl.dnp.join(" ")}</span>` : "";
    return a || b ? `<span class="mini">${a}${b}</span>` : "";
  }

  /* ---------- Normalizing untrusted stored data ---------- */
  function posList(arr) { const out = []; (Array.isArray(arr) ? arr : []).forEach(p => { if (isField(p) && out.indexOf(p) < 0) out.push(p); }); return out.slice(0, 10); }
  function normPlayer(id, d) {
    d = d || {};
    const positions = posList(d.positions);
    const dnp = posList(d.dnp).filter(p => positions.indexOf(p) < 0);
    const p = {
      id: id, name: typeof d.name === "string" ? d.name.slice(0, 80) : "",
      sex: d.sex === "F" ? "F" : d.sex === "M" ? "M" : "U",
      active: d.active !== false, available: d.available === true,
      bat: clampInt(d.bat, 0, 99, 0), batExp: clampInt(d.batExp, 0, 5, 0), fieldExp: clampInt(d.fieldExp, 0, 5, 0),
      positions: positions, dnp: dnp, call: [],
      injury: d.injury === "limited" || d.injury === "batonly" ? d.injury : "healthy",
      maxInnings: clampInt(d.maxInnings, 1, 12, 3),
      posRating: normRates(d.posRating, positions),
      tags: SUB_RE.test(id) ? null : normTags(d.tags),
      core: d.core === true && !SUB_RE.test(id),
      lg: d.lg === true && !SUB_RE.test(id),
      cflex: d.cflex === true && !SUB_RE.test(id)
    };
    if (p.tags) applyTags(p);
    return p;
  }
  // Position tags, one per spot: S ★ primary, R ✓ regular, B △ backup, M ⚑ captain's call; a spot with no tag is ✕ off.
  // A player with no tags saved yet (null) still runs on the older list, Do Not Play and ratings until a captain reviews them.
  // Pitcher and catcher are never a backup: only real pitchers and catchers, everyone else there is the captain's call.
  const TAG_KEYS = ["S", "R", "B", "M"];
  const NO_BACKUP = ["P", "C"];
  function normTags(d) {
    if (!d || typeof d !== "object" || Array.isArray(d)) return null;
    const o = {}; FIELD.forEach(q => { const v = d[q]; if (TAG_KEYS.indexOf(v) >= 0) o[q] = v === "B" && NO_BACKUP.indexOf(q) >= 0 ? "M" : v; });
    return o;
  }
  // Tags drive everything Auto-fill already reads: ★ ✓ △ become the position list (best first) and spot ratings 5, 4, 3;
  // ✕ becomes Do Not Play; ⚑ stays off the list and is placed only by the captain.
  function applyTags(p) {
    const t = p.tags || {}; const prev = p.positions.slice();
    const rank = q => { const k = prev.indexOf(q); return k < 0 ? 20 + FIELD.indexOf(q) : k; };
    p.positions = ["S", "R", "B"].reduce((a, k) => a.concat(FIELD.filter(q => t[q] === k).sort((x, y) => rank(x) - rank(y))), []);
    p.dnp = FIELD.filter(q => !t[q]);
    p.call = FIELD.filter(q => t[q] === "M");
    p.posRating = {}; p.positions.forEach(q => { p.posRating[q] = { S: 5, R: 4, B: 3 }[t[q]]; });
    return p;
  }
  // How good a player is at each listed spot (1 to 5), when the captain has set one. Auto-fill reads it first.
  function normRates(d, positions) { const o = {}; if (d && typeof d === "object" && !Array.isArray(d)) FIELD.forEach(q => { const n = d[q]; if (positions.indexOf(q) >= 0 && Number.isInteger(n) && n >= 1 && n <= 5) o[q] = n; }); return o; }
  function normGame(id, d) {
    d = d || {}; const n = clampInt(d.innings, 3, 12, 6); const seen = new Set();
    const order = (Array.isArray(d.order) ? d.order : [])
      .filter(e => e && typeof e.p === "string" && e.p && !seen.has(e.p) && seen.add(e.p))
      .map(e => ({ p: e.p, pos: fit(e.pos, n) }));
    const ns = (Array.isArray(d.ns) ? d.ns : []).filter(p => typeof p === "string" && p && !SUB_RE.test(p) && !seen.has(p) && seen.add(p)).slice(0, 40);
    const fin = d.final && Number.isInteger(d.final.us) && Number.isInteger(d.final.them) && d.final.us >= 0 && d.final.us <= 99 && d.final.them >= 0 && d.final.them <= 99 ? { us: d.final.us, them: d.final.them } : null;
    const rr = k => { const a = d.runs && Array.isArray(d.runs[k]) ? d.runs[k] : []; return range(n).map(i => clampInt(a[i], 0, 99, 0)); };
    return { id: id, date: isDate(d.date) ? d.date : "", opponent: typeof d.opponent === "string" ? d.opponent.slice(0, 80) : "", home: d.home === "home" || d.home === "away" ? d.home : "", level: LEVELS.some(l => l.k === d.level) ? d.level : "", runs: { us: rr("us"), them: rr("them") }, innings: n, order: order, ns: ns, final: fin, subs: normSubs(d.subs), archived: d.archived === true, createdAt: typeof d.createdAt === "string" ? d.createdAt : "" };
  }
  // A final score added from Volo (g.final) is the official result; otherwise the runs kept inning by inning.
  const totalRuns = (g, who) => g.final ? g.final[who] : ((g.runs && g.runs[who]) || []).reduce((s, v) => s + (v || 0), 0);
  const hasScore = g => totalRuns(g, "us") + totalRuns(g, "them") > 0;
  const resultText = g => { const a = totalRuns(g, "us"), b = totalRuns(g, "them"); return (a > b ? "W " : a < b ? "L " : "T ") + a + "-" + b; };
  function normSettings(d) {
    d = d || {};
    return {
      teamName: typeof d.teamName === "string" ? d.teamName.slice(0, 60) : DEFAULTS.teamName,
      innings: clampInt(d.innings, 3, 12, DEFAULTS.innings), maxMenInRow: clampInt(d.maxMenInRow, 1, 12, DEFAULTS.maxMenInRow),
      wrapOrder: d.wrapOrder !== false, minWomenOnField: clampInt(d.minWomenOnField, 0, 10, DEFAULTS.minWomenOnField),
      maxSits: clampInt(d.maxSits, 0, 12, DEFAULTS.maxSits), sitStrategy: d.sitStrategy === "experience" ? "experience" : "even",
      histWeight: clampInt(d.histWeight, 0, 3, DEFAULTS.histWeight), level: LEVELS.some(l => l.k === d.level) ? d.level : DEFAULTS.level,
      seasonStart: isDate(d.seasonStart) ? d.seasonStart : "", depth: normDepth(d.depth)
    };
  }
  // Depth chart order per spot: player ids only, no repeats, at most 40 a spot.
  function normDepth(d) {
    const o = {}; if (!d || typeof d !== "object" || Array.isArray(d)) return o;
    FIELD.forEach(q => { if (!Array.isArray(d[q])) return; const a = []; d[q].forEach(id => { if (typeof id === "string" && /^[A-Za-z0-9][A-Za-z0-9_-]{0,59}$/.test(id) && a.indexOf(id) < 0 && a.length < 40) a.push(id); }); if (a.length) o[q] = a; });
    return o;
  }

  /* ---------- Storage: Supabase. Anyone can read; writes need a captain PIN sign-in (session token). ---------- */
  const CFG = window.LINEUPS || {};
  const HAS_DB = typeof CFG.url === "string" && /^https:\/\/[a-z0-9]+\.supabase\.co$/.test(CFG.url) && typeof CFG.anonKey === "string" && CFG.anonKey.length > 20 && !!window.supabase;
  const sb = HAS_DB ? window.supabase.createClient(CFG.url, CFG.anonKey, { auth: { persistSession: false, autoRefreshToken: false, detectSessionInUrl: false } }) : null;
  const SESSION_LS = "acc-lineups-session";
  const DEVICE_LS = "acc-lineups-device";
  const CACHE_LS = "acc-lineups-cache-v1";
  let session = "";
  try { session = localStorage.getItem(SESSION_LS) || ""; } catch (e) { /* storage blocked */ }
  if (!/^[a-f0-9]{64}$/.test(session)) session = "";
  S.hasKey = !!session;        // signed in: shows the Captain / Team switch
  S.canSignIn = true;          // shows the Captain sign in button when signed out
  S.who = null;                // { name, role } once the session is confirmed
  // League rules, player details and deleting are admin only. The database enforces the same split; this just hides what a coach can't save.
  function canAdmin() { return S.canWrite && !!S.who && S.who.role === "admin"; }
  function deviceId() {
    let d = ""; try { d = localStorage.getItem(DEVICE_LS) || ""; } catch (e) { /* storage blocked */ }
    if (!/^[A-Za-z0-9]{16,64}$/.test(d)) { d = Array.from(crypto.getRandomValues(new Uint8Array(16))).map(b => b.toString(16).padStart(2, "0")).join(""); try { localStorage.setItem(DEVICE_LS, d); } catch (e) { /* storage blocked */ } }
    return d;
  }
  function forgetSession() { session = ""; S.hasKey = false; S.who = null; S.ui.teamView = false; S.ui.eds = null; try { localStorage.removeItem(SESSION_LS); } catch (e) { /* storage blocked */ } }

  // Captain links from before the PIN login look like #key=... and no longer work.
  function staleKeyLink() {
    if (!/^#key=/.test(location.hash || "")) return false;
    try { history.replaceState(null, "", location.pathname + location.search); } catch (e) { location.hash = ""; }
    toast("That old captain link does not work any more. Tap Captain sign in and enter your PIN.");
    return true;
  }

  // Database errors -> the codes the save pipeline understands.
  function dbErr(error) {
    const m = (error && error.message) || "";
    if (error && error.code === "42501" || /insufficient_privilege|forbidden/.test(m)) return { code: "not_granted" };
    if (/too_large/.test(m)) return { code: "quota_exceeded" };
    if (/invalid document|bad_request/.test(m)) return { code: "bad_request" };
    return { code: "unavailable" };
  }
  async function rpc(fn, args) {
    let res;
    try { res = await sb.rpc(fn, args); } catch (e) { throw { code: "unavailable" }; }
    if (res.error) throw dbErr(res.error);
    return res.data;
  }
  // A refused write is either an expired session or a role limit (coaches cannot change some things). Find out which.
  async function refused() {
    try { const w = await rpc("whoami", { p_token: session }); return w ? { code: "role_denied" } : { code: "session_expired" }; }
    catch (e) { return { code: "unavailable" }; }
  }
  const store = {
    async set(path, data) { const p = path.split("/"); try { await rpc("save_doc", { p_token: session, p_kind: p[0], p_id: p[1], p_data: data }); } catch (e) { throw e && e.code === "not_granted" ? await refused() : e; } },
    async del(path) { const p = path.split("/"); try { await rpc("delete_doc", { p_token: session, p_kind: p[0], p_id: p[1] }); } catch (e) { throw e && e.code === "not_granted" ? await refused() : e; } }
  };
  // Called from the save pipeline for the two auth failures.
  function handleAuthErr(code) {
    S.saveErr = false;
    if (code === "session_expired") { forgetSession(); S.canWrite = false; toast("You were signed out. Tap Captain sign in to continue."); schedRender(); setTimeout(refresh, 400); return; }
    toast("Only an admin can change that."); setTimeout(refresh, 400);
  }

  /* ---- Captain sign in ---- */
  function signinDlg() {
    const si = S.ui.signin;
    return `<div class="scrim" data-act="signin-close"></div><form class="sheet" id="signform" novalidate role="dialog" aria-modal="true" aria-labelledby="si-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="si-title">Captain sign in</div><div class="pk-sub">Enter your PIN to make and change lineups.</div></div><button type="button" class="xbtn" data-act="signin-close" aria-label="Close">×</button></div>` +
      `<label class="fld">Your PIN<input type="password" id="si-pin" inputmode="numeric" autocomplete="current-password" maxlength="40" placeholder="PIN"></label>` +
      (si.err ? `<p class="banner" role="alert" style="margin:0">${esc(si.err)}</p>` : "") +
      `<div class="sheet-foot"><button type="button" class="btn" data-act="signin-close">Cancel</button><button type="submit" class="btn primary big" id="si-go"${si.busy ? " disabled" : ""}>${si.busy ? "Signing in…" : "Sign in"}</button></div></form>`;
  }
  async function doSignIn() {
    const si = S.ui.signin; if (!si || si.busy) return;
    const el = document.getElementById("si-pin"); const pin = el ? el.value.trim() : "";
    if (pin.length < 4) { si.err = "Enter your PIN."; S.focusId = "si-pin"; render(); return; }
    si.busy = true; si.err = ""; render();
    let r = null;
    try { r = await rpc("login", { p_pin: pin, p_device: deviceId() }); } catch (e) { r = null; }
    si.busy = false;
    if (r && r.ok && typeof r.token === "string" && /^[a-f0-9]{64}$/.test(r.token)) {
      session = r.token; S.hasKey = true; S.who = { name: String(r.name || ""), role: r.role === "admin" ? "admin" : "coach" };
      try { localStorage.setItem(SESSION_LS, session); } catch (e) { /* storage blocked: works until the tab closes */ }
      S.ui.signin = null; S.ui.teamView = false; S.canWrite = true;
      toast("Signed in" + (S.who.name ? " as " + S.who.name : "") + "."); render(); return;
    }
    si.err = !r ? "Could not reach the server. Check your connection and try again."
      : r.reason === "locked" ? `Too many tries. Wait ${Number(r.minutes) || 15} minutes, then try again.` : "That PIN is not right.";
    S.focusId = "si-pin"; render();
  }
  async function verifySession() {
    if (!session) { S.canWrite = false; return; }
    try {
      const w = await rpc("whoami", { p_token: session });
      keyUnchecked = false;
      if (w) { S.who = { name: String(w.name || ""), role: w.role === "admin" ? "admin" : "coach" }; S.canWrite = !S.ui.teamView || route().v === "show"; }
      else { forgetSession(); S.canWrite = false; toast("You were signed out. Tap Captain sign in to continue."); }
    } catch (e) { keyUnchecked = true; }
    render();
  }

  /* ---- Co-captains (admin only). The database checks the admin role on every call; this screen is just the way in. ---- */
  const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
  function edState() { return S.ui.eds || (S.ui.eds = { list: null, loading: false, err: "", form: null, del: null, busy: false }); }
  // Like rpc(), but keeps the database's reason so the form can say what went wrong.
  async function edRpc(fn, args) {
    let res;
    try { res = await sb.rpc(fn, args); } catch (e) { throw { code: "offline" }; }
    if (res.error) {
      const m = String(res.error.message || "");
      if (res.error.code === "42501" || /insufficient_privilege/.test(m)) throw { code: "denied" };
      if (/editors_name_key/.test(m)) throw { code: "NAME_TAKEN" };
      if (/editors_name_check/.test(m)) throw { code: "NAME_FORMAT" };
      const k = /PIN_TAKEN|PIN_FORMAT|LAST_ADMIN/.exec(m);
      throw { code: k ? k[0] : /fetch|network/i.test(m) ? "offline" : "failed" };
    }
    return res.data;
  }
  function edMsg(e) {
    switch (e && e.code) {
      case "PIN_TAKEN": return "Someone already uses that PIN. Pick a different one.";
      case "PIN_FORMAT": return "The PIN has to be 4 to 6 digits.";
      case "NAME_TAKEN": return "There's already a co-captain with that name.";
      case "NAME_FORMAT": return "Enter a name up to 40 characters.";
      case "LAST_ADMIN": return "Keep at least one admin. Make someone else an admin first.";
      case "denied": return "Only an admin can manage co-captains. Sign in again if this looks wrong.";
      case "offline": return "Could not reach the server. Check your connection and try again.";
      default: return "That didn't save. Try again.";
    }
  }
  async function loadEditors() {
    const E = edState(); if (E.loading || !session) return;
    E.loading = true; E.err = "";
    try {
      const rows = await edRpc("list_editors", { p_token: session });
      E.list = (Array.isArray(rows) ? rows : []).filter(r => r && UUID_RE.test(String(r.id)))
        .map(r => ({ id: String(r.id), name: String(r.name || ""), role: r.role === "admin" ? "admin" : "coach", view: r.default_view === "simple" ? "simple" : "full" }));
    } catch (e) { E.err = edMsg(e); if (e.code === "denied") verifySession(); }
    E.loading = false; schedRender();
  }
  async function saveEditor() {
    const E = edState(); const f = E.form; if (!f || f.busy) return;
    const name = String(f.name || "").trim().replace(/\s+/g, " "); const pin = String(f.pin || "").trim();
    const fail = (msg, focus) => { f.err = msg; S.focusId = focus; render(); };
    if (!name || name.length > 40) return fail("Enter a name up to 40 characters.", "ed-name");
    if ((pin || !f.id) && !/^[0-9]{4,6}$/.test(pin)) return fail("The PIN has to be 4 to 6 digits.", "ed-pin");
    if ((E.list || []).some(x => x.id !== f.id && x.name.toLowerCase() === name.toLowerCase())) return fail("There's already a co-captain with that name.", "ed-name");
    f.busy = true; f.err = ""; render();
    try {
      await edRpc("admin_upsert_editor", { p_token: session, p_id: f.id || null, p_name: name, p_pin: pin || null, p_role: f.role === "admin" ? "admin" : "coach", p_view: f.view === "simple" ? "simple" : "full" });
    } catch (e) {
      f.busy = false; f.pin = e.code === "PIN_TAKEN" || e.code === "PIN_FORMAT" ? "" : f.pin;
      fail(edMsg(e), e.code === "PIN_TAKEN" || e.code === "PIN_FORMAT" ? "ed-pin" : e.code === "NAME_TAKEN" || e.code === "NAME_FORMAT" ? "ed-name" : "ed-save");
      if (e.code === "denied") verifySession();
      return;
    }
    const added = !f.id;
    E.form = null; S.focusId = "ed-add";   // drops the PIN from memory
    toast(added ? name + " is added. Tell them their PIN to sign in." : pin ? "Saved. " + name + "'s old PIN stops working now." : "Saved.");
    loadEditors(); verifySession();         // a new PIN for yourself signs you out; verifySession notices
  }
  async function removeEditor(id) {
    const E = edState(); if (!UUID_RE.test(String(id)) || E.busy) return;
    const who = (E.list || []).find(x => x.id === id);
    E.busy = true; render();
    try { await edRpc("admin_remove_editor", { p_token: session, p_id: id }); }
    catch (e) { E.busy = false; E.del = null; toast(edMsg(e)); render(); if (e.code === "denied") verifySession(); return; }
    E.busy = false; E.del = null; E.list = (E.list || []).filter(x => x.id !== id); S.focusId = "ed-add";
    toast((who ? who.name : "Co-captain") + " is removed. Their PIN stops working on every device.");
    loadEditors(); verifySession();
  }
  function edPanel() {
    if (!S.who || S.who.role !== "admin" || !S.canWrite) return "";
    const E = edState(); const f = E.form;
    if (E.list === null && !E.loading && !E.err) setTimeout(loadEditors, 0);
    const rows = (E.list || []).map(x => {
      const id = esc(x.id);
      if (E.del === x.id) return `<li class="edrow"><div class="confirm" role="alert" style="margin:0"><span>Remove ${esc(x.name)}? Their PIN stops working on every device.</span><button type="button" class="btn small danger" id="ed-del-yes" data-act="ed-del-yes" data-id="${id}"${E.busy ? " disabled" : ""}>${E.busy ? "Removing…" : "Remove"}</button><button type="button" class="btn small ghost" data-act="ed-del-no">Keep</button></div></li>`;
      return `<li class="edrow"><div><b>${esc(x.name)}</b><span class="sub">${x.role === "admin" ? "Admin" : "Coach"}</span></div><span class="btnrow"><button type="button" class="btn small" id="ed-edit-${id}" data-act="ed-edit" data-id="${id}">Edit</button><button type="button" class="btn small ghost danger-text" id="ed-del-${id}" data-act="ed-del" data-id="${id}">Remove</button></span></li>`;
    }).join("");
    const form = !f ? "" : `<form class="edform" id="edform" novalidate><h3 style="margin:0">${f.id ? "Edit " + esc(f.name || "co-captain") : "New co-captain"}</h3><div class="fields">` +
      `<label class="fld">Name<input type="text" id="ed-name" data-field="ed-name" value="${esc(f.name)}" maxlength="40" autocomplete="off" placeholder="First name"></label>` +
      `<label class="fld">${f.id ? "New PIN (blank keeps the old one)" : "PIN, 4 to 6 digits"}<span class="pinrow"><input type="${f.show ? "text" : "password"}" id="ed-pin" data-field="ed-pin" value="${esc(f.pin)}" inputmode="numeric" maxlength="6" autocomplete="new-password" placeholder="${f.id ? "Keep current PIN" : "PIN"}"><button type="button" class="btn small ghost" id="ed-show" data-act="ed-show" aria-pressed="${!!f.show}">${f.show ? "Hide" : "Show"}</button></span></label></div>` +
      `<div><div class="lbl">Role</div><div class="seg wide" role="group" aria-label="Role"><button type="button" id="ed-r-coach" data-act="ed-role" data-v="coach" aria-pressed="${f.role !== "admin"}">Coach</button><button type="button" id="ed-r-admin" data-act="ed-role" data-v="admin" aria-pressed="${f.role === "admin"}">Admin</button></div>` +
      `<p class="hint" style="margin-top:8px">${f.role === "admin" ? "Admins can change everything: lineups, players, league rules and co-captains." : "Coaches make lineups, add subs, and mark who's here or hurt."}</p></div>` +
      (f.err ? `<p class="banner" role="alert" style="margin:0">${esc(f.err)}</p>` : "") +
      `<div class="actions" style="margin-top:0"><button type="submit" class="btn primary" id="ed-save"${f.busy ? " disabled" : ""}>${f.busy ? "Saving…" : f.id ? "Save changes" : "Add co-captain"}</button><button type="button" class="btn ghost" id="ed-cancel" data-act="ed-cancel">Cancel</button></div></form>`;
    return `<section class="panel"><div class="sec-head"><h2>Co-captains</h2>${E.list ? `<span class="sub">${E.list.length} with a PIN</span>` : ""}` +
      (f ? "" : `<button type="button" class="btn small" id="ed-add" data-act="ed-add">+ Co-captain</button>`) + `</div>` +
      `<p class="sub" style="margin:0">Each co-captain signs in with their own PIN. Pick one here and tell them in person or by text.</p>` +
      (E.loading && !E.list ? `<p class="sub">Loading…</p>` : "") +
      (E.err ? `<p class="banner" role="alert" style="margin-top:12px">${esc(E.err)} <button type="button" class="btn small" data-act="ed-retry">Try again</button></p>` : "") +
      (E.list ? `<ul class="edlist">${rows}</ul>` : "") + form + `</section>`;
  }

  // started: when the read was sent. Anything this device changed or saved after that is newer than the read, so it stays.
  function applyState(j, started) {
    const toDocs = o => Object.keys(o || {}).map(id => ({ id: id, data: o[id] }));
    applyCol("players", toDocs(j.players), started); applyCol("games", toDocs(j.games), started);
    if (!keepMine("team/settings", started)) S.settings = normSettings(j.team && j.team.settings);
    S.got.players = S.got.games = S.got.settings = true;
  }
  let refreshing = false, again = false, keyUnchecked = false;
  async function refresh() {
    if (refreshing) { again = true; return; }
    refreshing = true;
    try {
      let res; const started = Date.now();
      try { res = await sb.from("docs").select("kind,id,data"); } catch (e) { res = { error: e }; }
      if (res.error || !Array.isArray(res.data)) throw res.error || new Error("no data");
      const j = { players: {}, games: {}, team: {} };
      res.data.forEach(r => { if (j[r.kind] && typeof r.id === "string") j[r.kind][r.id] = r.data; });
      S.slow = false;
      applyState(j, started);
      try { localStorage.setItem(CACHE_LS, JSON.stringify(j)); } catch (e) { /* storage blocked or full */ }
      schedRender(true);
      if (keyUnchecked) verifySession();
    } catch (e) {
      if (!S.slow) { S.slow = true; schedRender(true); }
    } finally {
      refreshing = false;
      if (again) { again = false; refresh(); }
    }
  }
  // Live: the database tells every open page when something changes. A slow poll covers a dropped connection.
  let liveT = 0;
  function goLive() {
    sb.channel("docs-live")
      .on("postgres_changes", { event: "*", schema: "public", table: "docs" }, () => { clearTimeout(liveT); liveT = setTimeout(refresh, 250); })
      .subscribe(status => { if (status === "SUBSCRIBED") refresh(); });
    setInterval(() => { if (!document.hidden) refresh(); }, 60000);
    document.addEventListener("visibilitychange", () => { if (!document.hidden) refresh(); });
  }

  async function boot() {
    staleKeyLink();
    S.canWrite = !!session && (!S.ui.teamView || route().v === "show");
    if (!sb) { S.mode = "nodb"; render(); return; }
    S.mode = "db";
    // Paint the last lineup this device saw right away, then replace it with the live one.
    try { const c = JSON.parse(localStorage.getItem(CACHE_LS) || "null"); if (c && typeof c === "object") applyState(c); } catch (e) { /* no cache */ }
    render();
    if (session) verifySession();
    await refresh();
    render();
    goLive();
  }
  function ready() { return S.got.players && S.got.games && S.got.settings; }

  function keepMine(path, started) { return S.pending.has(path) || (started != null && (S.touchedAt[path] || 0) >= started); }
  function applyCol(col, docs, started) {
    const cur = col === "players" ? S.players : S.games; const next = new Map();
    for (const d of docs) {
      const path = col + "/" + d.id;
      if (S.deleted.has(path)) continue;
      const mine = cur.get(d.id);
      if (mine && keepMine(path, started)) { next.set(d.id, mine); continue; }
      const fresh = col === "players" ? normPlayer(d.id, d.data) : normGame(d.id, d.data);
      // Update the same object in place, so a drag or picker that is open keeps working on the live game.
      if (mine) { Object.keys(mine).forEach(k => { if (!(k in fresh)) delete mine[k]; }); next.set(d.id, Object.assign(mine, fresh)); }
      else next.set(d.id, fresh);
    }
    cur.forEach((v, id) => { if (!next.has(id) && S.pending.has(col + "/" + id)) next.set(id, v); });
    if (col === "players") S.players = next; else S.games = next;
  }

  /* ---------- Saving: one write at a time per document, coalesced ---------- */
  const SV = {};
  function save(path, delay) {
    if (!S.canWrite || !store) return;
    S.deleted.delete(path); S.touchedAt[path] = Date.now();
    const st = SV[path] = SV[path] || { timer: null, inflight: false, dirty: false };
    S.pending.add(path); S.saveErr = false; updateSaveBadge();
    clearTimeout(st.timer);
    st.timer = setTimeout(() => { st.timer = null; flush(path); }, delay == null ? 500 : delay);
  }
  // Every game save also pins the subs' numbers (Sub 1, Sub 2...) so they stay the same from then on.
  const touch = g => { if ((g.subs && Object.keys(g.subs).length) || g.order.some(e => SUB_RE.test(e.p))) g.subs = subNums(g); save("games/" + g.id); };
  async function flush(path) {
    const st = SV[path]; if (!st) return;
    if (st.inflight) { st.dirty = true; return; }
    const body = bodyFor(path);
    if (!body) { S.pending.delete(path); updateSaveBadge(); return; }
    st.inflight = true;
    try { await writeOnce(path, body); S.lastSaved = Date.now(); }
    catch (e) { onWriteErr(e); }
    finally {
      // A read that started before this write landed may bring back the older copy; touchedAt tells refresh to keep ours.
      st.inflight = false; S.touchedAt[path] = Date.now();
      if (st.dirty) { st.dirty = false; flush(path); }
      else if (!st.timer) S.pending.delete(path);
      updateSaveBadge();
    }
  }
  async function writeOnce(path, body) {
    try { await store.set(path, body); }
    catch (e) { if (e && e.code === "unavailable") { await sleep(400 + Math.random() * 900); await store.set(path, body); } else throw e; }
  }
  function onWriteErr(e) {
    const code = e && e.code; S.saveErr = true;
    if (code === "session_expired" || code === "role_denied") { handleAuthErr(code); return; }
    if (code === "invalid_argument" && !S.writeKnown) { S.canWrite = false; toast("You can view these lineups but not change them."); schedRender(); return; }
    if (code === "revoked" || code === "not_granted" || code === "capability_disabled" || code === "capability_removed") { S.canWrite = false; toast("Editing isn't available on this page right now."); schedRender(); return; }
    if (code === "quota_exceeded") { toast("Storage is full. Delete a few old games, then try again."); return; }
    if (code === "resource_exhausted") { toast("Saving too fast. Wait a moment, then try again."); return; }
    toast("Couldn't save that change. Check your connection and try again.");
  }
  function bodyFor(path) {
    const i = path.indexOf("/"); const c = path.slice(0, i), id = path.slice(i + 1);
    if (c === "players") {
      const p = S.players.get(id);
      return p ? { name: p.name, sex: p.sex, active: p.active, available: p.available, bat: p.bat, batExp: p.batExp, fieldExp: p.fieldExp, positions: p.positions.slice(), dnp: p.dnp.slice(), injury: p.injury, maxInnings: p.maxInnings, posRating: Object.assign({}, p.posRating || {}), ...(p.tags ? { tags: Object.assign({}, p.tags) } : {}), ...(p.core ? { core: true } : {}), ...(p.lg ? { lg: true } : {}), ...(p.cflex ? { cflex: true } : {}) } : null;
    }
    if (c === "games") {
      const g = S.games.get(id);
      return g ? { date: g.date, opponent: g.opponent, home: g.home || "", level: g.level || "", runs: { us: (g.runs && g.runs.us || []).slice(0, g.innings), them: (g.runs && g.runs.them || []).slice(0, g.innings) }, innings: g.innings, order: g.order.map(e => ({ p: e.p, pos: e.pos.slice() })), ns: (g.ns || []).slice(), final: g.final ? { us: g.final.us, them: g.final.them } : null, subs: Object.assign({}, g.subs || {}), archived: !!g.archived, createdAt: g.createdAt || new Date().toISOString(), updatedAt: new Date().toISOString() } : null;
    }
    if (path === "team/settings") return Object.assign({}, S.settings);
    return null;
  }
  function cancelSave(path) { const st = SV[path]; if (st) { clearTimeout(st.timer); st.timer = null; st.dirty = false; } S.pending.delete(path); }
  function removeDoc(path) { cancelSave(path); S.deleted.add(path); updateSaveBadge(); return store.del(path).catch(onWriteErr); }

  /* ---------- Undo (this device, this game) ---------- */
  function snap(g) {
    if (U.gid !== g.id) { U.gid = g.id; U.stack = []; }
    U.stack.push(JSON.stringify({ order: g.order, innings: g.innings, ns: g.ns || [] }));
    if (U.stack.length > 40) U.stack.shift();
  }
  const canUndo = g => !!g && U.gid === g.id && U.stack.length > 0;
  function undo(g) {
    if (!canUndo(g)) return false;
    const s = JSON.parse(U.stack.pop());
    g.order = s.order.map(e => ({ p: e.p, pos: fit(e.pos, s.innings) })); g.innings = s.innings; g.ns = Array.isArray(s.ns) ? s.ns : [];
    touch(g); return true;
  }

  /* ---------- Rules ---------- */
  function analyze(g) {
    const n = g.innings, st = S.settings, minW = st.minWomenOnField, menMax = Math.max(0, 10 - minW);
    const P = g.order.map(e => { const pl = S.players.get(e.p); return { e: e, pl: pl, sex: pl ? pl.sex : "U", inj: pl ? pl.injury : "healthy", maxInn: pl ? pl.maxInnings : n }; });
    const names = nameMap(g);
    const C = {};
    const add = (key, level, inn, text) => { (C[key] = C[key] || []).push({ level: level, inn: inn, text: text }); };
    const innings = [];
    for (let i = 0; i < n; i++) {
      const holders = {}; let women = 0, men = 0, blanks = 0, wE = 0, mE = 0;
      P.forEach((x, idx) => {
        const p = x.e.pos[i] || "";
        if (p === "OUT") return;
        if (x.inj !== "batonly") { if (x.sex === "F") wE++; else mE++; }
        if (!p) { blanks++; return; }
        if (p === "EH") return;
        (holders[p] = holders[p] || []).push(idx);
        if (x.sex === "F") women++; else men++;
        const f = fitOf(x.pl, p);
        if (f === "dnp") add("dnp", "fail", i, `${names.get(x.e.p)} is at ${p}, a spot they should not play`);
        else if (f === "unlisted") add("listed", "note", i, `${names.get(x.e.p)} is at ${p}, which is not one of their usual spots`);
        if (x.inj === "batonly") add("injury", "fail", i, `${names.get(x.e.p)} is set to bat only but is in the field`);
      });
      const fielders = women + men;
      const maxPossible = Math.min(10, wE + Math.min(mE, menMax));
      const missing = FIELD.filter(p => !holders[p]);
      const dupes = FIELD.filter(p => holders[p] && holders[p].length > 1);
      const dupIdx = new Set(); dupes.forEach(p => holders[p].forEach(x => dupIdx.add(x)));
      const reqW = Math.min(minW, wE);
      if (missing.length && 10 - missing.length < maxPossible) add("fielders", "fail", i, `Nobody is covering ${listText(missing)}`);
      else if (missing.length) add("fielders", "note", i, `Not enough players to cover ${listText(missing)}`);
      if (dupes.length) add("dupes", "fail", i, `${listText(dupes)} ${plural(dupes.length, "has", "have")} two players`);
      if (women < reqW) add("women", "fail", i, `Need at least ${reqW} ${plural(reqW, "woman", "women")} on the field, only ${women} playing`);
      if (men > menMax) add("men", "fail", i, `Too many men on the field: ${men} (the limit is ${menMax})`);
      if (blanks) add("blanks", "note", i, `${blanks} ${plural(blanks, "player has", "players have")} no spot`);
      innings.push({ holders, women, men, fielders, missing, dupes, dupIdx, reqW, blanks });
    }
    const sits = g.order.map(e => e.pos.filter(p => p === "EH").length);
    const fielded = g.order.map(e => e.pos.filter(isField).length);
    // With a big roster the bench max can be impossible (16 players, 6 innings = 36 sits, only 32 allowed at 2 each).
    // The lowest max that can work is the fair share, so anything above that is a real problem and the rest is a note.
    const playing = P.filter(x => x.inj !== "batonly").length;
    const fairMax = Math.max(playing > 10 ? Math.ceil(n * (playing - 10) / playing) : 0, levelOf(g.level || st.level).p.cap || 0);
    const extraSit = [];
    P.forEach((x, idx) => {
      if (x.inj === "healthy" && sits[idx] > Math.max(st.maxSits, fairMax)) add("bench", "fail", null, `${names.get(x.e.p)} sits ${sits[idx]} innings (max ${Math.max(st.maxSits, fairMax)})`);
      else if (x.inj === "healthy" && sits[idx] > st.maxSits) extraSit.push(names.get(x.e.p));
      if (x.inj === "limited" && fielded[idx] > x.maxInn) add("injury", "fail", null, `${names.get(x.e.p)} fields ${fielded[idx]} innings (limit ${x.maxInn})`);
    });
    if (extraSit.length) add("bench", "note", null, `${listText(extraSit)} sit ${plural(extraSit.length, "more than", "more than")} ${st.maxSits}. With ${playing} players the bench max of ${st.maxSits} can't hold for everyone`);
    const runs = ALG.spacingRuns(g.order.map(e => sexKey(e.p) === "M"), st.maxMenInRow, st.wrapOrder);
    const streakIdx = new Set();
    runs.forEach(r => { r.forEach(k => streakIdx.add(k)); const wraps = r[r.length - 1] < r[0]; add("spacing", "fail", null, `Spots ${r[0] + 1}-${r[r.length - 1] + 1}: ${r.length} men bat in a row${wraps ? " (wrapping to the top)" : ""}, limit ${st.maxMenInRow}`); });
    const defs = [
      ["fielders", "All 10 spots covered"], ["dupes", "No one double-booked"], ["women", `${minW}+ women on the field`], ["men", `Max ${menMax} men on the field`],
      ["bench", `Bench limit ${st.maxSits}`], ["dnp", "No bad spots"], ["injury", "Injury limits"], ["spacing", "Batting order mix"],
      ["listed", "Usual spots"], ["blanks", "No empty squares"]
    ];
    const chips = defs.map(d => { const items = C[d[0]] || []; const level = items.some(x => x.level === "fail") ? "fail" : items.length ? "note" : "ok"; return { key: d[0], label: d[1], level: level, items: items }; });
    const fails = chips.reduce((a, c) => a + c.items.filter(x => x.level === "fail").length, 0);
    const notes = chips.reduce((a, c) => a + c.items.filter(x => x.level === "note").length, 0);
    const innFlag = range(n).map(i => { let lv = ""; chips.forEach(c => c.items.forEach(x => { if (x.inn === i) lv = x.level === "fail" || lv === "fail" ? "fail" : "note"; })); return lv; });
    return { innings, chips, fails, notes, innFlag, sits, fielded, streakIdx, womenAvail: P.filter(x => x.sex === "F").length };
  }
  function statusPill(A) {
    if (A.fails) return `<span class="state bad">${A.fails} to fix</span>`;
    if (A.notes) return `<span class="state warn">Looks good · ${A.notes} ${plural(A.notes, "heads-up", "heads-ups")}</span>`;
    return `<span class="state ok">Looks good</span>`;
  }

  /* ---------- Lineup actions ---------- */
  function assign(g, idx, i, pos) {
    const me = g.order[idx]; const cur = me.pos[i] || "";
    if (cur === pos) return "";
    let msg = "";
    if (isField(pos)) {
      const j = g.order.findIndex((e, k) => k !== idx && e.pos[i] === pos);
      if (j >= 0) {
        g.order[j].pos[i] = cur === "OUT" ? "" : cur;
        const nm = nameMap(g).get(g.order[j].p);
        msg = !cur || cur === "OUT" ? `${nm} has no spot in inning ${i + 1} now` : cur === "EH" ? `${nm} sits inning ${i + 1} now` : `${nm} moves to ${cur} in inning ${i + 1}`;
      }
    }
    me.pos[i] = pos;
    return msg;
  }
  function spaced(order) { return ALG.spaceOrder(order, e => sexKey(e.p) === "M", S.settings.maxMenInRow, S.settings.wrapOrder); }
  // Learning from saved games. A game only learns from games dated before it.
  let learnCache = { key: null, val: null };
  // Archived games (tests, scratch lineups) never teach Auto-fill and never count in stats.
  function liveGames() { return Array.from(S.games.values()).filter(g => !g.archived); }
  // Only games already played teach it: a lineup saved for today or later (a plan or a test) is not history yet.
  function learnCutoff(d) { const t = todayIso(); return d && d < t ? d : t; }
  // New = first game was within the last couple (2 or fewer earlier games, counting none). Subs never count.
  const NEW_GAMES = 2;
  function isNewPlayer(L, pid) { return !SUB_RE.test(pid) && !!S.players.get(pid) && (L.H[pid] ? L.H[pid].games : 0) <= NEW_GAMES; }
  // The "play new players more" option only applies to Normal and Easy games.
  const newerOn = lvKey => S.ui.newer !== false && levelOf(lvKey || S.settings.level).k !== "tough";
  function newPlayers(g) { const L = learnedBefore(g); return g.order.filter(e => isNewPlayer(L, e.p)).map(e => ({ p: e.p, games: L.H[e.p] ? L.H[e.p].games : 0 })); }
  function learnedBefore(g) { return ALG.learn(liveGames(), learnCutoff(g ? g.date : ""), g ? g.id : ""); }
  function learnedAll() {
    const day = todayIso();
    if (learnCache.key !== S.games || learnCache.day !== day) learnCache = { key: S.games, day: day, val: ALG.learn(liveGames(), day, "") };
    return learnCache.val;
  }
  function playedText(h, max) {
    if (!h || !h.tot) return "";
    const total = Object.values(h.raw).reduce((a, v) => a + v, 0);
    return Object.keys(h.raw).sort((a, b) => h.raw[b] - h.raw[a]).slice(0, max || 4).map(q => `${q} ${Math.round(100 * h.raw[q] / total)}%`).join(" · ");
  }
  // Roster batting order first; anyone without one slots in at their usual spot from past games; batting experience breaks ties.
  // The game level decides how much batting experience moves people (tough: best hitters first; easy: loose, with a shuffle
  // for newer hitters). A player with a limited injury drops a couple of spots. Men-in-a-row spacing is applied afterwards.
  function battingOrder(order, L, lv) {
    const n = order.length; lv = lv || levelOf(S.settings.level).p;
    const key = e => {
      const pl = S.players.get(e.p); const h = L && L.H[e.p]; const past = h && h.conf >= 0.3 ? 1 + h.avgSpot * (n - 1) : 0;
      if (pl && pl.bat) return past ? (pl.bat + past) / 2 : pl.bat; // the usual slot, blended with where they actually batted lately
      return past || 40;
    };
    const score = new Map();
    order.forEach(e => {
      const pl = S.players.get(e.p); const bx = pl && pl.batExp ? pl.batExp : 3;
      const jit = lv.bj ? lv.bj * Math.random() * (bx >= 4 ? 0.25 : 1) : 0;
      const hh = L && L.H[e.p]; const sitUp = lv.bs && hh ? lv.bs * hh.sitPct * hh.conf : 0; // easy games: whoever sat more lately bats higher
      score.set(e.p, lv.rw * key(e) - lv.bw * bx - sitUp + (pl && pl.injury === "limited" ? 2 : 0) + jit);
    });
    const sorted = order.slice().sort((a, b) => {
      const pa = S.players.get(a.p), pb = S.players.get(b.p);
      return (score.get(a.p) - score.get(b.p)) || ((pb ? pb.batExp : 0) - (pa ? pa.batExp : 0)) || byFull(pa, pb);
    });
    return spaced(sorted);
  }
  // The depth chart as Auto-fill sees it today: saved order first, then everyone else tagged ★ or ✓ at the spot.
  function depthNow() {
    const L = learnedAll();
    return ALG.depthChart(Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id) && p.tags).map(p => ({ id: p.id, tags: p.tags, w: L.H[p.id] ? L.H[p.id].pos : {}, exp: p.fieldExp || 3 })), S.settings.depth);
  }
  function rebuild(g, from) {
    const L = learnedBefore(g); const chart = depthNow(), here = new Set(g.order.map(e => e.p));
    const drkOf = id => { const m = {}; FIELD.forEach(q => { m[q] = chart[q].filter(x => here.has(x)).indexOf(id); }); return m; };
    if (from < 0) g.order = battingOrder(g.order, L, levelOf(g.level || S.settings.level).p);
    const rows = g.order.map((e, idx) => {
      const pl = S.players.get(e.p);
      return { pos: e.pos, sex: pl ? pl.sex : "M", inj: pl ? pl.injury : "healthy", maxInn: pl ? pl.maxInnings : g.innings, exp: SUB_RE.test(e.p) ? 1 : pl && pl.fieldExp ? pl.fieldExp : 3, bexp: SUB_RE.test(e.p) ? 1 : pl && pl.batExp ? pl.batExp : 3, sub: SUB_RE.test(e.p), positions: pl ? pl.positions : [], dnp: pl ? pl.dnp : [], call: pl && pl.call ? pl.call : [], hist: L.H[e.p] || null, owed: ALG.owed(L, e.p), drk: pl && pl.tags ? drkOf(e.p) : null, rate: pl && pl.posRating ? pl.posRating : null, core: !!(pl && pl.core), lg: !!(pl && pl.lg), cflex: !!(pl && pl.cflex), isnew: newerOn(g.level) && isNewPlayer(L, e.p), idx: idx };
    });
    const lv = levelOf(g.level || S.settings.level).p;
    ALG.planDefense(rows, { n: g.innings, from: Math.max(0, from), minW: S.settings.minWomenOnField, maxSits: S.settings.maxSits, strategy: lv.strategy || S.settings.sitStrategy, histW: HIST_W[S.settings.histWeight], variety: lv.variety, stick: lv.stick, unl: lv.unl, core: lv.core, ew: lv.ew, hw: lv.hw, share: lv.share, turn: lv.turn, sfair: lv.sfair, sexp: lv.sexp, capw: lv.capw, subw: lv.subw, lowb: lv.lowb, hs: lv.hs, rk: lv.rk, pq: lv.pq, hq: lv.hq, fw: lv.fw, late: lv.late, lateP: lv.lateP, sk: lv.sk, cap: lv.cap, lp: lv.lp, wsh: lv.wsh, fin: lv.fin, spr: lv.spr, ow: lv.ow, dw: lv.dw, stw: lv.stw, fst: lv.fst, cw: lv.cw, lgw: lv.lgw, hm: lv.hm, nw: newerOn(g.level) ? 45 : 0 });
    return L;
  }
  function toggleAvail(g, pid) {
    const idx = g.order.findIndex(e => e.p === pid);
    if (idx >= 0) { g.order.splice(idx, 1); return; }
    if (g.ns) g.ns = g.ns.filter(x => x !== pid);
    g.order.push({ p: pid, pos: fit([], g.innings) });
  }
  // A no-show (said yes, didn't come): out of the batting order and every inning, but kept on the lineup crossed out.
  // Subs aren't on the roster, so they are just removed.
  function markNoShow(g, idx) {
    const pid = g.order[idx].p; g.order.splice(idx, 1);
    if (!SUB_RE.test(pid) && !(g.ns || []).includes(pid)) g.ns = (g.ns || []).concat([pid]);
  }
  // Re-plan the open innings after a no-show, so the lineup is complete again. Undo is at the top.
  function replanAfterNoShow(g, from, nm) {
    if (!g.order.length) { render(); return; }
    const f = Math.max(0, Math.min(from, g.innings - 1));
    rebuild(g, f); touch(g);
    const A2 = analyze(g);
    // Undo is a button on the toast and in the full-screen header, so the change can be reviewed and reversed in one tap.
    const msg = `${nm} is a no-show: crossed out, lineup updated from inning ${f + 1}.${A2.fails ? " " + A2.fails + " " + plural(A2.fails, "thing is", "things are") + " still to fix." : ""}`;
    S.focusId = "sh-undo"; render();
    undoToast(msg, () => { if (undo(g)) { S.focusId = route().v === "show" ? "sh-undo" : "btn-undo"; render(); toast(`Undone: ${nm} is back as before.`); } }, 15000);
  }

  function chatText(g) {
    const names = nameMap(g);
    const lines = [`${teamName()}${g.opponent ? " vs " + g.opponent : ""} · ${fmtLong(g.date)}`, "", "Batting order, then where you play each inning (1 to " + g.innings + "):"];
    g.order.forEach((e, idx) => lines.push(`${idx + 1}. ${names.get(e.p)}: ${range(g.innings).map(i => { const p = e.pos[i]; return p === "OUT" ? "-" : p === "EH" ? "Bench" : p || "?"; }).join(", ")}`));
    lines.push("", "Bench = sitting that inning, still batting");
    return lines.join("\n");
  }
  function sheetTsv(g) {
    const k = Math.min(g.innings, 6);
    return g.order.map((e, idx) => {
      const pl = S.players.get(e.p); const f = pl && pl.sex === "F";
      const pos = range(k).map(i => { const v = e.pos[i] || ""; return v === "EH" ? (f ? "EH-F" : "EH-M") : v === "OUT" ? "" : v; });
      return [idx + 1, f ? "Female" : "Male", pl ? pl.name : "", ""].concat(pos).join("\t");
    }).join("\n");
  }

  /* ---------- Printable lineup card (PDF) ---------- */
  let jspdfP = null;
  function loadJsPDF() {
    if (window.jspdf) return Promise.resolve();
    if (!jspdfP) jspdfP = new Promise((res, rej) => { const s = document.createElement("script"); s.src = JSPDF_URL; s.onload = () => res(); s.onerror = () => { jspdfP = null; rej(new Error("jsPDF failed to load")); }; document.head.appendChild(s); });
    return jspdfP;
  }
  async function printCard(g) {
    const cl = window.claude;
    let dl = null;
    if (cl && typeof cl.use === "function") {
      try { dl = await cl.use("downloads"); } catch (e) { dl = null; }
      if (!dl) { toast("Saving files isn't available in this view."); return; }
    }
    toast("Building the lineup card…");
    try { await loadJsPDF(); } catch (e) { toast("Couldn't load the PDF maker. Check your connection and try again."); return; }
    let blob;
    try { blob = buildPdf(g); } catch (e) { toast("Couldn't build the PDF."); return; }
    const fname = `lineup-${g.date || "game"}${g.opponent ? "-" + slug(g.opponent) : ""}.pdf`;
    if (dl) {
      try { await dl.save({ filename: fname, data: blob }); toast("Lineup card saved"); }
      catch (e) { const c = e && e.code; toast(c === "declined" ? "Download canceled" : c === "rate_limited" ? "A download prompt is already open." : "Couldn't save the PDF here."); }
    } else {
      if (S.ui.pdfUrl) URL.revokeObjectURL(S.ui.pdfUrl);
      S.ui.pdfUrl = URL.createObjectURL(blob); S.ui.pdfSize = blob.size; render(); toast("Lineup card ready");
    }
  }
  function buildPdf(g) {
    const doc = new window.jspdf.jsPDF({ unit: "pt", format: "letter" });
    const A = analyze(g); const n = g.innings; const names = nameMap(g);
    const L = 40, R = 572; let y = 52;
    const line = (x1, y1, x2, y2, w) => { doc.setLineWidth(w || 0.6); doc.line(x1, y1, x2, y2); };
    doc.setFont("helvetica", "bold"); doc.setFontSize(22); doc.text("LINEUP CARD", L, y);
    doc.setFont("helvetica", "normal"); doc.setFontSize(9); doc.setTextColor(90);
    doc.text(`${teamName()}  |  ${g.order.length} batters`, L, y + 14); doc.setTextColor(0);
    // Header fields: [label, value, x, label width, line end, baseline]
    [["Opponent", g.opponent || "", 300, 45, R, y - 12], ["Date", fmtLong(g.date), 300, 26, 452, y + 4], ["Time", "", 458, 26, R, y + 4], ["Field", "", 300, 26, R, y + 20]].forEach(f => {
      doc.setFont("helvetica", "bold"); doc.setFontSize(8); doc.text(f[0], f[2], f[5]);
      doc.setFont("helvetica", "normal"); doc.setFontSize(9); doc.text(String(f[1]), f[2] + f[3], f[5], { maxWidth: f[4] - f[2] - f[3] - 2 });
      line(f[2] + f[3] - 2, f[5] + 3, f[4], f[5] + 3, 0.4);
    });
    y += 32; line(L, y, R, y, 1.2);
    y += 18; doc.setFont("helvetica", "bold"); doc.setFontSize(11); doc.text("BATTING ORDER", L, y);
    y += 8;
    const cNum = 22, cName = 150, cSex = 28;
    const xInn0 = L + cNum + cName + cSex;
    const cInn = Math.min(48, (R - xInn0 - 70) / n);
    const xNote = xInn0 + cInn * n;
    const rowH = 18; const top = y;
    const colX = k => k === 0 ? L : k === 1 ? L + cNum : k === 2 ? L + cNum + cName : k < 3 + n ? xInn0 + cInn * (k - 3) : xNote;
    const colW = k => k === 0 ? cNum : k === 1 ? cName : k === 2 ? cSex : k < 3 + n ? cInn : R - xNote;
    const drawRow = (cells, yy, bold, shade) => {
      if (shade) { doc.setFillColor(235, 238, 243); doc.rect(L, yy, R - L, rowH, "F"); }
      doc.setFontSize(9.5);
      cells.forEach((c, k) => {
        const t = c && typeof c === "object" ? c : { t: c };
        doc.setFont("helvetica", t.dim ? "italic" : bold ? "bold" : "normal"); doc.setTextColor(t.dim ? 120 : 0);
        const left = k === 1 || k === 3 + n;
        doc.text(String(t.t == null ? "" : t.t), left ? colX(k) + 4 : colX(k) + colW(k) / 2, yy + 12.5, { align: left ? "left" : "center", maxWidth: colW(k) - 6 });
      });
      doc.setTextColor(0);
      line(L, yy + rowH, R, yy + rowH, 0.4);
    };
    drawRow(["#", "Player", "M/F"].concat(range(n).map(i => "Inn " + (i + 1))).concat(["Note"]), y, true, true);
    y += rowH;
    g.order.forEach((e, idx) => {
      const pl = S.players.get(e.p);
      const goneAt = e.pos.indexOf("OUT");
      const note = [injTag(pl), goneAt >= 0 ? "Left after " + goneAt : ""].filter(Boolean).join(", ");
      drawRow([idx + 1, fullName(pl), pl && pl.sex !== "U" ? pl.sex : ""].concat(range(n).map(i => { const p = e.pos[i]; return p === "EH" ? { t: "Bench", dim: true } : p === "OUT" ? { t: "out", dim: true } : p || ""; })).concat([note]), y, false, false);
      y += rowH;
    });
    range(n + 4).forEach(k => line(colX(k), top, colX(k), y, 0.4)); line(R, top, R, y, 0.4); line(L, top, R, top, 0.4);
    y += 22; doc.setFont("helvetica", "bold"); doc.setFontSize(11); doc.text("SCORE", L, y); y += 8;
    const sCols = ["Team"].concat(range(n).map(i => String(i + 1))).concat(["Extra", "R"]);
    const sw = (R - L - 70) / (sCols.length - 1);
    const sx = k => (k === 0 ? L : L + 70 + sw * (k - 1));
    doc.setFillColor(235, 238, 243); doc.rect(L, y, R - L, 16, "F");
    doc.setFontSize(9);
    sCols.forEach((c, k) => doc.text(c, k === 0 ? L + 4 : sx(k) + sw / 2, y + 11, { align: k === 0 ? "left" : "center" }));
    ["Us", "Them"].forEach((t, r) => doc.text(t, L + 4, y + 16 + 24 * r + 15));
    const sH = 64;
    [0, 16, 40, 64].forEach(dy => line(L, y + dy, R, y + dy, 0.5));
    sCols.forEach((c, k) => line(sx(k), y, sx(k), y + sH, 0.5)); line(R, y, R, y + sH, 0.5);
    y += sH + 20;
    doc.setFont("helvetica", "normal"); doc.setFontSize(9.5);
    doc.text("[  ] Home    [  ] Away        Result:  [  ] W   [  ] L   [  ] T        Notes: ______________________________", L, y);
    y += 20; doc.setFont("helvetica", "bold"); doc.setFontSize(9);
    const failTexts = []; A.chips.forEach(c => c.items.forEach(x => { if (x.level === "fail") failTexts.push((x.inn != null ? "Inn " + (x.inn + 1) + ": " : "") + x.text); }));
    doc.text(failTexts.length ? `Rule check: ${failTexts.length} ${plural(failTexts.length, "issue", "issues")}` : "Rule check: all league rules pass", L, y);
    doc.setFont("helvetica", "normal"); doc.setFontSize(8.5); doc.setTextColor(70);
    const st = S.settings;
    const legend = `Bench = sitting that inning, still bats. F = women. Lim N = injured, fields at most N innings. Bat only = hits, no defense. Rules: max ${st.maxMenInRow} men in a row${st.wrapOrder ? " (order wraps)" : ""}, ${st.minWomenOnField}+ women on defense, bench max ${st.maxSits}, never a Do Not Play spot.` + (failTexts.length ? " Issues: " + failTexts.slice(0, 6).join("; ") + "." : "") + ` Printed ${new Date().toLocaleString("en-US")}.`;
    doc.text(doc.splitTextToSize(legend, R - L), L, y + 12);
    doc.setTextColor(0);
    // Defense diamonds, six per page
    const bw = (R - L - 14) / 2, bh = 222;
    range(n).forEach(i => {
      const j = i % 6;
      if (j === 0) {
        doc.addPage();
        doc.setFont("helvetica", "bold"); doc.setFontSize(16); doc.text("DEFENSE BY INNING", L, 50);
        doc.setFont("helvetica", "normal"); doc.setFontSize(9); doc.setTextColor(90);
        doc.text(`${teamName()}${g.opponent ? " vs " + g.opponent : ""}  |  ${fmtLong(g.date)}`, L, 64); doc.setTextColor(0);
      }
      const bx = L + (j % 2) * (bw + 14), by = 78 + Math.floor(j / 2) * (bh + 8);
      doc.setLineWidth(0.6); doc.rect(bx, by, bw, bh);
      doc.setFont("helvetica", "bold"); doc.setFontSize(10); doc.text(`Inning ${i + 1}`, bx + 8, by + 14);
      doc.setFont("helvetica", "normal"); doc.setFontSize(8.5); doc.text(`${A.innings[i].women} women on D`, bx + bw - 8, by + 14, { align: "right" });
      const sc = Math.min((bw - 16) / 360, (bh - 46) / 300), ox = bx + (bw - 360 * sc) / 2, oy = by + 18;
      const P = (x, yy) => [ox + x * sc, oy + yy * sc];
      doc.setLineWidth(0.5);
      const a = P(180, 262), b = P(16, 98), c = P(344, 98), d1 = P(244, 198), d2 = P(180, 134), d3 = P(116, 198);
      doc.line(a[0], a[1], b[0], b[1]); doc.line(a[0], a[1], c[0], c[1]);
      doc.line(a[0], a[1], d1[0], d1[1]); doc.line(d1[0], d1[1], d2[0], d2[1]); doc.line(d2[0], d2[1], d3[0], d3[1]); doc.line(d3[0], d3[1], a[0], a[1]);
      let prev = null;
      for (let t = 0; t <= 20; t++) { const ang = Math.PI * (1.25 + 0.5 * t / 20); const q = P(180 + 232 * Math.cos(ang), 262 + 232 * Math.sin(ang)); if (prev) doc.line(prev[0], prev[1], q[0], q[1]); prev = q; }
      const holders = A.innings[i].holders;
      FIELD.forEach(p => {
        const q = P(SPOT[p][0], SPOT[p][1]);
        const who = (holders[p] || []).map(k => names.get(g.order[k].p)).join(" / ") || "open";
        doc.setFont("helvetica", "bold"); doc.setFontSize(6.5); doc.setTextColor(110); doc.text(p, q[0], q[1] - 1, { align: "center" });
        doc.setFontSize(8.5); doc.setTextColor(0); doc.text(who, q[0], q[1] + 8, { align: "center" });
      });
      const bench = g.order.filter(e => e.pos[i] === "EH").map(e => names.get(e.p));
      doc.setFont("helvetica", "normal"); doc.setFontSize(8); doc.text(doc.splitTextToSize("Bench: " + (bench.length ? bench.join(", ") : "none"), bw - 16), bx + 8, by + bh - 10);
    });
    return doc.output("blob");
  }

  /* ---------- Routing ---------- */
  // Captains and coaches who are not previewing Team view.
  function isEditor() { return !!S.canWrite && !(S.hasKey && S.ui.teamView); }
  function route() {
    let h = ""; try { h = decodeURIComponent((location.hash || "").slice(1)); } catch (e) { h = ""; }
    // Only captains and coaches edit; everyone else opening a game link sees the board.
    if (h.indexOf("game-") === 0) return { v: isEditor() ? "game" : "show", id: h.slice(5) };
    // The old game-day page is gone; its saved links open the full-screen board.
    if (h.indexOf("card-") === 0) return { v: "show", id: h.slice(5) };
    if (h.indexOf("show-") === 0) return { v: "show", id: h.slice(5) };
    if (h === "season" || h === "roster" || h === "history" || h === "tags" || h === "depth") return { v: h };
    return { v: "games" };
  }
  function sortedGames() { return liveGames().sort((a, b) => (b.date || "").localeCompare(a.date || "") || (b.createdAt || "").localeCompare(a.createdAt || "")); }
  function currentGame() {
    const t = todayIso();
    const up = liveGames().filter(g => g.date && g.date >= t).sort((a, b) => a.date.localeCompare(b.date));
    return up[0] || sortedGames()[0] || null;
  }

  /* ---------- Rendering ---------- */
  let raf = 0;
  function inputBusy() { const a = document.activeElement; return !!(a && a.closest && (a.closest("#view") || a.closest("#sheet-root")) && /^(INPUT|SELECT|TEXTAREA)$/.test(a.tagName) && a.type !== "checkbox" && a.type !== "radio"); }
  function schedRender(fromData) {
    if (fromData && (S.pointerDown || S.dragging || inputBusy())) { S.needRender = true; return; }
    if (raf) return;
    raf = setTimeout(() => { raf = 0; render(); }, 16);
  }
  function flushDeferred() {
    if (!S.needRender) return;
    setTimeout(() => { if (S.needRender && !S.pointerDown && !S.dragging && !inputBusy()) render(); }, 40);
  }

  function render() {
    if (S.dragging) { S.needRender = true; return; }
    S.needRender = false;
    const a = document.activeElement;
    let fid = S.focusId, sel = null;
    if (!fid && a && a.id && a !== document.body) {
      fid = a.id;
      if (a.tagName === "INPUT" && a.type === "text") { try { sel = [a.selectionStart, a.selectionEnd]; } catch (e) { sel = null; } }
    }
    S.focusId = null;
    { const rv = route().v; if (rv === "games" || rv === "history") S.ui.lastTab = rv; }
    const showing = route().v === "show"; document.body.classList.toggle("showing", showing); stage(showing);
    // Signed-in captains and coaches can always manage from the full-screen board, even while previewing Team view.
    // People without a PIN stay view-only: the database refuses their saves anyway.
    if (S.hasKey && S.ui.teamView) S.canWrite = showing;
    renderTop();
    document.getElementById("banner").innerHTML = bannerHtml();
    document.getElementById("view").innerHTML = viewHtml();
    document.getElementById("sheet-root").innerHTML = sheetHtml();
    if (fid) {
      const el = document.getElementById(fid);
      if (el) { try { el.focus({ preventScroll: true }); if (sel && el.setSelectionRange) el.setSelectionRange(sel[0], sel[1]); } catch (e) { /* not focusable */ } }
    }
    if (S.ui.copyFocus) { S.ui.copyFocus = false; const ta = document.getElementById("copy-ta"); if (ta) { ta.focus(); ta.select(); } }
    pvRestore();
    spotHl(null);
  }

  function renderTop() {
    // A game page lights up the tab it was opened from (Lineup or History).
    const r = route(); const cur = r.v === "game" ? backTab() : r.v === "tags" || r.v === "depth" ? "roster" : r.v;
    const ICON = {
      games: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="5" y="4" width="14" height="17" rx="2.5"/><path d="M9 4.5V3h6v1.5M9 10h6M9 14h6M9 18h3"/></svg>',
      history: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3.8 12a8.2 8.2 0 1 0 2.4-5.8"/><path d="M3.5 3.8v4.6h4.6"/><path d="M12 7.5V12l3 2"/></svg>',
      season: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M5 20V11M12 20V5M19 20v-7"/></svg>',
      roster: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="9" cy="8" r="3.5"/><path d="M2.5 20c.6-3.6 3.2-5.5 6.5-5.5s5.9 1.9 6.5 5.5M16 4.8a3.4 3.4 0 0 1 0 6.4M18 14.8c2 .6 3.3 2.4 3.6 5"/></svg>'
    };
    const tabs = [["games", "Lineup"], ["history", "History"], ["season", "Stats"]];
    if (S.canWrite && S.mode !== "nodb") tabs.push(["roster", "Players"]);
    document.getElementById("top").innerHTML =
      `<div class="bar-in"><a class="brand" id="tab-home" href="#games">${PLATE}<span>${brandHtml()}</span></a>` +
      `${viewSwitch()}<nav class="tabs" aria-label="Sections">${tabs.map(t => `<a id="tab-${t[0]}" href="#${t[0]}"${cur === t[0] ? ' aria-current="page"' : ""}>${ICON[t[0]]}<span>${t[1]}</span></a>`).join("")}</nav>` +
      `<span class="save" id="savebadge">${esc(saveText())}</span></div>`;
  }
  function brandHtml() { return esc(teamName()); }
  function backTab() { return S.ui.lastTab === "games" ? "games" : "history"; }
  function backLink() { return backTab() === "games" ? `<a class="back" href="#games">← Lineup</a>` : `<a class="back" href="#history">← Game history</a>`; }
  // Captains get a switch to see exactly what the team sees, and back.
  function viewSwitch() {
    if (S.mode === "nodb") return "";
    if (!S.hasKey) return S.canSignIn ? `<button type="button" class="btn small signin" id="btn-signin" data-act="signin-open">Captain sign in</button>` : "";
    const t = !!S.ui.teamView;
    return `<div class="viewsw" role="group" aria-label="Choose what you see"><button type="button" id="vw-captain" data-act="view-captain" aria-pressed="${!t}">Captain</button><button type="button" id="vw-team" data-act="view-team" aria-pressed="${t}">Team view</button></div>`;
  }
  function saveText() {
    if (S.mode === "connecting") return "Connecting…";
    if (S.mode === "nodb") return "";
    if (!S.canWrite) return S.slow ? "Offline" : "Live";
    if (S.pending.size) return "Saving…";
    if (S.saveErr) return "Not saved";
    if (S.mode === "local") return "This browser only";
    return S.lastSaved ? "All changes saved" : "Live";
  }
  function updateSaveBadge() { const el = document.getElementById("savebadge"); if (el) el.textContent = saveText(); }
  function bannerHtml() {
    const b = [];
    if (S.hasKey && S.ui.teamView) b.push("You are previewing what the team sees. Tap Captain at the top to edit.");
    if (S.mode === "local") b.push("This copy only saves on this device.");
    if (S.slow) b.push("Can't reach the saved lineups yet. What you see may be out of date.");
    if (S.liveErr) b.push("Live updates stopped. Reopen this page to reconnect.");
    return b.map(t => `<div class="banner">${esc(t)}</div>`).join("");
  }

  function viewHtml() {
    if (S.mode === "nodb") return `<section class="panel empty">${PLATE_BIG}<h1>Almost ready</h1><p class="sub">This site is not connected to its data yet.</p></section>`;
    if (S.mode === "connecting" || !ready()) return `<section class="panel loading" aria-busy="true"><div class="ld-bar"></div><p class="sub">Loading lineups…</p></section>`;
    const r = route();
    if (r.v === "game") return viewEditor(r.id);
    if (r.v === "show") return viewShow(r.id);
    if (r.v === "season") return viewSeason();
    if (r.v === "history") return viewHistory();
    if (r.v === "roster" && S.canWrite) return viewRoster();
    if (r.v === "tags" && S.canWrite) return viewTags();
    if (r.v === "depth" && S.canWrite) return viewDepth();
    return viewGames();
  }
  function missingGame() { return `<section class="panel empty"><h2>Game not found</h2><p class="sub">It may have been deleted.</p><a class="btn" href="#games">Back to lineups</a></section>`; }
  function outputs() {
    const pdf = S.ui.pdfUrl ? `<section class="panel"><a class="btn primary" href="${S.ui.pdfUrl}" download="lineup-card.pdf" target="_blank" rel="noopener">Save the lineup card (PDF, ${Math.max(1, Math.round((S.ui.pdfSize || 0) / 1024))} KB)</a></section>` : "";
    const txt = S.ui.copyText != null ? `<section class="panel"><label class="fld" for="copy-ta">Copy this text</label><textarea id="copy-ta" class="copy-ta" readonly rows="8">${esc(S.ui.copyText)}</textarea></section>` : "";
    return pdf + txt;
  }

  /* Home */
  function helpOff() { return !!S.ui.helpOff; }
  function ordinal(n) { const s = ["th", "st", "nd", "rd"], v = n % 100; return n + (s[(v - 20) % 10] || s[v] || s[0]); }
  function meHtml(g) {
    if (!g.order.length) return "";
    const names = nameMap(g);
    const opts2 = g.order.map(e => ({ id: e.p, nm: fullName(S.players.get(e.p)) })).sort((a, b) => a.nm.localeCompare(b.nm))
      .map(o => `<option value="${esc(o.id)}"${S.ui.me === o.id ? " selected" : ""}>${esc(o.nm)}</option>`).join("");
    const idx = S.ui.me ? g.order.findIndex(e => e.p === S.ui.me) : -1;
    let out = "";
    if (idx >= 0) {
      const e = g.order[idx];
      out = `<p class="me-bat">${esc(names.get(e.p))}, you bat <b>${ordinal(idx + 1)}</b>. Here is where you play:</p><div class="me-out">` +
        range(g.innings).map(i => { const p = e.pos[i]; const b = p === "EH" || p === "OUT" || !p;
          return `<div class="me-i${i % 2 === 0 ? " band" : ""}${b ? " bench" : ""}"><small>Inning ${i + 1}</small><b>${p === "EH" ? "Bench" : p === "OUT" ? "Out" : p || "?"}</b>${p && POSNAME[p] && p !== "EH" && p !== "OUT" ? `<small>${esc(POSNAME[p])}</small>` : p === "EH" ? "<small>sitting this inning</small>" : ""}</div>`; }).join("") + `</div>`;
    }
    return `<section class="panel me"><h2>Where do I play?</h2><label class="fld me-sel">Pick your name<select id="me-sel" data-field="me"><option value="">Choose your name</option>${opts2}</select></label>${out}</section>`;
  }
  function guideCard() {
    return `<section class="panel guide"><div class="sec-head"><h2>How this works</h2><button class="btn small ghost" data-act="help-off">Got it, hide this</button></div><ol>` +
      `<li><div><b>Start a new lineup</b><span>Pick the game date, then tap everyone who is here.</span></div></li>` +
      `<li><div><b>The app fills it in</b><span>It chooses the batting order and where everyone plays each inning, using what it knows about your players.</span></div></li>` +
      `<li><div><b>Check, change, then send</b><span>A green box means it is ready. Tap any square to change a spot. Then tap "Send in group chat".</span></div></li></ol></section>`;
  }
  function viewGames() {
    const games = sortedGames(); const cur = currentGame(); const w = S.canWrite;
    let h = "";
    // Captains and coaches land straight on a new lineup every time: no next-game card, no history link.
    if (w) return newGameHtml(games[0], true);
    if (w && !S.ui.newOpen) {
      h += `<section class="cta"><h2>Make a lineup</h2><p>Pick the date and who is here. The app fills in the batting order and every position for you.</p><button class="btn big" id="btn-new" data-act="new-open">Start a new lineup</button></section>`;
    }
    if (w && S.ui.newOpen) h += newGameHtml(games[0]);
    if (w && !helpOff() && !S.ui.newOpen) h += guideCard();
    if (cur) {
      h += `<section class="nextup"><div class="sec-head"><h1>${cur.date && cur.date >= todayIso() ? "Next game" : "Last game"}</h1><div class="btnrow">` + showBtn(cur.id, !w) +
        `<button class="btn" data-act="copy-text" data-gid="${esc(cur.id)}">Send in group chat</button>` +
        `<button class="btn" data-act="print" data-gid="${esc(cur.id)}">Save printable copy</button>` +
        (w ? `<a class="btn primary" href="#game-${esc(cur.id)}">Change lineup</a>` : "") +
        `</div></div>${outputs()}${meHtml(cur)}${cardHtml(cur)}</section>`;
    }
    if (!games.length) return h + noGamesHtml();
    return h + `<a class="hist-link" id="go-history" href="#history">${ICON_HIST}<span><b>Game history</b><small>${games.length} ${plural(games.length, "game", "games")}${recordText(games) ? " · " + esc(recordText(games)) : ""}</small></span><span class="chev" aria-hidden="true">›</span></a>`;
  }
  const ICON_HIST = '<svg viewBox="0 0 24 24" width="24" height="24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3.8 12a8.2 8.2 0 1 0 2.4-5.8"/><path d="M3.5 3.8v4.6h4.6"/><path d="M12 7.5V12l3 2"/></svg>';
  function noGamesHtml() {
    const w = S.canWrite;
    return `<div class="panel empty">${PLATE_BIG}<h2>No games yet</h2><p class="sub">${w ? (S.players.size ? "Tap Start a new lineup to make your first one." : "Add your players on the Players tab first, then make a lineup.") : "The lineup shows up here once a captain adds a game."}</p>${w && route().v === "history" ? `<a class="btn primary" href="#games">Make a lineup</a>` : ""}</div>`;
  }
  // Season record from games with a score, e.g. "Record 4-2" or "Record 4-2-1".
  function recordText(games) {
    let wn = 0, l = 0, t = 0;
    games.forEach(g => { if (!hasScore(g)) return; const a = totalRuns(g, "us"), b = totalRuns(g, "them"); if (a > b) wn++; else if (a < b) l++; else t++; });
    return wn + l + t ? `Record ${wn}-${l}${t ? "-" + t : ""}` : "";
  }
  // Every game, split into what's coming up (soonest first) and what's been played (newest first).
  function viewHistory() {
    const games = sortedGames(); const t = todayIso();
    const up = games.filter(g => g.date && g.date >= t).reverse(), past = games.filter(g => !(g.date && g.date >= t));
    const ed = isEditor();
    const impBtn = ed && !S.ui.imp ? `<button type="button" class="btn small" id="imp-open" data-act="imp-open">Import old games</button>` : "";
    const volBtn = ed && !S.ui.vol ? `<button type="button" class="btn small" id="vol-open" data-act="vol-open">Add scores from Volo</button>` : "";
    let h = `<section class="games-sec"><div class="sec-head"><h1>Game history</h1><div class="sh-r">${recordText(games) ? `<span class="rec">${esc(recordText(games))}</span>` : ""}${volBtn}${impBtn}</div></div>`;
    if (ed && S.ui.vol) h += volHtml();
    if (ed && S.ui.imp) h += impHtml();
    if (!games.length) return h + noGamesHtml() + `</section>`;
    const arch = ed ? Array.from(S.games.values()).filter(g => g.archived).sort((a, b) => (b.date || "").localeCompare(a.date || "")) : [];
    if (ed && games.length) h += `<p class="sw-tip"><span class="tip-touch">${canAdmin() ? "Swipe a game left to delete it, or right to archive it." : "Swipe a game right to archive it."}</span><span class="tip-mouse">Archive hides a game from history, stats and Auto-fill.${canAdmin() ? " Delete removes it for good after 6 seconds." : ""}</span></p>`;
    if (up.length) h += `<h2 class="gl-h">Coming up</h2><ol class="glist">${up.map(gameRow).join("")}</ol>`;
    if (past.length) h += `<h2 class="gl-h">Played</h2><ol class="glist">${past.map(gameRow).join("")}</ol>`;
    // Archived: kept, but out of history, stats and what Auto-fill learns from.
    if (arch.length) h += `<details class="archbox" id="arch"${S.ui.archOpen ? " open" : ""}><summary>Archived (${arch.length})</summary><p class="sub">Hidden from history and stats. Auto-fill doesn't learn from these. Swipe right or use Restore to bring one back.</p><ol class="glist">${arch.map(gameRow).join("")}</ol></details>`;
    return h + `</section>`;
  }
  function gameRow(g) {
    const st = stubParts(g.date); const women = g.order.filter(e => sexKey(e.p) === "F").length;
    let chip = "";
    if (S.canWrite) chip = !g.order.length ? `<span class="state">Empty</span>` : statusPill(analyze(g));
    const ed = isEditor() && route().v === "history";
    const href = (S.canWrite ? "#game-" : "#show-") + g.id;
    const row = `<a class="grow" href="${esc(href)}"${ed ? ' draggable="false"' : ""}><span class="stub" aria-hidden="true"><span class="dow">${esc(st.dow)}</span><span class="day">${esc(st.day)}</span><span class="mon">${esc(st.mon)}</span></span>` +
      `<span class="ginfo"><span class="gtitle">${g.opponent ? "vs " + esc(g.opponent) : "Opponent not set"}${hasScore(g) ? ` <span class="gscore ${resultText(g)[0] === "W" ? "w" : resultText(g)[0] === "L" ? "l" : "t"}">${esc(resultText(g))}</span>` : ""}</span><span class="gmeta">${esc(fmtLong(g.date))} · ${g.order.length} playing · ${women} ${plural(women, "woman", "women")}</span></span>${chip}</a>`;
    if (!ed) return `<li>${row}</li>`;
    // Swipe right: archive (or bring back). Swipe left: delete, admins only. The buttons also work from the keyboard.
    const what = esc((g.opponent ? "vs " + g.opponent + ", " : "") + fmtLong(g.date)); const del = canAdmin();
    return `<li class="swr" data-gid="${esc(g.id)}"${del ? ' data-del="1"' : ""}><div class="sw-acts">` +
      `<button type="button" class="sw-a sw-arch" id="arch-${esc(g.id)}" data-act="gr-arch" data-gid="${esc(g.id)}" aria-label="${g.archived ? "Bring back" : "Archive"} ${what}">${ICON_ARCH}<span>${g.archived ? "Restore" : "Archive"}</span></button>` +
      (del ? `<button type="button" class="sw-a sw-del" id="del-${esc(g.id)}" data-act="gr-del" data-gid="${esc(g.id)}" aria-label="Delete ${what}">${ICON_DEL}<span>Delete</span></button>` : "") +
      `</div>${row}</li>`;
  }
  const ICON_ARCH = '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3" y="4" width="18" height="5" rx="1.5"/><path d="M5 9v9a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V9M10 13h4"/></svg>';
  const ICON_DEL = '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7h16M9 7V4h6v3M6 7l1 13h10l1-13M10 11v6M14 11v6"/></svg>';
  // Archive is a plain save anyone who can edit may do; delete waits 6 seconds so Undo can take it back.
  function gameAction(kind, id) {
    const g = S.games.get(id); if (!g) { render(); return; }
    if (kind === "arch") {
      if (!guard()) { render(); return; }
      g.archived = !g.archived; learnCache.key = null; save("games/" + id, 0);
      toast(g.archived ? "Archived. Auto-fill won't learn from it." : "Back in history");
      render(); return;
    }
    if (!adminGuard()) { render(); return; }
    if (S.ui.delPending) finishDelete(S.ui.delPending);
    const path = "games/" + id; cancelSave(path); S.deleted.add(path); S.games.delete(id); learnCache.key = null;
    const p = { g: g, timer: 0 }; p.timer = setTimeout(() => finishDelete(p), 6000); S.ui.delPending = p;
    render();
    undoToast("Game deleted", () => {
      if (S.ui.delPending !== p) return; clearTimeout(p.timer); S.ui.delPending = null;
      S.deleted.delete(path); S.games.set(g.id, g); learnCache.key = null; render(); toast("Game restored");
    });
  }
  function finishDelete(p) { clearTimeout(p.timer); if (S.ui.delPending === p) S.ui.delPending = null; removeDoc("games/" + p.g.id); }
  // Leaving the app inside the Undo window still deletes.
  window.addEventListener("pagehide", () => { if (S.ui.delPending) finishDelete(S.ui.delPending); });
  document.addEventListener("visibilitychange", () => { if (document.visibilityState === "hidden" && S.ui.delPending) finishDelete(S.ui.delPending); });
  document.addEventListener("toggle", ev => { if (ev.target && ev.target.id === "arch") S.ui.archOpen = ev.target.open; }, true);

  // History rows follow the finger: past the act distance (45% of the row, at most 200px on wide tablets) it acts on release;
  // a shorter swipe leaves the button showing. A mouse never swipes: it gets the Archive and Delete buttons beside the row.
  let sw = null;
  const swAct = w => Math.min(w * 0.45, 200);
  function closeSwipes(except) { document.querySelectorAll("li.swr").forEach(l => { if (l !== except && l._open) setOpen(l, 0); }); }
  function setOpen(li, x) { li._open = x; const r = li.querySelector(".grow"); if (r) r.style.transform = x ? `translateX(${x}px)` : ""; li.dataset.dir = x < 0 ? "del" : x > 0 ? "arch" : ""; li.classList.remove("armed"); }
  function eatClick() { S.suppressClick = true; setTimeout(() => { S.suppressClick = false; }, 400); }
  document.addEventListener("pointerdown", ev => {
    const li = ev.target.closest && ev.target.closest("li.swr");
    if (!li || ev.button > 0 || ev.pointerType === "mouse" || ev.target.closest(".sw-a")) { if (!li) closeSwipes(null); return; }
    closeSwipes(li);
    sw = { li: li, row: li.querySelector(".grow"), x0: ev.clientX, y0: ev.clientY, base: li._open || 0, dx: li._open || 0, on: false, id: ev.pointerId };
  });
  document.addEventListener("pointermove", ev => {
    if (!sw || ev.pointerId !== sw.id) return;
    const dx = ev.clientX - sw.x0, dy = ev.clientY - sw.y0;
    if (!sw.on) {
      if (Math.abs(dy) > 12 && Math.abs(dy) > Math.abs(dx)) { sw = null; return; }
      if (Math.abs(dx) < 10) return;
      sw.on = true; sw.li.classList.add("dragging"); try { sw.row.setPointerCapture(ev.pointerId); } catch (e) { /* older browsers */ }
    }
    const w = sw.li.clientWidth; let x = Math.max(-w, Math.min(w, sw.base + dx));
    if (x < 0 && !sw.li.dataset.del) x = 0;
    sw.dx = x; sw.row.style.transform = `translateX(${x}px)`;
    sw.li.dataset.dir = x < 0 ? "del" : x > 0 ? "arch" : "";
    sw.li.classList.toggle("armed", Math.abs(x) > swAct(w));
  });
  function endSwipe(ev) {
    if (!sw || ev.pointerId !== sw.id) return; const s = sw; sw = null;
    if (!s.on) { if (s.base) { setOpen(s.li, 0); eatClick(); } return; }
    eatClick(); s.li.classList.remove("dragging");
    const w = s.li.clientWidth, id = s.li.dataset.gid;
    if (ev.type === "pointerup" && s.dx < -swAct(w)) { s.row.style.transform = `translateX(${-w}px)`; setTimeout(() => gameAction("del", id), 160); return; }
    if (ev.type === "pointerup" && s.dx > swAct(w)) { s.row.style.transform = `translateX(${w}px)`; setTimeout(() => gameAction("arch", id), 160); return; }
    setOpen(s.li, s.dx < -60 ? -110 : s.dx > 60 ? 110 : 0);
  }
  document.addEventListener("pointerup", endSwipe);
  document.addEventListener("pointercancel", endSwipe);
  function gameOptions(excludeId, selected) {
    return sortedGames().filter(x => x.id !== excludeId && x.order.length).map(x => `<option value="${esc(x.id)}"${x.id === selected ? " selected" : ""}>${esc(fmtLong(x.date))}${x.opponent ? " vs " + esc(x.opponent) : ""} · ${x.order.length} players</option>`).join("");
  }
  // Players and positions of a past game, for a game with n innings. Skips anyone who has left the team.
  function copyOrder(src, n) {
    return src.order.filter(e => { const p = S.players.get(e.p); return p && p.active; }).map(e => ({ p: e.p, pos: fit(e.pos.map(x => x === "OUT" ? "" : x), n) }));
  }
  function ngState() {
    if (!S.ui.ng) {
      const last = sortedGames()[0];
      S.ui.ng = { day: todayIso(), date: defaultNextDate(last), opp: "", src: last ? last.id : "", subM: 0, subF: 0, more: false, sel:new Set(Array.from(S.players.values()).filter(p => p.active && p.available).map(p => p.id)) };
    }
    // Left open overnight and the date never touched: follow today.
    if (S.ui.ng.day && S.ui.ng.day !== todayIso() && S.ui.ng.date === S.ui.ng.day) { S.ui.ng.day = todayIso(); S.ui.ng.date = S.ui.ng.day; }
    return S.ui.ng;
  }
  function homeSeg(cur, act) { return `<div class="seg" role="group" aria-label="Home or away">${["home", "away"].map(v => `<button type="button" id="${act}-${v}" data-act="${act}" data-v="${v}" aria-pressed="${cur === v}">${v === "home" ? "Home" : "Away"}</button>`).join("")}</div>`; }
  // One screen: game details and who is here together, so there is no second step to go back from.
  // Home or away is left for game day (board or editor): nobody knows it until the umpire says so.
  function newGameHtml(last, landing) {
    const ng = ngState();
    const list = Array.from(S.players.values()).filter(p => p.active && !/^sub-/.test(p.id)).sort(byFull);
    const sel = list.filter(p => ng.sel.has(p.id)); const subM = ng.subM || 0, subF = ng.subF || 0;
    const wc = sel.filter(p => p.sex === "F").length + subF; const total = sel.length + subM + subF;
    const need = S.settings.minWomenOnField; const lv = levelOf(ng.level || S.settings.level);
    const warn = wc < need ? `<p class="banner" style="margin-top:12px">You need at least ${need} women to fill the field. Right now ${wc} ${plural(wc, "is", "are")} picked. Add a woman sub if someone is filling in.</p>` : "";
    const subCtl = (sex, label, c) => `<div class="subctl"><span class="dot sx-${sex}" aria-hidden="true"></span><span class="subname">${label}</span>` +
      `<button type="button" class="btn small" id="ng-sub-${sex}-less" data-act="ng-sub" data-sex="${sex}" data-d="-1" aria-label="One less ${label.toLowerCase()}"${c ? "" : " disabled"}>−</button>` +
      `<b aria-live="polite">${c}</b>` +
      `<button type="button" class="btn small" id="ng-sub-${sex}-more" data-act="ng-sub" data-sex="${sex}" data-d="1" aria-label="One more ${label.toLowerCase()}"${c >= MAX_SUBS ? " disabled" : ""}>+</button></div>`;
    const past = last ? gameOptions("", ng.src) : "";
    const mode = ng.mode === "copy" && past ? "copy" : ng.mode === "empty" ? "empty" : ng.mode === "shot" ? "shot" : "fill";
    // Three ways to start. Each card says what it does; the form below shows only what that way needs.
    const modes = NG_MODES.map(([k, label, desc, icon]) => `<button type="button" class="ng-mode" id="ng-mode-${k}" data-act="ng-mode" data-v="${k}" aria-pressed="${mode === k}"${k === "copy" && !past ? " disabled" : ""}>${icon}<b>${label}</b><small>${k === "copy" && !past ? "No past games yet." : desc}</small></button>`).join("");
    const who = mode === "copy" ? "" : mode === "shot" ? shotHtml(ng) :
      `<div class="sec-head ng-who"><h3>Who's here?</h3><span class="sub">Tap a name to take someone out or put them back.</span></div>` +
      (past ? `<div class="loader ng-same"><label class="fld">Same players as<select id="ng-roster-src" data-field="ng-same">${gameOptions("", ng.same || ng.src)}</select></label><button type="button" class="btn" data-act="ng-use-game">Use those players</button></div>` : "") +
      `<div class="pickgrid">${list.map(p => `<button type="button" class="pick" id="pick-${esc(p.id)}" data-act="ng-toggle" data-pid="${esc(p.id)}" aria-pressed="${ng.sel.has(p.id)}"><span class="tick" aria-hidden="true">✓</span>${esc(fullName(p))}<small class="${p.sex === "F" ? "f" : "m"}">${p.sex === "F" ? "F" : "M"}</small></button>`).join("")}</div>` +
      `<p class="sub" style="margin-top:14px">Someone filling in? Add subs. They show as Sub (F) or Sub (M).</p><div class="subrow">${subCtl("F", "Women subs", subF)}${subCtl("M", "Men subs", subM)}</div>` +
      `<p class="hint" style="font-weight:600;color:var(--ink)">${total} playing · ${wc} ${plural(wc, "woman", "women")}${subM + subF ? ` · ${subM + subF} ${plural(subM + subF, "sub", "subs")}` : ""}</p>${warn}`;
    const make = { fill: "Make this lineup", empty: "Start the lineup", copy: "Copy the lineup", shot: "Make this week's lineup" }[mode];
    return `<form class="panel newgame" id="newform" novalidate><h2>New lineup</h2><div class="ng-modes" role="group" aria-label="How to start">${modes}</div><div class="fields">` +
      `<label class="fld">Game date<input type="date" id="ng-date" data-field="ng-date" value="${esc(ng.date)}"></label>` +
      `<label class="fld">Who are you playing? (optional)<input type="text" id="ng-opp" data-field="ng-opp" value="${esc(ng.opp)}" placeholder="Team name" maxlength="80" autocomplete="off" enterkeyhint="done"></label></div>` +
      (mode === "copy" ? `<label class="fld" style="margin-top:14px">Which game?<select id="ng-src" data-field="ng-src">${past}</select></label>` : "") +
      who + (mode === "fill" ? ngPreviewHtml(lv) : "") +
      `<div class="actions"><button type="button" class="btn primary big" id="ng-make" data-act="ng-make" data-mode="${mode}">${make}</button>${landing ? "" : `<button type="button" class="btn ghost" data-act="new-close">Cancel</button>`}</div></form>`;
  }
  const NG_MODES = [
    ["fill", "Auto-fill", "Pick who's here. The app sets the batting order and every position.", '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 3l1.8 4.6L18 9l-4.2 1.4L12 15l-1.8-4.6L6 9l4.2-1.4zM18 15l.9 2.1L21 18l-2.1.9L18 21l-.9-2.1L15 18l2.1-.9z"/></svg>'],
    ["empty", "From scratch", "Pick who's here. You set the order and positions yourself.", '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 20h4L19 9l-4-4L4 16zM13.5 6.5l4 4"/></svg>'],
    ["shot", "From a screenshot", "Upload Adrian's Google Sheet screenshot. Batting order and positions come straight from it.", '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3" y="5" width="18" height="14" rx="2"/><circle cx="8.5" cy="10.5" r="1.5"/><path d="M21 16l-5-5-8 8"/></svg>'],
    ["copy", "Copy a past game", "Same players and spots as an old lineup. Change anything after.", '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="8" y="8" width="12" height="12" rx="2"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/></svg>']
  ];
  // Auto-fill preview: the same players planned at each game level, without saving anything.
  // Kept until who's here, the date or the team data change, so Make this lineup saves exactly what is on screen.
  const PV_TAB = { tough: "Tough", normal: "Normal", easy: "Easy" };
  const PV_LEAD = { tough: "Depth chart starters play most and finish. Nobody sits more than 3.", normal: "Sits spread out, max 3. Missed games and past sits even out. Best players finish.", easy: "Everyone gets about the same time. Shared spots take turns." };
  let ngPrev = { key: "", plans: null };
  function ngKey(ng, n, date) {
    const pl = Array.from(S.players.values()).filter(p => ng.sel.has(p.id) && !SUB_RE.test(p.id)).map(p => [p.id, p.sex, p.positions, p.dnp, p.fieldExp, p.batExp, p.bat, p.injury, p.maxInnings, p.posRating]);
    const gm = liveGames().map(g => g.id + g.date + g.order.length).sort().join();
    return JSON.stringify([date, n, ng.subF || 0, ng.subM || 0, pl, gm, S.settings.minWomenOnField, S.settings.maxSits, S.settings.maxMenInRow, S.settings.wrapOrder, S.settings.histWeight, todayIso()]);
  }
  function ngPlans() {
    const ng = ngState(); const n = S.settings.innings; const date = isDate(ng.date) ? ng.date : todayIso();
    const key = ngKey(ng, n, date);
    if (ngPrev.key === key) return ngPrev.plans;
    const ids = Array.from(S.players.values()).filter(p => ng.sel.has(p.id) && !SUB_RE.test(p.id)).map(p => p.id);
    const subs = []; for (let k = 1; k <= (ng.subF || 0); k++) subs.push(subId("F", k)); for (let k = 1; k <= (ng.subM || 0); k++) subs.push(subId("M", k));
    let plans = null;
    if (ids.length + subs.length) {
      // Subs not made yet get stand-ins for this preview only; they are taken out again right after.
      const temp = subs.filter(id => !S.players.has(id));
      temp.forEach(id => S.players.set(id, subDoc(id, id.charAt(4).toUpperCase())));
      try {
        plans = {};
        LEVELS.forEach(l => {
          const g = { id: "preview", date: date, level: l.k, innings: n, order: ids.concat(subs).map(p => ({ p: p, pos: fit([], n) })) };
          rebuild(g, -1);
          const names = nameMap(g);
          plans[l.k] = g.order.map(e => { const pl = S.players.get(e.p); return { p: e.p, pos: e.pos.slice(), name: names.get(e.p), sex: pl ? pl.sex : "U", fits: e.pos.map(x => fitOf(pl, x)) }; });
        });
      } finally { temp.forEach(id => S.players.delete(id)); }
    }
    ngPrev = { key: key, plans: plans };
    return plans;
  }
  function ngPreviewHtml(lv) {
    const plans = ngPlans(); const n = S.settings.innings;
    const head = `<div class="sec-head pv-head"><h3>How tough is this game?</h3><span class="sub">Swipe or tap to compare. You get the one on screen.</span></div>` +
      `<div class="seg wide" role="group" aria-label="Game level">${LEVELS.map(l => `<button type="button" id="ng-lv-${l.k}" data-act="ng-level" data-v="${l.k}" aria-pressed="${lv.k === l.k}" aria-label="${esc(l.label)}">${esc(PV_TAB[l.k] || l.label)}</button>`).join("")}</div>`;
    if (!plans) return head + `<p class="sub" style="margin-top:10px">Tap who's here to see the lineup.</p>`;
    const panes = LEVELS.map(l => {
      const rows = plans[l.k]; let field = 0, usual = 0, fresh = 0, dnp = 0, call = 0;
      rows.forEach(r => r.fits.forEach(f => { if (f !== "bench" && f !== "out" && f !== "blank") field++; if (f === "primary") usual++; if (f === "unlisted") fresh++; if (f === "dnp") dnp++; if (f === "call") call++; }));
      const sits = rows.filter(r => !SUB_RE.test(r.p)).map(r => r.pos.filter(x => x === "EH").length);
      const lo = sits.length ? Math.min.apply(null, sits) : 0, hi = sits.length ? Math.max.apply(null, sits) : 0;
      const stats = `<div class="pv-stats"><span><b>${field ? Math.round(100 * usual / field) : 0}%</b> at a ★ primary spot</span><span>Sits <b>${lo === hi ? lo : lo + "–" + hi}</b> each</span>` +
        (fresh ? `<span class="warn"><b>${fresh}</b> new ${plural(fresh, "spot", "spots")}</span>` : "") + (call ? `<span class="warn"><b>${call}</b> ⚑ your call, check ${plural(call, "it", "them")}</span>` : "") + (dnp ? `<span class="warn"><b>${dnp}</b> at an ✕ Off spot</span>` : "") + `</div>`;
      const body = rows.map((r, i) => `<tr><td class="pv-n">${i + 1}</td><td class="pv-nm">${esc(r.name)}${r.sex === "F" ? '<span class="pf" aria-label="woman">F</span>' : ""}</td>` +
        r.pos.map((x, k) => `<td><span class="pc fit-${r.fits[k]}" title="${esc(POSNAME[x] || "not set")}">${x === "EH" ? "–" : esc(x || "?")}</span></td>`).join("") +
        `<td class="pv-s">${r.pos.filter(x => x === "EH").length}</td></tr>`).join("");
      return `<section class="pv-pane" data-lv="${l.k}" aria-label="${esc(l.label)} lineup"><p class="pv-lead">${esc(PV_LEAD[l.k] || l.desc)}</p>${stats}` +
        `<table class="pvgrid"><colgroup><col class="c-n"><col>${range(n).map(() => '<col class="c-i">').join("")}<col class="c-s"></colgroup>` +
        `<thead><tr><th scope="col">#</th><th scope="col" class="pv-nm">Batter</th>${range(n).map(i => `<th scope="col">${i + 1}</th>`).join("")}<th scope="col">Sits</th></tr></thead><tbody>${body}</tbody></table></section>`;
    }).join("");
    return head + `<div class="pv" id="ng-pv" tabindex="0" aria-label="Lineup preview for each game level">${panes}</div>` +
      `<div class="pv-legend">${fitLegendHtml()}</div>`;
  }
  // Tabs follow the strip as it is swiped; a tap on a tab slides the strip.
  function pvSync(k) { document.querySelectorAll('[data-act="ng-level"]').forEach(b => b.setAttribute("aria-pressed", String(b.dataset.v === k))); }
  function pvRestore() {
    const pv = document.getElementById("ng-pv"); if (!pv || !S.ui.ng) return;
    const k = LEVELS.findIndex(l => l.k === levelOf(S.ui.ng.level || S.settings.level).k);
    pv.scrollLeft = Math.max(0, k) * pv.clientWidth;
  }
  let pvTimer = 0;
  document.addEventListener("scroll", ev => {
    const pv = ev.target; if (!pv || pv.id !== "ng-pv") return;
    clearTimeout(pvTimer);
    pvTimer = setTimeout(() => {
      const ng = S.ui.ng; if (!ng || !pv.isConnected || !pv.clientWidth) return;
      const l = LEVELS[Math.max(0, Math.min(LEVELS.length - 1, Math.round(pv.scrollLeft / pv.clientWidth)))];
      if (levelOf(ng.level || S.settings.level).k !== l.k) { ng.level = l.k; pvSync(l.k); }
    }, 120);
  }, true);

  /* Dugout card */
  function cardHtml(g) {
    const names = nameMap(g); const n = g.innings;
    const rows = g.order.map((e, idx) => {
      const sx = sexKey(e.p); const pl = S.players.get(e.p); const tag = injTag(pl);
      return `<tr><td class="cnum"><span class="num">${idx + 1}</span></td><td class="cn"><span class="sx sx-${sx}" title="${sexLabel(sx)}">${sx === "U" ? "?" : sx}</span>${nmHtml(e.p, names.get(e.p))}${tag ? `<span class="tagi">${esc(tag)}</span>` : ""}</td>` +
        range(n).map(i => `<td${i % 2 === 0 ? ' class="band"' : ""}>${posTag(e.pos[i])}</td>`).join("") + `</tr>`;
    }).join("");
    const table = g.order.length
      ? `<div class="tablewrap"><table class="cardgrid"><thead><tr><th scope="col">#</th><th scope="col" class="cn">Batter</th>${range(n).map(i => `<th scope="col"${i % 2 === 0 ? ' class="band"' : ""}>${i + 1}</th>`).join("")}</tr></thead><tbody>${rows}</tbody></table></div>`
      : `<p class="pad sub">No players in this lineup yet.</p>`;
    return `<article class="card"><header class="card-head"><span class="ch-team">${esc(teamName())}</span><span class="ch-game">${g.opponent ? `<span class="vs">vs</span><b>${esc(g.opponent)}</b>` : `<span class="vs">Game day</span>`}<span class="dt">${esc(fmtLong(g.date))}${g.home ? " · " + (g.home === "home" ? "Home" : "Away") : ""}${hasScore(g) ? " · " + esc(resultText(g)) : ""}</span></span></header>` +
      `<div class="card-body"><div>${table}</div><div class="card-field">${fieldBlock(g, names)}</div></div></article>`;
  }
  function posTag(p) { return p === "EH" ? `<span class="t eh">Bench</span>` : p === "OUT" ? `<span class="t out">out</span>` : p ? `<span class="t">${esc(p)}</span>` : `<span class="t none">?</span>`; }

  /* Full-screen board for a tablet at the field: the diamond on the left, batting order by inning on the right, sized to fit without scrolling. */
  function viewShow(id) {
    const g = S.games.get(id); if (!g) return missingGame();
    const names = nameMap(g); const n = g.innings; const i = Math.max(0, Math.min(S.ui.inn, n - 1));
    const w = S.canWrite; const A = analyze(g); const sel = w ? S.ui.dsel : null;
    const benchE = g.order.filter(e => e.pos[i] === "EH");
    const cls = (k, extra) => { const c = (k === i ? "cur" : k % 2 === 0 ? "band" : "") + (extra ? " " + extra : ""); return c.trim() ? ` class="${c.trim()}"` : ""; };
    const flag = k => A.innFlag[k] ? `<span class="flag${A.innFlag[k] === "fail" ? " bad" : ""}"></span>` : "";
    const rows = g.order.map((e, idx) => {
      const sx = sexKey(e.p); const pl = S.players.get(e.p); const pid = esc(e.p);
      const hot = A.sits[idx] > S.settings.maxSits && (!pl || pl.injury === "healthy");
      const num = w ? `<button type="button" class="handle" id="drag-${pid}" data-drag="${idx}" aria-label="Batting ${idx + 1}, ${esc(names.get(e.p))}. Drag to move in the order.">${idx + 1}</button>` : `<span class="num">${idx + 1}</span>`;
      const cells = range(n).map(k => {
        const p = e.pos[k] || ""; const bad = A.innings[k].dupIdx.has(idx) || (isField(p) && fitOf(pl, p) === "dnp");
        const tag = bad ? posTag(p).replace('class="t', 'class="t bad') : posTag(p);
        return w ? `<td${cls(k)}><button type="button" class="bcell" id="c-${pid}-${k}" data-act="pick" data-pid="${pid}" data-i="${k}" aria-label="${esc(names.get(e.p))}, inning ${k + 1}: ${p ? POSNAME[p] : "not set"}. Tap to change, drag onto another player to swap.">${tag}</button></td>`
          : `<td${cls(k)} data-act="inn" data-i="${k}">${tag}</td>`;
      }).join("");
      // Captains tap a name for no-shows and players who leave mid-game.
      const nm = w ? `<button type="button" class="nm" id="bp-${pid}" data-act="bp-open" data-pid="${pid}" aria-label="${esc(names.get(e.p))}: didn't show up or left the game">${nmHtml(e.p, names.get(e.p))}</button>` : nmHtml(e.p, names.get(e.p));
      return `<tr data-idx="${idx}"${A.streakIdx.has(idx) ? ' class="streak"' : ""}><td class="cnum">${num}</td><td class="cn${hot ? " hot" : ""}"><span class="sx sx-${sx}" title="${sexLabel(sx)}">${sx === "U" ? "?" : sx}</span>${nm}${hot ? `<span class="tagi">sits ${A.sits[idx]}</span>` : ""}</td>${cells}</tr>`;
    }).join("");
    const table = g.order.length
      ? `<table class="cardgrid"><thead><tr><th scope="col">#</th><th scope="col" class="cn">Batter</th>${range(n).map(k => `<th scope="col"${cls(k)} data-act="inn" data-i="${k}">${k + 1}${flag(k)}</th>`).join("")}</tr></thead><tbody>${rows}</tbody></table>`
      : `<p class="pad sub">No players in this lineup yet.</p>`;
    // Problems in this inning, plus which later innings also need a look.
    const here = [], later = new Set();
    A.chips.forEach(c => c.items.forEach(x => { if (x.level !== "fail") return; if (x.inn === i || x.inn == null) here.push(x.text); else if (x.inn > i) later.add(x.inn + 1); }));
    const issues = here.length || later.size
      ? `<div class="sh-issues" role="status"><b>${here.length ? "Check:" : "Later:"}</b> ${esc(Array.from(new Set(here)).slice(0, 3).join(" · "))}${later.size ? `${here.length ? " · " : ""}inning ${Array.from(later).sort((a, b) => a - b).join(", ")} ${later.size > 1 ? "have" : "has"} problems` : ""}</div>` : "";
    const benchHtml = `<div class="sitting${w ? " dropzone" : ""}" data-bench="1"><b>Bench:</b> ${benchE.length ? benchE.map(e => `<span class="bchip${sel && sel.pid === e.p ? " sel" : ""}" data-bpid="${esc(e.p)}">${nmHtml(e.p, names.get(e.p))}</span>`).join("") : "nobody"}</div>`;
    // Open spots (a no-show, someone left): offer to fill them from the bench, or a full re-plan. Nothing happens until tapped.
    const gaps = w ? gapPlan(g, i).length : 0;
    const tools = w ? `<div class="sh-tools"><span class="sub">${sel ? `<b>${esc(names.get(sel.pid) || sel.pos)}</b> picked: tap a spot or a bench name` : `Drag a player to move them in inning ${i + 1} only (or tap two). Tap a name if someone didn't show.`}</span>` +
      (gaps ? `<span class="btnrow"><button type="button" class="btn small go" id="sh-fill" data-act="fill-gaps">Fill ${gaps} open ${plural(gaps, "spot", "spots")} from the bench</button><button type="button" class="btn small" id="sh-replan" data-act="sh-replan">Re-plan from inning ${i + 1}</button></span>` : "") + `</div>` : "";
    const nsIds = (g.ns || []).filter(id => S.players.has(id));
    const nsHtml = nsIds.length ? `<div class="sh-ns"><b>No-show:</b> ${nsIds.map(id => `<span class="ns-chip"><s>${esc(fullName(S.players.get(id)))}</s>${w ? `<button type="button" class="btn small" data-act="ns-back" data-pid="${esc(id)}">Add back</button>` : ""}</span>`).join(" ")}</div>` : "";
    return `<section class="show" style="--rows:${Math.max(1, g.order.length)}" aria-label="Game-day board">` +
      `<header class="show-head"><span class="sh-team">${esc(teamName())}</span><span class="sh-game">${esc(showGameText(g, w))}</span>` +
      // Home or away is only settled at the field, so captains and coaches set it right here.
      (w ? homeSeg(g.home, "g-home") : "") +
      `<span class="sh-live">${esc(saveText())}</span>` + (w ? `<button type="button" class="btn small" id="sh-undo" data-act="undo"${canUndo(g) ? "" : " disabled"}>↶ Undo</button>` : "") + `<button type="button" class="btn small sh-exit" id="sh-exit" data-act="show-exit" data-gid="${esc(g.id)}">✕ Exit</button></header>` +
      `<div class="show-field">${lineScore(g, i, A)}${tools}${fieldSvg(g, i, names, { drag: w, sel: sel })}${issues}${benchHtml}${nsHtml}</div>` +
      `<div class="show-order">${table}</div></section>`;
  }
  // Line score: one column per inning (tap to switch innings), runs filling in as the game goes, R total; captains get -/+ per team for the inning on screen.
  function lineScore(g, i, A) {
    const n = g.innings; const w = S.canWrite;
    // Innings show a number (zeros too) up to the furthest inning reached: the one on screen or the last with a run.
    let reach = i; ["us", "them"].forEach(who => ((g.runs && g.runs[who]) || []).forEach((v, k) => { if (v && k > reach) reach = k; }));
    const row = (who, label) => {
      const a = (g.runs && g.runs[who]) || [];
      const cells = range(n).map(k => { const v = a[k] || 0; const shown = v || k < reach || (k === reach && (w || k < i)); return `<td${k === i ? ' class="cur"' : ""} data-act="inn" data-i="${k}">${shown ? v : ""}</td>`; }).join("");
      const ctl = w ? `<td class="ls-ctl"><button type="button" class="sc-b" id="run-${who}-less" data-act="run" data-who="${who}" data-d="-1" aria-label="Take a run off ${esc(label)}"${totalRuns(g, who) ? "" : " disabled"}>−</button><button type="button" class="sc-b plus" id="run-${who}-more" data-act="run" data-who="${who}" data-d="1" aria-label="One more run for ${esc(label)} in inning ${i + 1}">+</button></td>` : "";
      return `<tr><th scope="row" class="ls-name">${w && who === "them" ? `<input class="ls-opp" id="sh-opp" data-field="g-opp" value="${esc(g.opponent)}" placeholder="Them" maxlength="80" autocomplete="off" enterkeyhint="done" aria-label="Who you are playing">` : esc(label)}</th>${cells}<td class="ls-r">${totalRuns(g, who)}</td>${ctl}</tr>`;
    };
    const us = row("us", teamName()), them = row("them", g.opponent || "Them");
    return `<table class="lscore" aria-label="Score by inning"><thead><tr><th scope="col" class="ls-name"><span class="ls-inn">Inning ${i + 1}</span></th>${range(n).map(k => `<th scope="col"${k === i ? ' class="cur"' : ""}><button type="button" class="ls-k" id="sh-inn-${k}" data-act="inn" data-i="${k}" aria-pressed="${k === i}" aria-label="Show inning ${k + 1}">${k + 1}${A.innFlag[k] ? `<span class="flag${A.innFlag[k] === "fail" ? " bad" : ""}"></span>` : ""}</button></th>`).join("")}<th scope="col" class="ls-r">R</th>${w ? '<th scope="col" class="ls-ctl"></th>' : ""}</tr></thead>` +
      `<tbody>${g.home === "home" ? them + us : us + them}</tbody></table>`;
  }
  // Bench players into open field spots, innings from..end, without moving anyone already on the field.
  // Best fit first (usual spot, then backup, then anywhere), women first while the field is short of the minimum,
  // never a Do Not Play spot, never past the men limit, and limited/bat-only injuries respected.
  function gapPlan(g, from) {
    const minW = S.settings.minWomenOnField, menMax = Math.max(0, 10 - minW); const moves = [];
    const fielded = g.order.map(e => e.pos.filter(isField).length);
    const sits = g.order.map(e => e.pos.filter(p => p === "EH").length); const maxS = S.settings.maxSits;
    for (let k = Math.max(0, from); k < g.innings; k++) {
      const taken = new Set(); let women = 0, men = 0;
      g.order.forEach(e => { const p = e.pos[k]; if (isField(p)) { taken.add(p); if (sexKey(e.p) === "F") women++; else men++; } });
      const open = FIELD.filter(p => !taken.has(p));
      const bench = g.order.map((e, idx) => ({ e: e, idx: idx, pl: S.players.get(e.p) }))
        .filter(x => x.e.pos[k] === "EH" && (!x.pl || (x.pl.injury !== "batonly" && (x.pl.injury !== "limited" || fielded[x.idx] < x.pl.maxInnings))));
      while (open.length && bench.length) {
        const shortW = women < minW; let best = null;
        bench.forEach((x, bi) => {
          const fem = sexKey(x.e.p) === "F"; if (!fem && men >= menMax) return;
          open.forEach((p, oi) => {
            const fit = fitOf(x.pl, p); if (fit === "dnp" || fit === "call") return;
            // Someone already sitting past the bench max goes in first, even at a backup spot.
            const c = (fit === "primary" ? 0 : fit === "alt" ? 1 : fit === "backup" ? 2 : 3) + 0.2 * fielded[x.idx] - 1.5 * Math.max(0, sits[x.idx] - maxS) - (shortW && fem ? 10 : 0);
            if (!best || c < best.c) best = { c: c, bi: bi, oi: oi };
          });
        });
        if (!best) break;
        const x = bench.splice(best.bi, 1)[0]; const p = open.splice(best.oi, 1)[0];
        moves.push({ k: k, idx: x.idx, p: p }); fielded[x.idx]++; sits[x.idx]--;
        if (sexKey(x.e.p) === "F") women++; else men++;
      }
    }
    return moves;
  }
  // Board: tap a batter's name. A no-show leaves the game; someone who leaves mid-game is out from the inning on screen.
  // Nothing else moves: their spots just turn into open spots.
  function boardPlayerDlg() {
    const d = S.ui.bp; const g = S.games.get(d.gid);
    const idx = g && route().id === d.gid ? g.order.findIndex(e => e.p === d.pid) : -1;
    if (idx < 0) { S.ui.bp = null; return ""; }
    const names = nameMap(g); const nm = esc(names.get(d.pid)); const e = g.order[idx];
    const i = Math.max(0, Math.min(S.ui.inn, g.innings - 1));
    const plays = e.pos.map((p, k) => `${k + 1} ${p === "EH" ? "Bench" : p === "OUT" ? "Out" : p || "–"}`).join(" · ");
    const gone = e.pos.indexOf("OUT"); const n = g.innings;
    // "Left after inning k" = out from inning k+1. The inning on screen is marked as the likely one.
    const chips = range(n - 1).map(k => k + 1).map(k => `<button type="button" class="inn-chip${k === i ? " sug" : ""}${gone === k ? " on" : ""}" id="bp-after-${k}" data-act="bp-out" data-from="${k}" aria-label="Left after inning ${k}: out from inning ${k + 1} on"${gone === k ? ' aria-pressed="true"' : ""}>${k}</button>`).join("");
    return `<div class="scrim" data-act="bp-close"></div><div class="sheet bp-sheet" role="dialog" aria-modal="true" aria-labelledby="bp-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="bp-title">${nmHtml(d.pid, names.get(d.pid))}</div><div class="pk-sub">Bats ${ordinal(idx + 1)} · ${esc(plays)}</div></div><button class="xbtn" data-act="bp-close" aria-label="Close">×</button></div>` +
      (gone >= 0 ? `<div class="bp-sec bp-back"><div><b>${nm} left after inning ${gone}</b><small>Came back or tapped by mistake?</small></div><button type="button" class="btn" id="bp-back" data-act="bp-back">Put back in</button></div>` : "") +
      (n > 1 ? `<div class="bp-sec"><div class="bp-h"><b>Left early</b><small>After which inning? They're out from the next one on.</small></div><div class="inn-chips" role="group" aria-label="Left after inning">${chips}</div></div>` : "") +
      `<div class="bp-sec bp-ns"><div class="bp-h"><b>Didn't show up</b><small>Take them out of this game. They won't bat.</small></div><button type="button" class="btn danger" id="bp-noshow" data-act="bp-out" data-from="0">No-show</button></div>` +
      `<p class="desc">Nothing else moves. Their spots turn into open spots: drag someone in, or tap "Fill open spots" for the app to use the bench. Undo brings them back.</p>` +
      `<div class="sheet-foot"><button class="btn" id="bp-cancel" data-act="bp-close">Cancel</button></div></div>`;
  }
  // Board header text. Captains see Home/Away as a switch instead, so it is left out of their text.
  function showGameText(g, w) { return (g.opponent ? "vs " + g.opponent + " · " : "") + fmtLong(g.date) + (!w && g.home ? " · " + (g.home === "home" ? "Home" : "Away") : ""); }
  function showBtn(id, primary) { return `<button type="button" class="btn${primary ? " primary" : ""}" data-act="show-open" data-gid="${esc(id)}">Full screen</button>`; }
  // While the board is up, keep the tablet screen on; when it closes, leave browser full screen too.
  let wakeLock = null;
  function stage(on) {
    if (on) {
      if (wakeLock || !navigator.wakeLock || document.visibilityState !== "visible") return;
      wakeLock = "pending";
      try {
        navigator.wakeLock.request("screen").then(l => {
          wakeLock = l; l.addEventListener("release", () => { if (wakeLock === l) wakeLock = null; });
          if (route().v !== "show") stage(false);
        }).catch(() => { wakeLock = null; });
      } catch (e) { wakeLock = null; }
      return;
    }
    if (wakeLock && wakeLock !== "pending") { const l = wakeLock; wakeLock = null; l.release().catch(() => {}); }
    if (document.fullscreenElement && document.exitFullscreen) document.exitFullscreen().catch(() => {});
  }
  document.addEventListener("visibilitychange", () => { if (document.visibilityState === "visible" && route().v === "show") stage(true); });

  function fieldBlock(g, names, A) {
    A = A || analyze(g);
    const n = g.innings; const i = Math.max(0, Math.min(S.ui.inn, n - 1)); const x = A.innings[i];
    const tabs = range(n).map(k => `<button class="inntab" id="itab-${k}" data-act="inn" data-i="${k}" aria-pressed="${k === i}" aria-label="Inning ${k + 1}${A.innFlag[k] ? ", needs attention" : ""}">${k + 1}${A.innFlag[k] ? `<span class="flag${A.innFlag[k] === "fail" ? " bad" : ""}"></span>` : ""}</button>`).join("");
    const bench = g.order.filter(e => e.pos[i] === "EH").map(e => names.get(e.p));
    const unset = g.order.filter(e => !e.pos[i]).map(e => names.get(e.p));
    return `<div class="fv-head"><h3>Inning ${i + 1}</h3><span class="sub">${x.fielders}/10 on D · ${x.women} ${plural(x.women, "woman", "women")} · ${bench.length} sitting</span></div>` +
      `<div class="inntabs" role="group" aria-label="Pick an inning">${tabs}</div>${fieldSvg(g, i, names)}` +
      `<div class="sitting"><b>Bench:</b> ${bench.length ? bench.map(b => `<span class="bchip">${esc(b)}</span>`).join("") : "nobody"}</div>` +
      (unset.length ? `<p class="sitting unset"><b>No spot yet:</b> ${esc(unset.join(", "))}</p>` : "");
  }
  function fieldSvg(g, i, names, opt) {
    opt = opt || {}; const holders = {};
    g.order.forEach(e => { const p = e.pos[i]; if (isField(p)) (holders[p] = holders[p] || []).push(e.p); });
    // Each fielder is a chalk-white name pin with a gold position tab; the dot shows fit (primary, alt, unlisted, do not play).
    const labels = FIELD.map(p => {
      const xy = SPOT[p]; const h = holders[p];
      const txt = !h ? "Open" : h.map(pid => names.get(pid)).join(" / ");
      const fitc = h && h.length === 1 ? fitOf(S.players.get(h[0]), p) : "";
      const fem = !!h && h.length === 1 && sexKey(h[0]) === "F";
      const w = Math.max(48, Math.round(txt.length * 7.2 + (fitc ? 28 : 18) + (fem ? 20 : 0)));
      // Long names near the foul lines slide inward so they never get cut off; the position tab stays on its spot.
      const x0 = Math.max(2, Math.min(358 - w, xy[0] - w / 2)), y0 = xy[1], cx = x0 + w / 2;
      const bg = (!h ? " open" : h.length > 1 ? " dup" : fem ? " fem" : "") + (h && h.length === 1 && SUB_RE.test(h[0]) ? " sub" : "");
      const one = h && h.length === 1 ? h[0] : "";
      const dragA = opt.drag ? ` data-fpos="${p}"${one ? ` data-pid="${esc(one)}"` : ""}` : "";
      const pcls = (fitc === "dnp" ? " bad" : "") + (opt.sel && ((one && opt.sel.pid === one) || (!one && opt.sel.pos === p && !opt.sel.pid)) ? " sel" : "") + (opt.drag ? " movable" : "");
      return `<g class="pin${pcls}"${dragA}><title>${POSNAME[p]}: ${esc(txt)}${fitc ? ", " + FITNAME[fitc] : ""}</title>` +
        `<rect class="pin-bg${bg}" x="${x0}" y="${y0}" width="${w}" height="22" rx="11"/>` +
        (fitc ? `<circle class="pin-dot ${fitc}" cx="${x0 + 12}" cy="${y0 + 11}" r="4"/>` : "") +
        `<text class="pin-name${!h ? " open" : ""}" x="${cx + (fitc ? 5 : 0) - (fem ? 8 : 0)}" y="${y0 + 15}">${esc(txt)}</text>` +
        (fem ? `<circle class="pin-f" cx="${x0 + w - 12}" cy="${y0 + 11}" r="8.5"/><text class="pin-f-t" x="${x0 + w - 12}" y="${y0 + 15}">F</text>` : "") +
        `<rect class="pin-tab" x="${xy[0] - 13}" y="${y0 - 12}" width="26" height="13" rx="4"/><text class="pin-code" x="${xy[0]}" y="${y0 - 2}">${p}</text></g>`;
    }).join("");
    const mow = "mow-" + rid(5);
    return `<svg class="field" viewBox="0 0 360 316" role="img" aria-label="Defense in inning ${i + 1}">` +
      `<defs><pattern id="${mow}" width="26" height="26" patternUnits="userSpaceOnUse" patternTransform="rotate(32)"><rect width="13" height="26" fill="#ffffff" fill-opacity=".055"/></pattern></defs>` +
      `<path class="grass" d="M180 262 L16 98 A232 232 0 0 1 344 98 Z"/>` +
      `<path fill="url(#${mow})" d="M180 262 L16 98 A232 232 0 0 1 344 98 Z"/>` +
      `<path class="clay" d="M180 276 L278 180 Q180 82 82 180 Z"/>` +
      `<polygon class="grass2" points="180,248 230,198 180,148 130,198"/>` +
      `<path class="chalkline" d="M180 262 L16 98 M180 262 L344 98"/>` +
      `<circle class="clay" cx="180" cy="198" r="10"/>` +
      `<rect class="base" x="238" y="192" width="12" height="12" transform="rotate(45 244 198)"/>` +
      `<rect class="base" x="174" y="128" width="12" height="12" transform="rotate(45 180 134)"/>` +
      `<rect class="base" x="110" y="192" width="12" height="12" transform="rotate(45 116 198)"/>` +
      `<path class="base" d="M174 257 h12 v6 l-6 6 l-6 -6 z"/>${labels}</svg>`;
  }

  /* Editor */
  function viewEditor(id) {
    const g = S.games.get(id); if (!g) return missingGame();
    const A = analyze(g); const names = nameMap(g); const n = g.innings;
    if (S.ui.inn >= n) S.ui.inn = n - 1;
    const inSet = new Set(g.order.map(e => e.p));
    const out = Array.from(S.players.values()).filter(p => p.active && !inSet.has(p.id) && !SUB_RE.test(p.id)).length;
    const conf = S.ui.confirm; const qa = S.ui.qa;
    const whoOpen = !g.order.length || !!qa || S.ui.whoOpen === g.id;
    return `<div class="crumbs">${backLink()}<div class="btnrow">` +
      `<button class="btn" id="btn-undo" data-act="undo"${canUndo(g) ? "" : " disabled"}>↶ Undo</button>` +
      `<button class="btn" data-act="dup-game">Duplicate game</button><button class="btn" data-act="copy-text" data-gid="${esc(id)}">Send in group chat</button><button class="btn" data-act="print" data-gid="${esc(id)}">Printable copy</button>` +
      `<button class="btn" data-act="copy-tsv" data-gid="${esc(id)}">Copy for Google Sheets</button>` + showBtn(id, false) +
      `<button class="btn go" id="btn-rebuild" data-act="rb-open">Auto-fill</button></div></div>` +
      outputs() +
      `<section class="panel"><div class="fields">` +
      `<label class="fld">Date<input type="date" id="g-date" data-field="g-date" value="${esc(g.date)}"></label>` +
      `<label class="fld">Opponent<input type="text" id="g-opp" data-field="g-opp" value="${esc(g.opponent)}" placeholder="Who are you playing?" maxlength="80" autocomplete="off"></label>` +
      `<div class="fld narrow wide2"><span>Home or away</span>${homeSeg(g.home, "g-home")}</div>` +
      `<label class="fld narrow">Innings<select id="g-inn" data-field="g-inn">${opts(3, 12, n)}</select></label></div></section>` +
      // Who's here was already picked when the lineup was made, so it stays folded to one line until someone arrives late or leaves.
      `<section class="panel"><div class="sec-head"><h2>Who's here?</h2><span class="sub">${g.order.length} in · ${A.womenAvail} ${plural(A.womenAvail, "woman", "women")} · ${out} out</span><span class="btnrow">` +
      (whoOpen ? `<button class="btn small" id="btn-sub-f" data-act="add-sub" data-sex="F">+ Sub (F)</button><button class="btn small" id="btn-sub-m" data-act="add-sub" data-sex="M">+ Sub (M)</button><button class="btn small" id="btn-qa" data-act="qa-open">+ Player</button>` + (g.order.length ? `<button class="btn small primary" id="btn-who" data-act="who-toggle" aria-expanded="true">Done</button>` : "")
        : `<button class="btn small" id="btn-who" data-act="who-toggle" aria-expanded="false">Change who's here</button>`) + `</span></div>` +
      (!whoOpen ? "" : (qa ? `<form class="addrow" id="qaform" novalidate style="margin-bottom:12px"><input class="inp" type="text" id="qa-name" data-field="qa-name" value="${esc(qa.name)}" placeholder="Last, First" aria-label="New player name, last name first" maxlength="80" autocomplete="off">` +
        `<div class="seg sex" role="group" aria-label="Batter sex"><button type="button" class="m" id="qa-m" data-act="qa-sex" data-sex="M" aria-pressed="${qa.sex === "M"}">M</button><button type="button" class="f" id="qa-f" data-act="qa-sex" data-sex="F" aria-pressed="${qa.sex === "F"}">F</button></div>` +
        `<select class="inp" id="qa-pos" data-field="qa-pos" aria-label="Primary position">${posOpts(qa.pos, "Pos")}</select><button type="submit" class="btn primary">Add to game</button><button type="button" class="btn ghost" data-act="qa-close">Cancel</button></form>` : "") +
      `<div class="chips">${chipsHtml(g)}</div><p class="hint">Tap a name to add or remove someone, then tap Auto-fill. Someone filling in? Tap + Sub (F) or + Sub (M). New teammate for good? Tap + Player.</p>${(() => { const others = sortedGames().filter(x => x.id !== g.id && x.order.length); return others.length ? `<div class="loader"><label class="fld">Update this lineup from a past game<select id="load-src" data-field="load-src">${gameOptions(g.id, others[0].id)}</select></label><button class="btn" id="btn-load" data-act="load-game">Use that lineup</button></div><p class="hint">Copies that game's players and positions into this one. Tap Undo if you change your mind.</p>` : ""; })()}`) + `</section>` +
      `<div class="editor"><section class="panel lineup"><div class="sec-head"><h2>Batting order and positions</h2>${fitLegendHtml()}</div>` +
      (conf === "clear" ? `<div class="confirm" role="alert"><span>Clear every position in this game? The batting order stays.</span><button class="btn small danger" data-act="clear-yes">Clear positions</button><button class="btn small ghost" data-act="cancel-confirm">Keep them</button></div>` : "") +
      (g.order.length ? lineupTable(g, A, names) : `<p class="sub">Nobody is in this lineup yet. Tap names above to add them.</p>`) +
      `<p class="hint">Tap any square to change where someone plays. Tap a name if they are hurt or have to leave early. Drag the number on the left to change the batting order.</p></section>` +
      `<aside class="side"><section class="panel">${checksHtml(g, A, names)}</section><section class="panel">${fieldBlock(g, names, A)}</section></aside></div>` +
      compareHtml(g) +
      `<section class="danger-zone">` +
      (conf === "delete"
        ? `<div class="confirm" role="alert"><span>Delete this game for everyone? This can't be undone.</span><button class="btn small danger" data-act="del-yes">Delete game</button><button class="btn small ghost" data-act="cancel-confirm">Keep it</button></div>`
        : `<div class="btnrow"><button class="btn small ghost" data-act="confirm" data-what="clear">Clear all positions</button>${canAdmin() ? '<button class="btn small ghost danger-text" data-act="confirm" data-what="delete">Delete this game</button>' : ""}</div>`) +
      `</section>`;
  }
  function statusBanner(g, A) {
    if (!g.order.length) return "";
    const CHECK = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M5 12.5l4.5 4.5L19 7.5"/></svg>';
    const BANG = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" aria-hidden="true"><path d="M12 6v7M12 17.5v.5"/></svg>';
    const list = lvl => { const out = []; A.chips.forEach(c => c.items.forEach(x => { if (x.level === lvl) out.push((x.inn != null ? "Inning " + (x.inn + 1) + ": " : "") + x.text); })); return out; };
    const fails = list("fail"), notes = list("note");
    const chipHtml = c => `<span class="rchip ${c.level}" title="${esc(c.items.map(x => (x.inn != null ? "Inning " + (x.inn + 1) + ": " : "") + x.text).join(". "))}"><i>${c.level === "ok" ? "✓" : c.level === "note" ? "!" : "✕"}</i>${esc(c.label)}</span>`;
    const chips = `<details class="more"><summary>See every rule</summary><div class="rules">${A.chips.map(chipHtml).join("")}</div></details>`;
    const li = arr => `<ul>${arr.slice(0, 5).map(t => `<li>${esc(t)}</li>`).join("")}${arr.length > 5 ? `<li>and ${arr.length - 5} more</li>` : ""}</ul>`;
    if (fails.length) return `<section class="status bad" role="status"><span class="ico">${BANG}</span><b>${fails.length} ${plural(fails.length, "thing needs", "things need")} fixing</b><p>Tap Auto-fill and the app will fix it, or change the squares yourself.</p>${li(fails)}<button class="btn go" data-act="rb-open">Auto-fill lineup</button>${chips}</section>`;
    if (notes.length) return `<section class="status warn" role="status"><span class="ico">${CHECK}</span><b>Ready to play</b><p>Everything works. Just so you know:</p>${li(notes)}${chips}</section>`;
    return `<section class="status ok" role="status"><span class="ico">${CHECK}</span><b>Ready to play</b><p>Every position is covered in every inning and all the league rules are met.</p>${chips}</section>`;
  }
  function chipsHtml(g) {
    const inSet = new Set(g.order.map(e => e.p));
    const ids = new Set(Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id)).map(p => p.id));
    inSet.forEach(id => ids.add(id));
    return Array.from(ids).map(id => ({ id: id, pl: S.players.get(id), sub: SUB_RE.test(id) }))
      .sort((a, b) => (Number(a.sub) - Number(b.sub)) || fullName(a.pl).localeCompare(fullName(b.pl), undefined, { numeric: true }))
      .map(x => {
        const on = inSet.has(x.id); const sx = x.pl ? x.pl.sex : "U";
        return `<button class="pchip" id="chip-${esc(x.id)}" data-act="avail" data-pid="${esc(x.id)}" aria-pressed="${on}"><span class="dot sx-${sx}" aria-hidden="true"></span>${esc(fullName(x.pl))}${on ? "" : '<span class="out">out</span>'}</button>`;
      }).join("");
  }
  function lineupTable(g, A, names) {
    const n = g.innings;
    const head = `<tr><th scope="col">#</th><th scope="col" class="c-name">Player</th>` +
      range(n).map(i => `<th scope="col" class="inn${i % 2 === 0 ? " band" : ""}"><button class="innbtn" id="ibtn-${i}" data-act="inn" data-i="${i}" aria-pressed="${S.ui.inn === i}" aria-label="Show inning ${i + 1} on the field">${i + 1}${A.innFlag[i] ? `<span class="flag${A.innFlag[i] === "fail" ? " bad" : ""}"></span>` : ""}</button></th>`).join("") +
      `<th scope="col" class="c-ds" title="Innings on defense / sitting">D/S</th></tr>`;
    const rows = g.order.map((e, idx) => {
      const pl = S.players.get(e.p); const sx = sexKey(e.p);
      const nm = pl ? splitName(pl.name) : { first: "Removed", last: "player" };
      const first = names.get(e.p) || nm.first;
      const pid = esc(e.p); const tag = injTag(pl);
      const gone = e.pos.indexOf("OUT") >= 0;
      const cells = range(n).map(i => {
        const p = e.pos[i] || ""; const f = fitOf(pl, p); const dup = A.innings[i].dupIdx.has(idx);
        const cur = S.ui.pick && S.ui.pick.pid === e.p && S.ui.pick.i === i;
        return `<td class="inn${i % 2 === 0 ? " band" : ""}"><button class="cell ${p ? "fit-" + f : "blank"}${dup ? " dup" : ""}${cur ? " cur" : ""}" id="c-${pid}-${i}" data-act="pick" data-pid="${pid}" data-i="${i}"${p && p !== "OUT" ? ` data-pos="${esc(p)}"` : ""} aria-label="${esc(first)}, inning ${i + 1}: ${p ? POSNAME[p] + (f === "dnp" ? ", do not play" : "") : "not set"}">${p === "OUT" ? "–" : p === "EH" ? "Bench" : p || "+"}</button></td>`;
      }).join("");
      const lastBit = nm.last && first === nm.first ? `<span class="ln"> ${esc(nm.last)}</span><span class="li"> ${esc(nm.last[0])}.</span>` : "";
      const sits = A.sits[idx], d = A.fielded[idx];
      return `<tr data-idx="${idx}" class="${A.streakIdx.has(idx) ? "streak" : ""}${gone ? " gone" : ""}"><td class="c-num"><button class="handle" id="drag-${pid}" data-drag="${idx}" aria-label="Batting ${idx + 1}, ${esc(first)}. Drag or use arrow keys to move.">${idx + 1}</button></td>` +
        `<td class="c-name"><button class="pbtn" id="pn-${pid}" data-act="pd-open" data-pid="${pid}" aria-label="${esc(first)}: injury and attendance"><span class="pname"><span class="sx sx-${sx}" title="${sexLabel(sx)}">${sx === "U" ? "?" : sx}</span><span class="nm"><span class="fn">${nmHtml(e.p, first)}</span>${lastBit}</span>${tag ? `<span class="tagi">${esc(tag)}</span>` : ""}${gone ? `<span class="tagi">Left</span>` : ""}</span>${miniPos(pl)}</button></td>${cells}` +
        `<td class="c-ds"><b>${d}</b>/<span class="${sits > S.settings.maxSits && (!pl || pl.injury === "healthy") ? "hot" : ""}">${sits}</span></td></tr>`;
    }).join("");
    const nsRows = (g.ns || []).filter(id => S.players.has(id)).map(id => { const pl = S.players.get(id), sx = sexKey(id);
      return `<tr class="ns"><td class="c-num">–</td><td class="c-name"><span class="pname"><span class="sx sx-${sx}" title="${sexLabel(sx)}">${sx === "U" ? "?" : sx}</span><span class="nm"><s>${esc(fullName(pl))}</s></span><span class="tagi">No-show</span></span></td><td colspan="${n}" class="ns-note"><button class="btn small" data-act="ns-back" data-pid="${esc(id)}">Add back</button></td><td class="c-ds"></td></tr>`; }).join("");
    return `<div class="tablewrap"><table class="grid"><thead>${head}</thead><tbody>${rows}${nsRows}</tbody></table></div>`;
  }
  function checksHtml(g, A, names) {
    const groups = [];
    A.chips.forEach(c => {
      const byText = new Map();
      c.items.forEach(x => { const k = x.level + "|" + x.text; if (!byText.has(k)) byText.set(k, { level: x.level, text: x.text, inns: [] }); if (x.inn != null) byText.get(k).inns.push(x.inn + 1); });
      byText.forEach(v => groups.push(v));
    });
    groups.sort((a, b) => (a.level === "fail" ? 0 : 1) - (b.level === "fail" ? 0 : 1));
    const innLabel = a => !a.length ? "Game" : a.length === 1 ? "Inning " + a[0] : "Inning " + (a.every((v, k) => k === 0 || v === a[k - 1] + 1) ? a[0] + "-" + a[a.length - 1] : a.join(", "));
    const items = groups.map(v => `<li><span class="tag${v.level === "note" ? " note" : ""}">${innLabel(v.inns)}</span><span>${esc(v.text)}</span></li>`);
    let fair = "";
    if (g.order.length) {
      const maxS = Math.max.apply(null, A.sits);
      const most = maxS >= 2 ? g.order.filter((e, k) => A.sits[k] === maxS).map(e => names.get(e.p)) : [];
      const never = g.order.filter((e, k) => A.sits[k] === 0 && A.fielded[k] > 0).map(e => names.get(e.p));
      const parts = [];
      if (most.length) parts.push(`<b>Sitting ${maxS} innings:</b> ${esc(most.join(", "))}`);
      if (never.length && never.length < g.order.length) parts.push(`<b>Never sits:</b> ${esc(never.join(", "))}`);
      if (parts.length) fair = `<p class="fair">${parts.join("<br>")}</p>`;
    }
    return `<div class="sec-head"><h2>What to check</h2>${statusPill(A)}</div>` + (items.length ? `<ul class="checks">${items.join("")}</ul>` : `<p class="allgood">✓ Every rule passes in all ${g.innings} innings.</p>`) + fair;
  }

  /* Dialogs: position picker, player, rebuild */
  function sheetHtml() {
    if (S.ui.signin) return signinDlg();
    if (S.ui.rb) return rebuildDlg();
    if (S.ui.bp) return boardPlayerDlg();
    if (S.ui.openPl && route().v === "roster") return playerSheet();
    if (S.ui.pd) return playerDlg();
    const pk = S.ui.pick; if (!pk) return "";
    const g = S.games.get(pk.gid); const idx = g ? g.order.findIndex(e => e.p === pk.pid) : -1;
    if (!g || idx < 0 || route().id !== pk.gid) { S.ui.pick = null; return ""; }
    if (pk.i >= g.innings) pk.i = g.innings - 1;
    const names = nameMap(g); const i = pk.i; const cur = g.order[idx].pos[i] || ""; const pl = S.players.get(pk.pid);
    const holder = {}; g.order.forEach((e, j) => { if (j !== idx && isField(e.pos[i])) holder[e.pos[i]] = names.get(e.p); });
    const btn = p => {
      const h = holder[p]; const isCur = cur === p; const f = fitOf(pl, p);
      return `<button class="pk fit-${f}${isCur ? " cur" : ""}${h ? " taken" : ""}" id="pk-${p}" data-act="set" data-pos="${p}" aria-pressed="${isCur}" aria-label="${POSNAME[p]}, ${FITNAME[f]}${isCur ? ", current" : h ? ", now " + esc(h) + ", swap" : ", open"}"><b>${p}</b><em>${f === "dnp" ? "✕ No" : FITNAME[f]}</em><small>${isCur ? "Current" : h ? "Swap " + esc(h) : "Open"}</small></button>`;
    };
    return `<div class="scrim" data-act="close-pick"></div><div class="sheet" role="dialog" aria-modal="true" aria-labelledby="pk-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="pk-title">${esc(names.get(pk.pid))}</div><div class="pk-sub">Batting ${idx + 1} · inning ${i + 1} of ${g.innings}</div></div>` +
      `<div class="pk-nav"><button id="pk-prev" data-act="pk-step" data-d="-1" aria-label="Previous inning"${i === 0 ? " disabled" : ""}>‹</button><span>Inn ${i + 1}</span><button id="pk-next" data-act="pk-step" data-d="1" aria-label="Next inning"${i >= g.innings - 1 ? " disabled" : ""}>›</button></div></div>` +
      whyHtml(whyLines(g, pk.pid, i)) +
      `<div class="pk-grid"><div class="pk-label">Outfield</div>${["LF", "LC", "RC", "RF"].map(btn).join("")}` +
      `<div class="pk-label">Infield</div>${["3B", "SS", "2B", "1B"].map(btn).join("")}` +
      `<div class="pk-label">Battery and bench</div>${["P", "C"].map(btn).join("")}` +
      `<button class="pk fit-bench${cur === "EH" ? " cur" : ""}" id="pk-EH" data-act="set" data-pos="EH" aria-pressed="${cur === "EH"}"><b>EH</b><small>Bench, still bats</small></button>` +
      `<button class="pk clear" id="pk-clear" data-act="set" data-pos=""><b>Clear</b><small>No spot</small></button></div>` +
      `<div class="sheet-foot"><label class="sw"><input type="checkbox" id="pk-auto" data-field="pk-auto"${prefs.auto ? " checked" : ""}> Jump to the next inning after each pick</label><button class="btn" id="pk-done" data-act="close-pick">Done</button></div></div>`;
  }
  function rebuildDlg() {
    const g = S.games.get(S.ui.rb.gid); if (!g) { S.ui.rb = null; return ""; }
    const f = S.ui.rb.from; const n = g.innings; const lvk = levelOf(S.ui.rb.level || g.level || S.settings.level).k;
    const optsHtml = `<button id="rb-whole" data-act="rb-from" data-f="-1" aria-pressed="${f < 0}">Whole game</button>` + range(n).map(i => `<button id="rb-${i}" data-act="rb-from" data-f="${i}" aria-pressed="${f === i}">From ${i + 1}</button>`).join("");
    const kept = f === 1 ? " and inning 1" : f > 1 ? ` and innings 1-${f}` : "";
    const desc = f < 0 ? `Rewrites the batting order (default order, spaced so no more than ${S.settings.maxMenInRow} men bat in a row) and all ${n} innings from the roster. Manual moves are replaced; Undo brings them back.`
      : `Keeps the batting order${kept}, then rebuilds innings ${f + 1}-${n} for whoever is still playing. Undo brings the current lineup back.`;
    const L = learnedBefore(g); const hw = S.settings.histWeight;
    const learnLine = !hw ? "Learning from past games is off (Roster, League rules)."
      : L.games ? `Learning from ${L.games} earlier ${plural(L.games, "game", "games")} (latest ${esc(fmtLong(L.last))}), newest counted most.`
      : "No earlier games to learn from yet, so it uses roster positions and experience.";
    return `<div class="scrim" data-act="rb-close"></div><div class="sheet" role="dialog" aria-modal="true" aria-labelledby="rb-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="rb-title">Auto-fill the lineup?</div><div class="pk-sub">Uses positions, Do Not Play spots, injuries and experience from the roster.</div></div><button class="xbtn" data-act="rb-close" aria-label="Close">×</button></div>` +
      `<div class="seg wide" role="group" aria-label="What to rebuild">${optsHtml}</div><p class="desc">${desc}</p>` +
      `<div class="pk-who" style="font-size:15px;margin-top:6px">How tough is this game?</div><div class="seg wide" role="group" aria-label="Game level">${LEVELS.map(l => `<button type="button" id="rb-lv-${l.k}" data-act="rb-level" data-v="${l.k}" aria-pressed="${lvk === l.k}">${l.label}</button>`).join("")}</div><p class="desc">${esc(levelOf(lvk).desc)}</p>` +
      (() => { const nw = lvk === "tough" ? [] : newPlayers(g); if (!nw.length) return ""; const on = S.ui.newer !== false;
        return `<div class="pk-who" style="font-size:15px;margin-top:6px">New players</div><button type="button" class="pchip" id="rb-new" data-act="rb-new" aria-pressed="${on}" style="margin-top:4px">Play new players more: ${on ? "On" : "Off"}</button><p class="desc">${esc(nw.map(x => nameMap(g).get(x.p) + (x.games ? " (" + x.games + " " + plural(x.games, "game", "games") + ")" : " (first game)")).join(", "))}. Players in their first ${NEW_GAMES + 1} games sit less, so they get more time in the field.</p>`; })() +
      `<div class="learnbox"><b>How it picks spots</b><ol><li>Position tags: ★ Primary first, then ✓ Regular, then △ Backup. Never ✕ Off, and never ⚑ Captain's call unless nobody else can fill the spot.</li><li>The <a href="#depth">depth chart</a> decides who gets a spot first: 1st, then 2nd, then 3rd.</li><li>${learnLine}</li><li>${levelOf(lvk).p.cap ? `Each player's sits are planned first: nobody sits more than ${levelOf(lvk).p.cap} innings${levelOf(lvk).p.ow ? ", and players who missed recent games or sat more this season play more" : ""}. ${levelOf(lvk).p.stw ? "Depth chart starters finish the game; everyone else takes the sits, spread out" : levelOf(lvk).p.late ? "Newer players play the early innings and the better players finish the game" : "Sits are spread out (sit one, play one) and the better players finish the game"}.` : `Sits are spread evenly${S.settings.sitStrategy === "experience" ? " but go to less experienced players first" : ", and players who sat more earlier sit a little less"}; nobody past the bench max.`}</li>${levelOf(lvk).p.wsh ? "<li>The women trade the spots they share (★ or ✓) between innings.</li>" : ""}</ol></div>` +
      `<div class="sheet-foot"><button class="btn" data-act="rb-close">Cancel</button><button class="btn go" id="rb-go" data-act="rb-go">${f < 0 ? "Auto-fill whole game" : "Auto-fill from inning " + (f + 1)}</button></div></div>`;
  }
  // Suggested tags for a player with none saved: the 1-5 ratings carry over (5 ★, 4 ✓, 3 △, 1-2 ⚑); otherwise the position list
  // and games already played decide (first spot or a quarter of real innings ★, second spot or a tenth ✓, the rest △).
  // Pitcher and catcher: only real ones. A backup there becomes ⚑, and so does a second choice they have hardly played.
  function autoTags(p) {
    const h = learnedAll().H[p.id]; const raw = h ? h.raw : {}; const tot = Object.keys(raw).reduce((a, k) => a + raw[k], 0);
    const t = {};
    FIELD.forEach(q => {
      if (p.dnp.indexOf(q) >= 0) return;
      const r = p.positions.indexOf(q), n = raw[q] || 0, sh = tot ? n / tot : 0, rt = p.posRating && p.posRating[q];
      let g = "";
      if (rt) g = rt >= 5 ? "S" : rt === 4 ? "R" : rt === 3 ? "B" : "M";
      else if (r >= 0) g = r === 0 || sh >= 0.25 ? "S" : r === 1 || sh >= 0.1 ? "R" : "B";
      // No spots listed used to mean "any spot": regular everywhere, but pitcher and catcher stay your call.
      else if (!p.positions.length) g = sh >= 0.25 ? "S" : NO_BACKUP.indexOf(q) >= 0 && sh < 0.1 ? "M" : "R";
      else if (sh >= 0.25 && n >= 3) g = "R";
      if (!g) return;
      if (NO_BACKUP.indexOf(q) >= 0) { if (g === "B") g = "M"; else if (g === "R" && !rt && sh < 0.1 && tot >= 12) g = "M"; }
      t[q] = g;
    });
    return t;
  }
  function tagsOf(p) { return p.tags || autoTags(p); }
  // One row per spot with the five tags to pick from, and how often they have really played it. Saves on every tap.
  function tagEditor(p) {
    const sid = esc(p.id); const t = tagsOf(p);
    const h = learnedAll().H[p.id]; const raw = h ? h.raw : {}; const tot = Object.keys(raw).reduce((a, k) => a + raw[k], 0);
    const rows = FIELD.map(q => {
      const cur = t[q] || "X"; const played = tot && raw[q] ? `${Math.round(100 * raw[q] / tot)}% of innings played` : POSNAME[q];
      const btns = TAG_INFO.map(i => { const off = i[0] === "B" && NO_BACKUP.indexOf(q) >= 0;
        return `<button type="button" class="tg-${i[0].toLowerCase()}" id="tg-${sid}-${q}-${i[0]}" data-act="pl-tag" data-id="${sid}" data-q="${q}" data-v="${i[0]}" aria-pressed="${cur === i[0]}" aria-label="${POSNAME[q]}: ${i[2]}"${off ? ` disabled title="Pitcher and catcher are never a backup"` : ` title="${i[2]}"`}>${i[1]}</button>`; }).join("");
      return `<div class="tgrow"><span class="tgq"><b>${q}</b><small>${esc(played)}</small></span><div class="tgseg" role="group" aria-label="${POSNAME[q]}">${btns}</div></div>`;
    }).join("");
    return `<div class="tags-ed"><div class="lbl">Position tags${p.tags ? "" : " · suggested from their list and games, not saved yet"}</div>${tagLegendHtml()}<div class="tgrows">${rows}</div>` +
      `<p class="desc" style="margin-top:8px">Change a tag any time; it saves as you tap. Re-plan a lineup afterwards to use it.</p></div>`;
  }
  // A tap on a tag saves the player's whole set, so suggested tags become saved ones.
  function setTag(p, q, v) {
    if (!isField(q) || (v !== "X" && TAG_KEYS.indexOf(v) < 0) || (v === "B" && NO_BACKUP.indexOf(q) >= 0)) return;
    p.tags = Object.assign({}, tagsOf(p));
    if (v === "X") delete p.tags[q]; else p.tags[q] = v;
    applyTags(p); save("players/" + p.id);
  }
  function untagged() { return Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id) && !p.tags); }
  // Every active player's tags on one page: tap a tag to step through ★ ✓ △ ⚑ ✕. Players never saved show suggestions (dashed).
  // Depth chart page: each spot's ★/✓ players in order. ▲▼ move a player; the order saves to team settings.
  // Core players: the captain's must-haves on defense. Auto-fill gives them fewer sits at every level (most on Tough).
  function coreHtml() {
    const ps = Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id)).sort((a, b) => fullName(a).localeCompare(fullName(b)));
    const n = ps.filter(p => p.core).length;
    return `<div class="corebox"><div class="sec-head"><h2>Core players</h2><span class="sub">${n} picked</span></div><p class="hint">Your must-haves on defense. Auto-fill sits each one once or twice, early and never in back-to-back innings. They play the last 2 innings at a ★ Primary spot. Tap a name to add or remove.</p>` +
      `<div class="chips">${ps.map(p => `<button type="button" class="pchip" id="core-${esc(p.id)}" data-act="core-tog" data-pid="${esc(p.id)}" aria-pressed="${!!p.core}"><span class="dot sx-${p.sex}" aria-hidden="true"></span>${esc(fullName(p))}${p.core ? '<span class="corestar" aria-hidden="true"> ◆</span>' : ""}</button>`).join("")}</div>` +
      (n ? `<h3 class="corehead">Can move off ★ late</h3><p class="hint">Core players who may play any spot in the last 2 innings to fill a gap.</p><div class="chips">${ps.filter(p => p.core).map(p => `<button type="button" class="pchip" id="cflex-${esc(p.id)}" data-act="cflex-tog" data-pid="${esc(p.id)}" aria-pressed="${!!p.cflex}"><span class="dot sx-${p.sex}" aria-hidden="true"></span>${esc(fullName(p))}${p.cflex ? '<span class="corestar" aria-hidden="true"> ⇄</span>' : ""}</button>`).join("")}</div>` : "") + `</div>`;
  }
  // Late-game players: better late than early. Auto-fill sits them in the early innings so they play the later ones.
  function lateHtml() {
    const ps = Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id)).sort((a, b) => fullName(a).localeCompare(fullName(b)));
    const n = ps.filter(p => p.lg).length;
    return `<div class="corebox"><div class="sec-head"><h2>Better late in the game</h2><span class="sub">${n} picked</span></div><p class="hint">Players who do better in the later innings. Auto-fill gives them their sits early (first half) and keeps them in for the last innings. Tap a name to add or remove.</p>` +
      `<div class="chips">${ps.map(p => `<button type="button" class="pchip" id="lg-${esc(p.id)}" data-act="lg-tog" data-pid="${esc(p.id)}" aria-pressed="${!!p.lg}"><span class="dot sx-${p.sex}" aria-hidden="true"></span>${esc(fullName(p))}${p.lg ? '<span class="corestar" aria-hidden="true"> ☾</span>' : ""}</button>`).join("")}</div></div>`;
  }
  function viewDepth() {
    if (!canAdmin()) return `<section class="panel"><h1>Depth chart</h1><p class="sub">Only an admin can change the depth chart.</p><a class="btn" href="#roster">Back to Players</a></section>`;
    const chart = depthNow(), L = learnedAll();
    const nm = id => { const p = S.players.get(id); return p ? fullName(p) : id; };
    const cards = FIELD.map(q => {
      const ids = chart[q], mine = ((S.settings.depth || {})[q] || []).length > 0;
      const fill = Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id) && p.tags && p.tags[q] === "B").sort(byFull).map(fullName);
      const li = ids.map((id, k) => { const p = S.players.get(id); const t = p.tags[q]; const inn = L.H[id] && L.H[id].raw[q] ? L.H[id].raw[q] : 0; const sid = esc(id);
        return `<li><span class="dcn">${k + 1}</span><span class="tgsym tg-${t.toLowerCase()}" aria-hidden="true">${t === "S" ? "★" : "✓"}</span><span class="dcnm">${esc(nm(id))}</span><span class="dcinn">${inn} inn</span>` +
          `<button type="button" class="dcmv" id="dc-${q}-${sid}-u" data-act="dc-mv" data-q="${q}" data-id="${sid}" data-d="-1"${k ? "" : " disabled"} aria-label="Move ${esc(nm(id))} up at ${POSNAME[q]}">▲</button>` +
          `<button type="button" class="dcmv" id="dc-${q}-${sid}-d" data-act="dc-mv" data-q="${q}" data-id="${sid}" data-d="1"${k < ids.length - 1 ? "" : " disabled"} aria-label="Move ${esc(nm(id))} down at ${POSNAME[q]}">▼</button></li>`; }).join("");
      return `<div class="dccard"><div class="dchead"><h2>${q} <small class="sub">${POSNAME[q]}</small></h2>${mine ? `<button type="button" class="btn small" id="dc-reset-${q}" data-act="dc-reset" data-q="${q}">Reset</button>` : ""}</div>` +
        (ids.length ? `<ol class="dclist">${li}</ol>` : `<p class="dcfill">Nobody is tagged ★ or ✓ here yet.</p>`) +
        (fill.length ? `<p class="dcfill">△ Fill-ins only: ${esc(fill.join(", "))}</p>` : "") + `</div>`;
    }).join("");
    return `<section class="panel"><a class="back" href="#roster">← Players</a><div class="sec-head"><h1>Depth chart</h1><span class="sub">Who Auto-fill puts first at each spot. 1st plays there when they're here, then 2nd, then 3rd. "inn" is innings really played there.</span></div>` +
      `<p class="hint">Starts in tag order (★ first), then by fielding rating, then by real innings. Move anyone with ▲▼; it saves as you go. Reset puts a spot back in that order. Change tags on the <a href="#tags">tags page</a>.</p>` +
      coreHtml() + lateHtml() + `<div class="dcgrid">${cards}</div></section>`;
  }
  function viewTags() {
    if (!canAdmin()) return `<section class="panel"><h1>Position tags</h1><p class="sub">Only an admin can change position tags.</p><a class="btn" href="#roster">Back to Players</a></section>`;
    const list = Array.from(S.players.values()).filter(p => p.active && !SUB_RE.test(p.id)).sort(byFull); const un = untagged();
    const rows = list.map(p => { const t = tagsOf(p); const sid = esc(p.id);
      return `<tr${p.tags ? "" : ' class="sugg"'}><th scope="row" class="tt-nm">${esc(fullName(p))}${p.tags ? "" : "<small>Suggested</small>"}</th>${FIELD.map(q => { const v = t[q] || "X"; const i = TAG_INFO.find(x => x[0] === v);
        return `<td><button type="button" class="tgsym tg-${v.toLowerCase()}" id="tc-${sid}-${q}" data-act="tag-cyc" data-id="${sid}" data-q="${q}" aria-label="${esc(fullName(p))}, ${POSNAME[q]}: ${i[2]}. Tap to change.">${i[1]}</button></td>`; }).join("")}</tr>`; }).join("");
    return `<section class="panel"><a class="back" href="#roster">← Players</a> · <a class="back" href="#depth">Depth chart →</a><div class="sec-head"><h1>Position tags</h1><span class="sub">Tap a tag to change it. Saves as you go, and you can change it any time.</span></div>` +
      tagLegendHtml() +
      (un.length ? `<div class="banner tagpanel" style="margin:6px 0 12px"><p>${un.length} ${plural(un.length, "player shows", "players show")} suggested tags (dashed). Check them, then save. Until then Auto-fill uses their old positions.</p><button type="button" class="btn primary" id="tags-saveall" data-act="tags-saveall">Save suggested tags</button></div>` : "") +
      `<div class="tablewrap"><table class="tagtab"><thead><tr><th scope="col" class="tt-nm">Player</th>${FIELD.map(q => `<th scope="col" title="${POSNAME[q]}">${q}</th>`).join("")}</tr></thead><tbody>${rows}</tbody></table></div>` +
      `<p class="hint">Pitcher and catcher skip △ Backup: only real pitchers and catchers play there, anyone else is your call.</p></section>`;
  }
  // Captains edit a player's positions and experience right from the game page; each tap saves to the roster.
  function pdEditHtml(p, g) {
    const sid = esc(p.id);
    return `<div class="pd-edit"><div class="fields"><label class="fld narrow">Fielding exp<select id="pl-fx-${sid}" data-field="pl-fx" data-id="${sid}">${opts(1, 5, p.fieldExp, "–")}</select></label>` +
      `<label class="fld narrow">Batting exp<select id="pl-bx-${sid}" data-field="pl-bx" data-id="${sid}">${opts(1, 5, p.batExp, "–")}</select></label></div>` +
      tagEditor(p) + `</div>`;
  }
  /* ---------- Explain views: the plain facts behind a spot or a sit ----------
     Built from the same inputs Auto-fill weighs: tags, today's depth chart among players here, the level's sit cap,
     missed games and season sits (Normal and Easy only). Every string is plain text: escape it on output. */
  function lastGameOf(g) {
    const d = g.date || todayIso(); let best = null;
    liveGames().forEach(x => { if (x.id !== g.id && isDate(x.date) && x.date < d && x.order.length && (!best || x.date > best.date)) best = x; });
    return best;
  }
  // Rank at each spot on today's depth chart, counting only players in this game: {q: {k, list}} (k -1 = not on it).
  function rankHere(g, pid) {
    const chart = depthNow(), here = new Set(g.order.map(e => e.p)), m = {};
    FIELD.forEach(q => { const list = chart[q].filter(x => here.has(x)); m[q] = { k: list.indexOf(pid), list: list }; });
    return m;
  }
  // "SS 4 · 3B 1 · sat 1" for one player's row of spots.
  function spotSummary(pos) {
    const c = {}; let sat = 0, out = 0;
    (pos || []).forEach(p => { if (isField(p)) c[p] = (c[p] || 0) + 1; else if (p === "EH") sat++; else if (p === "OUT") out++; });
    const parts = Object.keys(c).sort((a, b) => c[b] - c[a] || FIELD.indexOf(a) - FIELD.indexOf(b)).map(q => q + " " + c[q]);
    if (sat) parts.push("sat " + sat); if (out) parts.push("left early");
    return parts.join(" · ") || "no spots";
  }
  function seasonFacts(g, pid, lv) {
    const out = []; const L = learnedBefore(g); const h = L.H[pid];
    if (!lv.p.ow) { out.push(`${lv.label}: missed games and past sits don't count.`); return out; }
    const miss = (L.recent || []).map(s => !s.has(pid));
    // Owed time is a weight Auto-fill adds, not a promise, so the wording says what it counts toward.
    const k = miss.filter(Boolean).length;
    if (miss[0]) out.push(`Missed the last game${k > 1 ? ` (${k} of the last ${miss.length})` : ""}: counts toward more time.`);
    else if (k) out.push(`Missed ${k} of the last ${miss.length} games: counts toward a bit more time.`);
    if (h && h.conf >= 0.3) {
      const me = Math.round(h.sitPct * 100), team = Math.round(L.meanSit * 100), d = me - team;
      out.push(`Sat ${me}% of innings this season (team ${team}%)` + (d >= 5 ? ": counts toward more time." : d <= -5 ? ": counts toward a bit less time." : "."));
    }
    return out;
  }
  function whyLines(g, pid, i) {
    const e = g.order.find(x => x.p === pid); if (!e) return [];
    const pl = S.players.get(pid), names = nameMap(g), n = g.innings, p = e.pos[i] || "", lv = levelOf(g.level || S.settings.level), out = [];
    if (SUB_RE.test(pid)) out.push("Sub: fills a gap and sits before regulars.");
    if (newerOn(g.level) && isNewPlayer(learnedBefore(g), pid)) out.push("New player (in their first " + (NEW_GAMES + 1) + " games): Auto-fill gives them extra time in the field.");
    if (pl && pl.core) out.push(pl.cflex ? "Core player: sits once or twice, early, never back to back. Plays the last 2 innings, any spot." : "Core player: sits once or twice, early, never back to back. Plays the last 2 innings at a ★ spot.");
    if (pl && pl.lg) out.push("Better late in the game: sits early, plays the late innings.");
    const R = pl && pl.tags && !SUB_RE.test(pid) ? rankHere(g, pid) : null;
    const firsts = R ? FIELD.filter(q => R[q].k === 0) : [];
    const where = id => { const x = g.order.find(o => o.p === id); const w = x ? x.pos[i] : ""; return names.get(id) + (w === "EH" ? " (sitting)" : isField(w) ? " (" + w + ")" : ""); };
    if (isField(p)) {
      const f = fitOf(pl, p);
      out.push(`${FITNAME[f]} at ${p}.` + (f === "backup" ? " Backups only fill a gap." : f === "unlisted" ? " Not one of their usual spots." : f === "dnp" ? " Tagged off here: check this one." : ""));
      if (R && R[p].k === 0) out.push(`1st on the depth chart at ${p} among players here.`);
      else if (R && R[p].k > 0) out.push(`${ordinal(R[p].k + 1)} at ${p} here. Ahead: ${R[p].list.slice(0, R[p].k).map(where).join(", ")}.`);
      if (i === n - 1 && lv.p.fin && firsts.indexOf(p) >= 0) out.push(`Last inning: on ${lv.label} the 1st at each spot finishes the game.`);
    } else if (p === "EH") {
      const sits = e.pos.filter(x => x === "EH").length, k = e.pos.slice(0, i + 1).filter(x => x === "EH").length;
      out.push(`Sit ${k} of ${sits} this game.` + (lv.p.cap ? ` Most anyone sits on ${lv.label}: ${lv.p.cap}.` : ""));
      if (i > 0 && e.pos[i - 1] === "EH") out.push(`Also sat inning ${i}, so these sits are back-to-back.`);
      if (i === n - 1 && lv.p.fin && R && !firsts.length) out.push("Not 1st at any spot today, so not one of the finishers.");
    } else if (p === "OUT") out.push("Out of the game from here on.");
    else out.push("No spot set yet.");
    if (firsts.length && !(isField(p) && firsts.indexOf(p) >= 0)) out.push(`1st on today's depth chart at ${firsts.join(", ")}.`);
    if (!SUB_RE.test(pid)) seasonFacts(g, pid, lv).forEach(s => out.push(s));
    const lg = lastGameOf(g);
    if (lg && !SUB_RE.test(pid)) { const le = lg.order.find(x => x.p === pid); if (le) out.push(`Last game: ${spotSummary(le.pos)}.`); else if (!lv.p.ow) out.push("Not in the last game."); }
    return out;
  }
  function whyHtml(lines) { return lines.length ? `<div class="why"><div class="lbl">Why</div><ul>${lines.map(s => `<li>${esc(s)}</li>`).join("")}</ul></div>` : ""; }
  // Player card section: season numbers, today's depth chart ranks, last game.
  function seasonHtml(g, pid) {
    if (SUB_RE.test(pid)) return "";
    const L = learnedBefore(g), h = L.H[pid], pl = S.players.get(pid), lv = levelOf(g.level || S.settings.level), rows = [];
    if (pl && pl.core) rows.push(["Core", "yes: 1 to 2 early sits, plays the last 2" + (pl.cflex ? ", any spot" : " at ★")]);
    if (pl && pl.lg) rows.push(["Better late", "yes: sits early"]);
    rows.push(["Games", h ? `${h.games} of the last ${L.games}` : "none yet"]);
    if (h && (h.tot || h.sit)) rows.push(["Sat", `${Math.round(h.sitPct * 100)}% of innings (team ${Math.round(L.meanSit * 100)}%)`]);
    if (pl && pl.tags) { const R = rankHere(g, pid); const r = FIELD.filter(q => R[q].k >= 0).sort((a, b) => R[a].k - R[b].k).map(q => `${ordinal(R[q].k + 1)} ${q}`); rows.push(["Depth chart today", r.join(" · ") || "not on it"]); }
    const lg = lastGameOf(g); if (lg) { const le = lg.order.find(x => x.p === pid); rows.push(["Last game", le ? spotSummary(le.pos) : "not there"]); }
    const notes = seasonFacts(g, pid, lv).filter(s => !/^Sat /.test(s));
    return `<div><div class="lbl">Season</div><dl class="kv">${rows.map(r => `<dt>${esc(r[0])}</dt><dd>${esc(r[1])}</dd>`).join("")}</dl>${notes.length ? `<p class="desc">${esc(notes.join(" "))}</p>` : ""}</div>`;
  }
  // Lineup page: this game next to the last one, one row per player, changes marked.
  function compareHtml(g) {
    const lg = lastGameOf(g); if (!lg || !g.order.length) return "";
    const open = S.ui.cmpOpen === g.id, names = nameMap(g), lnames = nameMap(lg);
    const head = `<div class="sec-head"><h2>Compare with last game</h2><span class="sub">${esc(fmtLong(lg.date))}${lg.opponent ? " vs " + esc(lg.opponent) : ""}</span><button class="btn small" id="btn-cmp" data-act="cmp-toggle" aria-expanded="${open}">${open ? "Hide" : "Show"}</button></div>`;
    if (!open) return `<section class="panel cmp">${head}</section>`;
    const sits = pos => pos.filter(p => p === "EH").length;
    const rows = g.order.map(e => {
      const le = lg.order.find(x => x.p === e.p); const now = spotSummary(e.pos), then = le ? spotSummary(le.pos) : "not there";
      const d = le ? sits(e.pos) - sits(le.pos) : null;
      const tag = d == null ? "new" : d > 0 ? `+${d} sit${d > 1 ? "s" : ""}` : d < 0 ? `${d} sit${d < -1 ? "s" : ""}` : "";
      return `<tr${now !== then ? ' class="chg"' : ""}><th scope="row">${esc(names.get(e.p))}</th><td>${esc(then)}</td><td>${esc(now)}</td><td class="cmpd">${esc(tag)}</td></tr>`;
    }).join("");
    const gone = lg.order.filter(x => !SUB_RE.test(x.p) && !g.order.some(e => e.p === x.p)).map(x => lnames.get(x.p));
    return `<section class="panel cmp">${head}<div class="tablewrap"><table class="cmptbl"><thead><tr><th scope="col">Player</th><th scope="col">Last game</th><th scope="col">This game</th><th scope="col">Change</th></tr></thead><tbody>${rows}</tbody></table></div>` +
      (gone.length ? `<p class="hint">Not here today: ${esc(gone.join(", "))}.</p>` : "") + `<p class="hint">Tap any square in the lineup to see why that player is there.</p></section>`;
  }
  function playerDlg() {
    const d = S.ui.pd; const g = S.games.get(d.gid); const pl = S.players.get(d.pid);
    if (!g) { S.ui.pd = null; return ""; }
    const idx = g.order.findIndex(e => e.p === d.pid); if (idx < 0) { S.ui.pd = null; return ""; }
    const e = g.order[idx]; const n = g.innings;
    const sits = e.pos.filter(p => p === "EH").length, fld = e.pos.filter(isField).length;
    const injDesc = d.inj === "batonly" ? "Stays in the batting order and sits every inning on defense." : "Normal rotation.";
    return `<div class="scrim" data-act="pd-close"></div><div class="sheet" role="dialog" aria-modal="true" aria-labelledby="pd-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="pd-title">${esc(fullName(pl))}</div><div class="pk-sub">Batting ${idx + 1} · fields ${fld} · sits ${sits}</div></div><button class="xbtn" data-act="pd-close" aria-label="Close">×</button></div>` +
      seasonHtml(g, d.pid) +
      (pl && canAdmin() && !SUB_RE.test(pl.id) ? pdEditHtml(pl, g) : pl ? `<dl class="kv"><dt>Positions</dt><dd>${esc(pl.positions.join(", ") || "any")}</dd><dt>Do not play</dt><dd>${esc(pl.dnp.join(", ") || "none")}</dd><dt>Fielding exp</dt><dd>${pl.fieldExp || "not set"}</dd><dt>Batting exp</dt><dd>${pl.batExp || "not set"}</dd>` +
        `<dt>Usually plays</dt><dd>${esc(playedText(learnedBefore(g).H[d.pid]) || "no earlier games yet")}</dd></dl>` : "") +
      (pl ? `<div><div class="lbl">Injury</div><div class="seg wide" role="group" aria-label="Injury"><button id="pd-healthy" data-act="pd-inj" data-v="healthy" aria-pressed="${d.inj === "healthy"}">Healthy</button><button id="pd-limited" data-act="pd-inj" data-v="limited" aria-pressed="${d.inj === "limited"}">Limited</button><button id="pd-batonly" data-act="pd-inj" data-v="batonly" aria-pressed="${d.inj === "batonly"}">Bat only</button></div>` +
        (d.inj === "limited" ? `<div class="stepper"><button id="pd-minus" data-act="pd-max" data-d="-1" aria-label="Fewer innings">−</button><b>${d.max}</b><button id="pd-plus" data-act="pd-max" data-d="1" aria-label="More innings">+</button> max innings in the field</div>` : `<p class="desc">${injDesc}</p>`) + `</div>` : "") +
      `<div><div class="lbl">This game</div><div class="seg wide" role="group" aria-label="Attendance"><button id="pd-here" data-act="pd-att" data-v="here" aria-pressed="${d.att === "here"}">Playing</button><button id="pd-left" data-act="pd-att" data-v="left" aria-pressed="${d.att === "left"}">Left early</button><button id="pd-gone" data-act="pd-att" data-v="gone" aria-pressed="${d.att === "gone"}">Not here</button></div>` +
      (d.att === "left" ? `<label class="fld" style="margin-top:8px">Left after inning<select id="pd-after" data-field="pd-after">${opts(1, n - 1, d.after)}</select></label>` : "") +
      (d.att === "gone" ? `<p class="desc">Removes them from this game's lineup.</p>` : "") + `</div>` +
      `<div class="sheet-foot"><button class="btn" data-act="pd-close">Cancel</button><button class="btn go" id="pd-save" data-act="pd-save">Save</button></div>` +
      `<p class="desc">Injury saves to the roster and stays until you change it. Rebuild afterwards to rebalance, or move innings by hand.</p></div>`;
  }
  function pickFocusId(g, pid, i) { const e = g.order.find(x => x.p === pid); const p = e ? e.pos[i] : ""; return p && p !== "OUT" ? "pk-" + p : "pk-LF"; }
  function closePick() { const pk = S.ui.pick; S.ui.pick = null; if (pk) S.focusId = "c-" + pk.pid + "-" + pk.i; render(); }

  /* Season */
  function viewSeason() {
    const games = liveGames();
    const earliest = games.map(g => g.date).filter(Boolean).sort()[0] || "";
    const since = S.ui.since || S.settings.seasonStart || earliest;
    const counted = games.filter(g => !since || !g.date || g.date >= since);
    const blank = () => { const pos = {}; FIELD.forEach(p => { pos[p] = 0; }); return { g: 0, f: 0, sit: 0, pos: pos }; };
    const st = new Map();
    counted.forEach(g => g.order.forEach(e => {
      const s = st.get(e.p) || blank(); st.set(e.p, s); s.g++;
      e.pos.forEach(p => { if (isField(p)) { s.f++; s.pos[p]++; } else if (p === "EH") s.sit++; });
    }));
    const ids = new Set(Array.from(st.keys()).filter(id => !SUB_RE.test(id))); S.players.forEach(p => { if (p.active && !/^sub-/.test(p.id)) ids.add(p.id); });
    const rows = Array.from(ids).map(id => { const s = st.get(id) || blank(); return { id: id, pl: S.players.get(id), s: s, pct: s.f + s.sit ? s.sit / (s.f + s.sit) : 0 }; });
    const sorters = {
      name: (a, b) => byFull(a.pl, b.pl), sit: (a, b) => (b.pct - a.pct) || (b.s.sit - a.s.sit) || byFull(a.pl, b.pl),
      fewsit: (a, b) => (a.pct - b.pct) || (a.s.sit - b.s.sit) || byFull(a.pl, b.pl),
      games: (a, b) => (b.s.g - a.s.g) || byFull(a.pl, b.pl), field: (a, b) => (b.s.f - a.s.f) || byFull(a.pl, b.pl)
    };
    rows.sort(sorters[S.ui.sort] || sorters.name);
    const mxSit = Math.max(1, ...rows.map(r => r.s.sit)); const mxp = {}; FIELD.forEach(p => { mxp[p] = Math.max(1, ...rows.map(r => r.s.pos[p])); });
    const cell = (v, m, cls) => v ? `<td class="heat${cls ? " " + cls : ""}" style="--h:${(v / m).toFixed(2)}">${v}</td>` : `<td class="zero${cls === "grp" ? " grp" : ""}">·</td>`;
    const body = rows.map(r => {
      const sx = r.pl ? r.pl.sex : "U";
      return `<tr><td><span class="sx sx-${sx}" title="${sexLabel(sx)}">${sx === "U" ? "?" : sx}</span>${esc(fullName(r.pl))}</td><td>${r.s.g || '<span class="zero">·</span>'}</td><td>${r.s.f || '<span class="zero">·</span>'}</td>` +
        cell(r.s.sit, mxSit, "sitc") + `<td>${r.s.f + r.s.sit ? Math.round(r.pct * 100) + "%" : '<span class="zero">·</span>'}</td>` +
        FIELD.map((p, k) => cell(r.s.pos[p], mxp[p], k === 0 ? "grp" : "")).join("") + `</tr>`;
    }).join("");
    return `<section class="panel"><div class="sec-head"><h1>Season stats</h1><span class="sub">${counted.length} ${plural(counted.length, "game", "games")} counted</span></div>` +
      `<div class="fields"><label class="fld">Count games from<input type="date" id="ss-since" data-field="ss-since" value="${esc(since)}"></label>` +
      `<label class="fld">Sort by<select id="ss-sort" data-field="ss-sort"><option value="name"${S.ui.sort === "name" ? " selected" : ""}>Name</option><option value="sit"${S.ui.sort === "sit" ? " selected" : ""}>Most time sitting</option><option value="games"${S.ui.sort === "games" ? " selected" : ""}>Most games</option><option value="field"${S.ui.sort === "field" ? " selected" : ""}>Most innings in the field</option><option value="fewsit"${S.ui.sort === "fewsit" ? " selected" : ""}>Least time sitting</option></select></label></div>` +
      `<div class="tablewrap" style="margin-top:14px"><table class="stats"><thead><tr><th scope="col">Player</th><th scope="col" title="Games">G</th><th scope="col" title="Innings in the field">Field</th><th scope="col" title="Innings sitting">Sit</th><th scope="col" title="Share of innings sitting">Sit %</th>${FIELD.map((p, k) => `<th scope="col"${k === 0 ? ' class="grp"' : ""}>${p}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>` +
      `<p class="hint">Innings played at each spot across the counted games. Sit % compares players who missed different games fairly.</p></section>` + (S.canWrite ? leagueRulesPanel() : "");
  }

  // Season setup: set once for the year, then open the app and make lineups every week.
  function leagueRulesPanel() {
    const st = S.settings; const adm = canAdmin(); const ro = adm ? "" : " disabled";
    return `<section class="panel"><div class="sec-head"><h2>League rules</h2></div><div class="fields">` +
      `<label class="fld">Team name<input type="text" id="set-team" data-field="set-team" value="${esc(st.teamName)}" maxlength="60" autocomplete="off"${ro}></label>` +
      `<label class="fld narrow">Innings<select id="set-innings" data-field="set-innings"${ro}>${opts(3, 12, st.innings)}</select></label>` +
      `<label class="fld narrow">Max men in a row<select id="set-maxmen" data-field="set-maxmen"${ro}>${opts(1, 6, st.maxMenInRow)}</select></label>` +
      `<label class="fld narrow">Women on D<select id="set-minw" data-field="set-minw"${ro}>${opts(0, 6, st.minWomenOnField)}</select></label>` +
      `<label class="fld narrow">Bench max<select id="set-maxsits" data-field="set-maxsits"${ro}>${opts(0, 6, st.maxSits)}</select></label>` +
      `<label class="fld">Who sits first<select id="set-strategy" data-field="set-strategy"${ro}><option value="even"${st.sitStrategy === "even" ? " selected" : ""}>Spread sits evenly</option><option value="experience"${st.sitStrategy === "experience" ? " selected" : ""}>Less experienced players first</option></select></label>` +
      `<label class="fld">Learn from past games<select id="set-hist" data-field="set-hist"${ro}>${HIST_LABEL.map((l, k) => `<option value="${k}"${st.histWeight === k ? " selected" : ""}>${l}</option>`).join("")}</select></label>` +
      `<label class="fld">Usual game level<select id="set-level" data-field="set-level"${ro}>${LEVELS.map(l => `<option value="${l.k}"${st.level === l.k ? " selected" : ""}>${l.label}</option>`).join("")}</select></label></div>` +
      `<label class="sw" style="margin-top:12px"><input type="checkbox" id="set-wrap" data-field="set-wrap"${st.wrapOrder ? " checked" : ""}${ro}> Count the wrap from the bottom of the order to the top as "in a row"</label>` +
      `<p class="hint">${adm ? "" : "Only an admin can change these. "}Rebuild and the rule checks use these. Max ${Math.max(0, 10 - st.minWomenOnField)} men on defense follows from the women minimum.</p></section>`;
  }

  /* Roster */
  function plViewPref() { try { return localStorage.getItem("acc-lineups-plview") === "cards" ? "cards" : "list"; } catch (e) { return "list"; } }
  // Players in the order the Players tab shows them (the pop-up's Next/Previous follow the same order).
  function rosterSorted() {
    const plSorts = {
      avail: (a, b) => (Number(b.active) - Number(a.active)) || (Number(b.available) - Number(a.available)) || byFull(a, b),
      name: (a, b) => (Number(b.active) - Number(a.active)) || byFull(a, b),
      bat: (a, b) => (Number(b.active) - Number(a.active)) || ((a.bat || 99) - (b.bat || 99)) || byFull(a, b),
      fx: (a, b) => (Number(b.active) - Number(a.active)) || (b.fieldExp - a.fieldExp) || byFull(a, b),
      bx: (a, b) => (Number(b.active) - Number(a.active)) || (b.batExp - a.batExp) || byFull(a, b),
      sex: (a, b) => (Number(b.active) - Number(a.active)) || String(a.sex).localeCompare(String(b.sex)) || byFull(a, b)
    };
    const plSort = plSorts[S.ui.plSort] ? S.ui.plSort : "avail";
    return { plSort: plSort, pl: Array.from(S.players.values()).filter(p => !SUB_RE.test(p.id)).sort(plSorts[plSort]) };
  }
  function viewRoster() {
    const R = rosterSorted(); const plSort = R.plSort, pl = R.pl; const plView = S.ui.plView || plViewPref();
    const act = pl.filter(p => p.active); const av = act.filter(p => p.available); const avw = av.filter(p => p.sex === "F").length;
    const np = S.ui.np; const st = S.settings; const adm = canAdmin(); const ro = adm ? "" : " disabled";
    const items = pl.map(p => {
      const sid = esc(p.id); const open = false; const tag = injTag(p);
      const meta = [p.bat ? "Bats #" + p.bat : "", p.fieldExp ? "Field " + p.fieldExp : "", p.batExp ? "Bat " + p.batExp : "", p.active ? "" : "Inactive"].filter(Boolean).join(" · ");
      return `<li class="prow${p.active ? "" : " inactive"}${open ? " open" : ""}"><div class="prow-main"><label class="avail" title="Available this week"><input type="checkbox" id="pl-av-${sid}" data-field="pl-avail" data-id="${sid}"${p.available ? " checked" : ""} aria-label="${esc(fullName(p))} available this week"></label>` +
        `<button class="pr-btn" id="pl-open-${sid}" data-act="pl-open" data-id="${sid}" aria-haspopup="dialog"><span class="pr-line"><span class="sx sx-${p.sex}">${p.sex === "U" ? "?" : p.sex}</span><span class="pr-name">${esc(fullName(p))}</span>${tag ? `<span class="tagi">${esc(tag)}</span>` : ""}</span>${miniPos(p)}${meta ? `<span class="pr-meta">${esc(meta)}</span>` : ""}</button>` +
        `<span class="pr-meta">Edit</span></div></li>`;
    }).join("");
    const un = adm ? untagged() : [];
    return (adm ? `<section class="panel tagpanel"><div><h2>Position tags</h2><p class="sub">${un.length ? `${un.length} ${plural(un.length, "player needs", "players need")} a quick review. Until then Auto-fill uses their old positions.` : "Every active player is tagged. Change a tag any time."}</p></div><span><a class="btn${un.length ? " primary" : ""}" href="#tags" id="tags-open">${un.length ? "Review tags" : "Edit tags"}</a> <a class="btn" href="#depth" id="depth-open">Depth chart</a></span></section>` : "") +
      `<section class="panel"><div class="sec-head"><h2>Players</h2><span class="sub">${act.length} active · ${av.length} available this week (${avw} ${plural(avw, "woman", "women")})</span></div>` +
      `<form class="addrow" id="addform" novalidate><input class="inp" type="text" id="np-name" data-field="np-name" value="${esc(np.name)}" placeholder="Last, First" aria-label="New player name, last name first" maxlength="80" autocomplete="off">` +
      `<div class="seg sex" role="group" aria-label="New player batter sex"><button type="button" class="m" id="np-m" data-act="np-sex" data-sex="M" aria-pressed="${np.sex === "M"}">M</button><button type="button" class="f" id="np-f" data-act="np-sex" data-sex="F" aria-pressed="${np.sex === "F"}">F</button></div>` +
      `<select class="inp" id="np-pos" data-field="np-pos" aria-label="Primary position">${posOpts(np.pos, "Pos")}</select><button type="submit" class="btn primary">Add player</button></form>` +
      (() => { const miss = pl.filter(p => p.active && (!p.batExp || !p.fieldExp)); return S.canWrite && miss.length ? `<p class="banner" style="margin-top:12px">Auto-fill uses experience ratings (1 to 5) for batting order and positions. Still missing for ${miss.length} ${plural(miss.length, "player", "players")}: ${esc(miss.map(p => fullName(p)).join(", "))}. Unrated players count as a 3.</p>` : ""; })() +
      `<div class="plbar"><label class="fld">Sort by<select id="pl-sort" data-field="pl-sort">${[["avail", "Available first"], ["name", "Name"], ["bat", "Batting order"], ["fx", "Fielding experience"], ["bx", "Batting experience"], ["sex", "Women first"]].map(o => `<option value="${o[0]}"${plSort === o[0] ? " selected" : ""}>${o[1]}</option>`).join("")}</select></label>` +
      `<div class="seg" role="group" aria-label="How to show players"><button type="button" id="pl-v-list" data-act="pl-view" data-v="list" aria-pressed="${plView !== "cards"}">List</button><button type="button" id="pl-v-cards" data-act="pl-view" data-v="cards" aria-pressed="${plView === "cards"}">Cards</button></div></div>` +
      `<ul class="plist${plView === "cards" ? " cards" : ""}">${items}</ul><p class="hint">The checkbox marks who's available this week; "Build from the roster" uses it. ${adm ? "Tap a player to set position tags, experience, default batting order and injury." : "Tap a player to mark an injury."}</p></section>` +
      `<section class="panel"><div class="sec-head"><h2>Share and sign in</h2></div>` +
      `<div class="linkrow"><div><b>Team link</b><span class="sub">Anyone can open it and see the live lineup. No login.</span></div><button class="btn" id="btn-copy-team" data-act="copy-team">Copy team link</button></div>` +
      `<div class="linkrow"><div><b>Signed in${S.who && S.who.name ? " as " + esc(S.who.name) : ""}</b><span class="sub">${S.who && S.who.role === "admin" ? "Admin: can change players, league rules and lineups." : "Coach: can change lineups and who is available."}</span></div><button class="btn ghost danger-text" data-act="lock">Sign out on this device</button></div></section>${edPanel()}${outputs()}`;
  }
  // Positions this player has actually played in saved games, with a one-tap way to add the unlisted ones.
  function learnedRow(p) {
    const h = learnedAll().H[p.id];
    if (!h || !h.tot) return `<div class="learned"><span class="lbl">Played in saved games</span><span class="sub">No games yet. Rebuild learns from every game you save.</span></div>`;
    const extra = Object.keys(h.raw).filter(q => h.raw[q] >= 2 && p.positions.indexOf(q) < 0 && p.dnp.indexOf(q) < 0).sort((a, b) => h.raw[b] - h.raw[a]);
    return `<div class="learned"><span class="lbl">Played in ${h.games} saved ${plural(h.games, "game", "games")}</span><span class="lplay">${esc(playedText(h, 6))}</span>` +
      (extra.length && !p.tags ? `<button class="btn small" id="pl-learn-${esc(p.id)}" data-act="pl-learn" data-id="${esc(p.id)}">Add ${esc(listText(extra))} to positions</button>` : "") + `</div>`;
  }
  // Players tab: edit one player in a pop-up instead of opening the row, so the list never jumps.
  // Every change saves as you make it; Next/Previous walk the list in its current order for quick rating sessions.
  function playerSheet() {
    const p = S.players.get(S.ui.openPl); if (!p) { S.ui.openPl = null; return ""; }
    const list = rosterSorted().pl; const at = list.findIndex(x => x.id === p.id);
    const prev = at > 0 ? list[at - 1] : null, next = at >= 0 && at < list.length - 1 ? list[at + 1] : null;
    const sub = [p.sex === "F" ? "Woman" : p.sex === "M" ? "Man" : "", p.active ? "" : "Inactive", at >= 0 ? `${at + 1} of ${list.length}` : ""].filter(Boolean).join(" · ");
    return `<div class="scrim" data-act="pl-close"></div><div class="sheet pl-sheet" role="dialog" aria-modal="true" aria-labelledby="pls-title">` +
      `<div class="sheet-head"><div><div class="pk-who" id="pls-title">${esc(fullName(p))}</div><div class="pk-sub">${esc(sub)} · changes save as you go</div></div><button class="xbtn" id="pl-x" data-act="pl-close" aria-label="Close">×</button></div>` +
      playerEditor(p) +
      `<div class="sheet-foot"><span class="btnrow"><button class="btn" id="pl-prev" data-act="pl-step" data-id="${prev ? esc(prev.id) : ""}"${prev ? "" : " disabled"} aria-label="Previous player${prev ? ": " + esc(fullName(prev)) : ""}">‹ Previous</button>` +
      `<button class="btn" id="pl-next" data-act="pl-step" data-id="${next ? esc(next.id) : ""}"${next ? "" : " disabled"} aria-label="Next player${next ? ": " + esc(fullName(next)) : ""}">Next ›</button></span>` +
      `<button class="btn primary" id="pl-done" data-act="pl-close">Done</button></div></div>`;
  }
  function playerEditor(p) {
    const sid = esc(p.id); const conf = S.ui.confirm === "pl:" + p.id;
    const inj = `<div><div class="lbl">Injury</div><div class="btnrow"><div class="seg" role="group" aria-label="Injury"><button id="pi-h-${sid}" data-act="pl-inj" data-id="${sid}" data-v="healthy" aria-pressed="${p.injury === "healthy"}">Healthy</button><button id="pi-l-${sid}" data-act="pl-inj" data-id="${sid}" data-v="limited" aria-pressed="${p.injury === "limited"}">Limited</button><button id="pi-b-${sid}" data-act="pl-inj" data-id="${sid}" data-v="batonly" aria-pressed="${p.injury === "batonly"}">Bat only</button></div>` +
      (p.injury === "limited" ? `<label class="fld narrow">Max innings<select id="pl-max-${sid}" data-field="pl-max" data-id="${sid}">${opts(1, 11, p.maxInnings)}</select></label>` : "") + `</div></div>`;
    if (!canAdmin()) return `<div class="ped">${inj}<p class="hint" style="margin:0">Only an admin can change a player's name, positions, experience or batting order.</p></div>`;
    const gamesFor = liveGames().filter(g => g.order.some(e => e.p === p.id)).length;
    return `<div class="ped"><div class="fields"><label class="fld">Name<input type="text" id="pl-name-${sid}" data-field="pl-name" data-id="${sid}" value="${esc(p.name)}" maxlength="80" autocomplete="off"></label>` +
      `<div class="fld narrow"><span>Sex</span><div class="seg sex" role="group" aria-label="Batter sex"><button class="m" id="sx-m-${sid}" data-act="pl-sex" data-id="${sid}" data-sex="M" aria-pressed="${p.sex === "M"}">M</button><button class="f" id="sx-f-${sid}" data-act="pl-sex" data-id="${sid}" data-sex="F" aria-pressed="${p.sex === "F"}">F</button></div></div>` +
      `<label class="fld narrow">Batting order<select id="pl-bat-${sid}" data-field="pl-bat" data-id="${sid}">${opts(1, 30, p.bat, "–")}</select></label>` +
      `<label class="fld narrow">Batting exp<select id="pl-bx-${sid}" data-field="pl-bx" data-id="${sid}">${opts(1, 5, p.batExp, "–")}</select></label>` +
      `<label class="fld narrow">Fielding exp<select id="pl-fx-${sid}" data-field="pl-fx" data-id="${sid}">${opts(1, 5, p.fieldExp, "–")}</select></label></div>` +
      tagEditor(p) + learnedRow(p) + inj +
      `<div class="btnrow"><label class="sw"><input type="checkbox" id="pl-act-${sid}" data-field="pl-active" data-id="${sid}"${p.active ? " checked" : ""}> On the team (active)</label>` +
      `<button class="btn small ghost danger-text" data-act="confirm" data-what="pl:${sid}">Delete player</button></div>` +
      (conf ? `<div class="confirm" role="alert"><span>Delete ${esc(fullName(p))}?${gamesFor ? ` They appear in ${gamesFor} saved ${plural(gamesFor, "game", "games")}; those rows will show as Removed player. Unchecking active hides them instead.` : ""}</span><button class="btn small danger" data-act="pl-del-yes" data-id="${sid}">Delete</button><button class="btn small ghost" data-act="cancel-confirm">Keep</button></div>` : "") +
      `</div>`;
  }

  /* ---------- Actions ---------- */
  function guard() { if (!S.canWrite) { toast("This view is read-only."); return false; } return true; }
  function adminGuard() { if (!guard()) return false; if (!canAdmin()) { toast("Only an admin can change that."); return false; } return true; }
  function moveRow(g, from, to) { snap(g); const e = g.order.splice(from, 1)[0]; g.order.splice(to, 0, e); touch(g); S.focusId = "drag-" + e.p; render(); }
  function newPlayerId(name) { const base = slug(name) || "player"; let id = base; while (S.players.has(id) || S.deleted.has("players/" + id)) id = base + "-" + rid(3); return id; }
  // mode: "fill" (Auto-fill everything), "copy" (a past game exactly) or "empty" (players only).
  function createGame(mode) {
    if (!guard()) return;
    if (mode === "shot") { createFromShot(); return; }
    const ng = ngState(); const date = isDate(ng.date) ? ng.date : todayIso(); const n = S.settings.innings;
    const pick = document.getElementById("ng-src"); if (pick) ng.src = pick.value;
    // Auto-fill saves the level showing in the preview strip, even if the swipe has not settled yet.
    const pv = mode === "fill" ? document.getElementById("ng-pv") : null;
    if (pv && pv.clientWidth) ng.level = LEVELS[Math.max(0, Math.min(LEVELS.length - 1, Math.round(pv.scrollLeft / pv.clientWidth)))].k;
    const src = mode === "copy" ? S.games.get(ng.src) : null;
    if (mode === "copy" && !src) { toast("Pick which past game to copy."); return; }
    const subs = src ? [] : subIds("F", ng.subF || 0).concat(subIds("M", ng.subM || 0)).map(id => S.players.get(id));
    const avail = Array.from(S.players.values()).filter(p => ng.sel.has(p.id) && !SUB_RE.test(p.id)).concat(subs);
    let order;
    if (src) order = copyOrder(src, n);
    else order = avail.map(p => ({ p: p.id, pos: fit([], n) }));
    if (!src && !order.length) { toast("Tap at least one player first."); return; }
    let id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
    while (S.games.has(id)) id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
    const g = { id: id, date: date, opponent: (ng.opp || "").trim().slice(0, 80), home: "", level: levelOf(ng.level || S.settings.level).k, runs: { us: [], them: [] }, innings: n, order: order, createdAt: new Date().toISOString() };
    if (mode === "fill") {
      // Save the previewed lineup for the level on screen, so nothing reshuffles between seeing it and saving it.
      const seen = ngPrev.plans && ngPrev.key === ngKey(ng, n, date) ? ngPrev.plans[g.level] : null;
      if (seen && seen.length === order.length) g.order = seen.map(r => ({ p: r.p, pos: r.pos.slice() }));
      else rebuild(g, -1);
    }
    else if (!src) g.order = battingOrder(g.order, learnedBefore(g), levelOf(g.level).p);
    S.games.set(id, g);
    save("games/" + id, 0);
    S.ui.newOpen = false; S.ui.ng = null; S.ui.inn = 0;
    location.hash = "game-" + id;
  }
  /* ---------- Import a game from the old Google Sheets lineup ---------- */
  // The old sheet kept one "Week ..." tab per game: a Name column, then one column per inning (1, 2, 3 ...), with EH-F / EH-M for the bench.
  // Copying cells in Sheets gives tab-separated text; a saved .csv pasted in works too.
  function impCells(text) {
    const s = String(text || "").replace(/\r\n?/g, "\n").slice(0, 200000); const d = s.indexOf("\t") >= 0 ? "\t" : ",";
    const rows = []; let row = [], cell = "", q = false;
    for (let i = 0; i < s.length && rows.length < 400; i++) {
      const c = s[i];
      if (q) { if (c === '"') { if (s[i + 1] === '"') { cell += '"'; i++; } else q = false; } else cell += c; continue; }
      if (c === '"' && cell === "") q = true;
      else if (c === d) { row.push(cell); cell = ""; }
      else if (c === "\n") { row.push(cell); rows.push(row); row = []; cell = ""; }
      else cell += c;
    }
    if (cell !== "" || row.length) { row.push(cell); rows.push(row); }
    return rows.map(r => r.slice(0, 60).map(x => x.trim().slice(0, 120)));
  }
  // A sheet cell as a spot: "" blank, "EH" bench, "OUT", a field spot, or null when it is not a spot at all.
  function impPos(v) {
    const u = String(v || "").toUpperCase().replace(/[\s.]/g, "");
    if (!u) return "";
    if (/^(EH|BENCH|SIT)/.test(u)) return "EH";
    if (u === "OUT" || u === "INJ" || u === "INJURED") return "OUT";
    const p = { "1ST": "1B", "2ND": "2B", "3RD": "3B", LCF: "LC", RCF: "RC" }[u] || u;
    return isField(p) ? p : null;
  }
  const impSex = v => { const u = String(v || "").trim().toUpperCase(); return u === "M" || u === "MALE" || u === "MAN" ? "M" : u === "F" || u === "FEMALE" || u === "WOMAN" ? "F" : ""; };
  const MONTHS = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"];
  function impDate(text) {
    const s = String(text || "").slice(0, 4000);
    const iso = s.match(/\b20\d{2}-\d{2}-\d{2}\b/); if (iso && parseD(iso[0])) return iso[0];
    const m = s.match(/\b(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+(\d{1,2}),?\s+(20\d{2})\b/i);
    if (m) { const d = m[3] + "-" + String(MONTHS.indexOf(m[1].toLowerCase()) + 1).padStart(2, "0") + "-" + m[2].padStart(2, "0"); if (parseD(d)) return d; }
    // 11/10/2026 (month first), how the old sheet printed its date
    const us = s.match(/\b(\d{1,2})\/(\d{1,2})\/(20\d{2})\b/);
    if (us && us[1] >= 1 && us[1] <= 12 && us[2] >= 1 && us[2] <= 31) { const d = us[3] + "-" + us[1].padStart(2, "0") + "-" + us[2].padStart(2, "0"); if (parseD(d)) return d; }
    return "";
  }
  // Header cells: Name (or Player, Batter), and inning numbers written 1, 2, 3 or Inn 1, Inn 2 ...
  const IMP_NAMEH = /^((player|batter)(\s*names?)?|names?)$/i;
  const impInn = x => String(x || "").replace(/^inn(ing)?\.?\s*/i, "").trim();
  // "Week 2026-11-03 Vs CKs" (the old tab name) gives the date and the opponent.
  function impTab(s) {
    const m = String(s || "").trim().match(/^(?:week\s+)?(20\d{2}-\d{2}-\d{2})\b\s*(.*)$/i);
    return m && parseD(m[1]) ? { date: m[1], opp: m[2].replace(/^(vs\.?|versus|v\.?)\s+/i, "").trim() } : null;
  }
  const nkey = s => String(s || "").toLowerCase().normalize("NFKD").replace(/\p{M}/gu, "").replace(/[^a-z0-9 ]+/g, " ").replace(/\s+/g, " ").trim();
  // Finds the roster player a sheet name means: full name, else same last name and first initial, else same first name and last initial.
  function impMatch(name, sex) {
    const n = nkey(name); if (!n) return "";
    if (/^sub\b|^sub[mf]$/.test(n)) { const sx = sex || (/f$/.test(n) ? "F" : /m$/.test(n) ? "M" : ""); return sx ? "sub:" + sx : ""; }
    const a = splitName(name), f = nkey(a.first).replace(/ /g, ""), l = nkey(a.last); // "P.J." and "PJ" are the same first name
    const all = Array.from(S.players.values()).filter(p => !SUB_RE.test(p.id)).map(p => { const b = splitName(p.name); return { id: p.id, f: nkey(b.first).replace(/ /g, ""), l: nkey(b.last), sex: p.sex }; });
    // The sheet's M/F column is sometimes wrong (a woman marked Male), so a full name that is unique on the roster matches whatever the sex says.
    const one = (test, anySex) => { const hit = all.filter(x => test(x) && (anySex || !sex || x.sex === sex)); return hit.length === 1 ? hit[0].id : ""; };
    return one(x => x.f === f && x.l === l) || one(x => x.f === l && x.l === f) || (f && l ? one(x => x.f === f && x.l === l, true) || one(x => x.f === l && x.l === f, true) : "")
      || (l && f ? one(x => x.l === l && x.f[0] === f[0]) || one(x => x.f === f && x.l[0] === l[0]) : "")
      || (!l && f ? one(x => x.f === f) : "");
  }
  function impRead(text) {
    const rows = impCells(text); const out = { rows: [], n: 0, bad: [] };
    // The header row: a "Name" cell, then inning numbers 1, 2, 3 ... somewhere to its right.
    let h = -1, nameC = -1, inn = [], sexC = -1, spotC = -1;
    for (let r = 0; r < rows.length && h < 0; r++) {
      const c = rows[r].findIndex(x => IMP_NAMEH.test(x)); if (c < 0) continue;
      const cols = []; for (let k = c + 1; k < rows[r].length && cols.length < 12; k++) { if (impInn(rows[r][k]) === String(cols.length + 1)) cols.push(k); else if (cols.length) break; }
      if (cols.length >= 3) { h = r; nameC = c; inn = cols; sexC = rows[r].findIndex(x => /sex|gender|^m\/f$/i.test(x)); spotC = rows[r].findIndex(x => /^(lineup spot|spot|bat(ting)? ?(order|#)?|#)$/i.test(x)); }
    }
    // A row is kept only when it has a name and at least one real spot; its unreadable cells are reported only then.
    const add = (name, sex, spot, cells) => {
      if (!name || IMP_NAMEH.test(name)) return false;
      const bad = [];
      const pos = cells.map((v, i) => { const p = impPos(v); if (p === null) { bad.push({ name: name, i: i, v: v }); return ""; } return p; });
      if (!pos.some(Boolean)) return false;
      out.rows.push({ name: name, sex: sex, spot: spot, pos: pos, pid: "" }); bad.forEach(b => out.bad.push(b)); return true;
    };
    if (h >= 0) {
      // Stop after a few non-player rows in a row (blank lines, score boxes, notes under the table).
      let gap = 0;
      for (let r = h + 1; r < rows.length; r++) {
        const row = rows[r], name = row[nameC] || "";
        const ok = name && add(name, impSex(sexC >= 0 ? row[sexC] : ""), spotC >= 0 ? parseInt(row[spotC], 10) : NaN, inn.map(k => row[k] || ""));
        if (ok) gap = 0; else if (out.rows.length && ++gap >= 4) break;
      }
      out.n = inn.length;
    } else {
      // No header: any row that is a name followed only by spots.
      rows.forEach(row => {
        const c = row.findIndex(x => x && impPos(x) === null && !/^\d+$/.test(x) && !impSex(x)); if (c < 0) return;
        const rest = row.slice(c + 1).filter(Boolean);
        if (rest.length >= 3 && rest.length <= 12 && rest.every(x => impPos(x) !== null)) add(row[c], impSex(row.find(x => impSex(x)) || ""), NaN, rest);
      });
      out.n = out.rows.reduce((m, x) => Math.max(m, x.pos.length), 0);
      out.rows.forEach(x => { x.pos = fit(x.pos, out.n); });
    }
    // Keep the sheet's batting order when it has one.
    if (out.rows.length && out.rows.every(x => Number.isFinite(x.spot))) out.rows.sort((a, b) => a.spot - b.spot);
    out.rows = out.rows.slice(0, 30);
    out.rows.forEach(x => { x.pid = impMatch(x.name, x.sex); });
    return out;
  }
  // A game already saved for the same date, against the same team or with mostly the same players.
  function impDupe(m) {
    const r = m.res; if (!r || !isDate(m.date)) return null;
    const ids = new Set(r.rows.map(x => x.pid).filter(p => p && S.players.has(p)));
    return Array.from(S.games.values()).find(g => g.date === m.date && ((m.opp && nkey(g.opponent) === nkey(m.opp)) || (ids.size && g.order.filter(e => ids.has(e.p)).length >= ids.size * 0.7))) || null;
  }
  function impChecks(m) {
    const r = m.res, out = [];
    const miss = r.rows.filter(x => !x.pid).length;
    if (miss) out.push(miss + " " + plural(miss, "name isn't", "names aren't") + " matched yet. Pick who " + plural(miss, "it is", "they are") + ", or leave " + plural(miss, "it", "them") + " out.");
    const seen = new Map(); r.rows.forEach(x => { if (x.pid && !/^(sub:|new$)/.test(x.pid)) seen.set(x.pid, (seen.get(x.pid) || 0) + 1); });
    seen.forEach((k, pid) => { if (k > 1) out.push(fullName(S.players.get(pid)) + " is picked for " + k + " rows. Only the first one is saved."); });
    r.bad.slice(0, 4).forEach(b => out.push(b.name + ", inning " + (b.i + 1) + ': "' + b.v + '" isn\'t a spot, so it stays blank.'));
    const on = r.rows.filter(x => x.pid);
    for (let i = 0; i < r.n; i++) {
      const f = on.map(x => x.pos[i]).filter(isField); const dup = f.filter((p, k) => f.indexOf(p) !== k);
      if (dup.length) out.push("Inning " + (i + 1) + ": two players at " + listText(Array.from(new Set(dup))) + ".");
      else if (f.length !== 10) out.push("Inning " + (i + 1) + ": " + f.length + " on the field.");
    }
    if (!isDate(m.date)) out.push("Pick the game date.");
    return out;
  }
  function impOpts(x) {
    const cur = x.pid; const o = (v, label) => `<option value="${esc(v)}"${v === cur ? " selected" : ""}>${esc(label)}</option>`;
    const roster = Array.from(S.players.values()).filter(p => !SUB_RE.test(p.id)).sort(byFull);
    let h = o("", "Leave out");
    if (x.sex) h += o("new", "Add as new player");
    h += o("sub:M", "Sub (man)") + o("sub:F", "Sub (woman)");
    h += `<optgroup label="Roster">` + roster.filter(p => p.active).map(p => o(p.id, fullName(p))).join("") + `</optgroup>`;
    const old = roster.filter(p => !p.active); if (old.length) h += `<optgroup label="Not on the roster now">` + old.map(p => o(p.id, fullName(p))).join("") + `</optgroup>`;
    return h;
  }
  const impNew = () => ({ text: "", opp: "", date: "", res: null, file: null, busy: "", err: "" });
  function impBulkHtml(f) {
    const open = f.games.filter(g => !g.saved), inc = open.filter(g => g.inc), n = inc.length;
    const dupe = open.filter(g => g.dupe).length, draft = open.filter(g => g.skip).length, look = open.filter(g => !g.dupe && !g.skip && g.issues.length).length;
    const parts = [dupe && dupe + " already in history", draft && draft + " extra " + plural(draft, "draft", "drafts") + " of a date", look && look + " " + plural(look, "needs", "need") + " a look"].filter(Boolean);
    const nn = new Map(); inc.forEach(g => g.res.rows.forEach(x => { if (x.pid === "new") nn.set(nkey(x.name), x.name); }));
    return `<div class="imp-bulk"><p class="imp-gl"><b>${n ? n + " " + plural(n, "game is", "games are") + " ready to import." : "Nothing is ready to import."}</b>${parts.length ? " Skipped: " + parts.join(", ") + "." : ""}</p>` +
      (nn.size ? `<p class="imp-gl">Adds ${nn.size} ${plural(nn.size, "player", "players")} not on the roster (inactive): ${esc(Array.from(nn.values()).slice(0, 12).join("; "))}${nn.size > 12 ? " and more" : ""}.</p>` : "") +
      `<div class="imp-acts"><button type="button" class="btn primary" id="imp-all" data-act="imp-all"${n ? "" : " disabled"}>${n ? "Import " + n + " " + plural(n, "game", "games") : "Import all"}</button><span class="sub">Untick any you don't want. Tap a game to review it first.</span></div></div>`;
  }
  function impGamesHtml(f) {
    const n = f.games.length, done = f.games.filter(g => g.saved).length;
    return `<div class="imp-games" id="imp-games" role="group" aria-labelledby="imp-gl" tabindex="-1"><p class="imp-gl" id="imp-gl"><b>${n} ${plural(n, "game", "games")} found</b>${f.skipped ? " (" + f.skipped + " " + plural(f.skipped, "tab", "tabs") + " skipped, no lineup)" : ""}${done ? ", " + done + " saved" : ""}.</p>` + impBulkHtml(f) + `<ul class="imp-gl-list">` +
      f.games.map((g, k) => {
        const opp = g.opp && g.name.toLowerCase().indexOf(g.opp.toLowerCase()) < 0 ? "vs " + g.opp + " · " : "";
        const note = g.saved ? "" : g.dupe ? "" : g.skip ? " · fuller draft: " + g.skip : g.issues.length ? " · " + g.issues[0] : "";
        const chip = g.saved ? `<span class="ig-t ok">Saved</span>` : g.dupe ? `<span class="ig-t">Already in history</span>` : g.skip ? `<span class="ig-t">Draft</span>` : g.issues.length ? `<span class="ig-t">Needs a look</span>` : g.inc ? `<span class="ig-t ok">Ready</span>` : "";
        return `<li class="ig-row"><input type="checkbox" class="ig-ck" id="imp-inc-${k}" data-field="imp-inc" data-k="${k}"${g.inc || g.saved ? " checked" : ""}${g.saved ? " disabled" : ""} aria-label="Import ${esc(g.date ? fmtLong(g.date) : g.name)}, ${esc(g.name)}">` +
          `<button type="button" class="ig${f.sel === k ? " on" : ""}" data-act="imp-g" data-k="${k}" aria-pressed="${f.sel === k}"><span class="ig-d">${g.date ? esc(fmtLong(g.date)) : "No date found"}</span><span class="ig-m">${esc(opp + g.name + " · " + g.count + " players, " + g.n + " innings" + note)}</span>${chip}</button></li>`;
      }).join("") + `</ul></div>`;
  }
  function impHtml() {
    const m = S.ui.imp, f = m.file;
    let h = `<section class="panel impbox" id="imp" aria-labelledby="imp-h"><div class="sec-head"><h2 id="imp-h">Import old games</h2><button type="button" class="btn ghost small" id="imp-close" data-act="imp-close">Close</button></div>` +
      `<ol class="imp-steps"><li>In Google Sheets, open <b>File</b>, then <b>Download</b>, then <b>Microsoft Excel (.xlsx)</b> for every game tab, or <b>PDF</b>.</li><li>Choose the file below, or drop it on this box. To bring in one game only, take a <b>screenshot</b> of its lineup (you can paste it here), or copy its <b>Week</b> tab's cells and paste them instead.</li><li>Pick a game, check who is who, then save it.</li></ol>` +
      `<div class="imp-file"><button type="button" class="btn${f ? "" : " primary"}" id="imp-pick" data-act="imp-pick"${m.busy ? " disabled" : ""}>${f ? "Choose another file" : "Choose a file"}</button>` +
      `<input type="file" id="imp-file" data-field="imp-file" accept="image/*,.png,.jpg,.jpeg,.webp,.xlsx,.xlsm,.pdf,.csv,.tsv,.txt" hidden tabindex="-1" aria-hidden="true">` +
      (f ? `<button type="button" class="btn ghost small" id="imp-unfile" data-act="imp-unfile">Paste cells instead</button><span class="sub">${esc(f.name)}</span>` : `<span class="sub">A screenshot, Excel, PDF or CSV, up to 25 MB. You can also paste a screenshot (Ctrl+V). Read on this device.</span>`) + `</div>`;
    if (m.busy) h += `<p class="imp-sum" role="status">${esc(m.busy)}</p>`;
    if (m.err) h += `<p class="imp-bad" role="alert" id="imp-err" tabindex="-1">${esc(m.err)}</p>`;
    if (f && (f.games.length > 1 || f.games.some(g => g.saved))) h += impGamesHtml(f);
    const fields = `<div class="fields"><label class="fld">Tab name or opponent<input type="text" id="imp-opp" data-field="imp-opp" value="${esc(m.opp)}" placeholder="Week 2026-11-03 Vs CKs" maxlength="120" autocomplete="off"></label>` +
      `<label class="fld narrow">Game date<input type="date" id="imp-date" data-field="imp-date" value="${esc(m.date)}"></label></div>`;
    if (!f) h += fields + `<textarea class="copy-ta" id="imp-ta" data-field="imp-text" placeholder="Paste the copied cells here" spellcheck="false" autocomplete="off" aria-label="Copied cells from the sheet">${esc(m.text)}</textarea>` +
      `<div class="imp-acts"><button type="button" class="btn" id="imp-read" data-act="imp-read">Read it</button></div>`;
    else if (m.res) h += fields;
    if (m.res) h += impPreviewHtml(m);
    return h + `</section>`;
  }
  function impTable(r, field) {
    let h = `<div class="imp-wrap"><table class="imp-tab" style="--n:${r.n};--a:${Math.ceil(r.n / 2) + 1}"><thead><tr><th scope="col" class="nm-c">In the sheet</th><th scope="col">Player in the app</th>${range(r.n).map(i => `<th scope="col" class="ip">${i + 1}</th>`).join("")}</tr></thead><tbody>`;
    r.rows.forEach((x, k) => {
      h += `<tr class="${x.pid ? "" : "miss"}"><td class="nm nm-c">${esc(x.name)}</td><td class="sel-c"><select class="inp" id="imp-p-${k}" data-field="${field}" data-k="${k}" aria-label="Who is ${esc(x.name)} in the app?">${impOpts(x)}</select></td>` +
        x.pos.map((p, i) => `<td data-i="${i + 1}" class="ip${p === "EH" ? " eh" : ""}${r.bad.some(b => b.name === x.name && b.i === i) ? " bad" : ""}">${p ? esc(p) : "?"}</td>`).join("") + `</tr>`;
    });
    h += `</tbody></table></div>`;
    return h;
  }
  function impPreviewHtml(m) {
    const r = m.res;
    if (!r.rows.length) return `<p class="imp-bad" role="alert" id="imp-sum" tabindex="-1">No lineup found in that. Copy the whole Week tab, including the row with Name and the inning numbers 1, 2, 3.</p>`;
    const on = r.rows.filter(x => x.pid).length; const dupe = impDupe(m); const warn = impChecks(m);
    let h = `<p class="imp-sum" role="status" id="imp-sum" tabindex="-1">${r.rows.length} players, ${r.n} innings${isDate(m.date) ? ", " + esc(fmtLong(m.date)) : ""}${m.opp ? ", vs " + esc(m.opp) : ""}.</p>`;
    h += impTable(r, "imp-map");
    if (dupe) warn.unshift("You already have " + (dupe.opponent ? "vs " + dupe.opponent + " on " : "a game on ") + fmtLong(dupe.date) + (dupe.archived ? " (archived)" : "") + ". Saving makes a second copy.");
    if (warn.length) h += `<ul class="imp-warn">${warn.map(w => `<li>${esc(w)}</li>`).join("")}</ul>`;
    h += `<div class="imp-acts"><button type="button" class="btn primary" id="imp-save" data-act="imp-save"${on && isDate(m.date) ? "" : " disabled"}>${dupe ? "Save it anyway" : "Save this game"}</button>` +
      `<span class="sub">EH is the bench. Saved games count in history, stats and what Auto-fill learns.</span></div>`;
    return h;
  }
  function impReadNow() {
    const m = S.ui.imp; if (!m) return;
    const t = impTab(m.opp); if (t) { m.opp = t.opp; if (!isDate(m.date)) m.date = t.date; }
    if (!isDate(m.date)) m.date = impDate(m.text);
    m.res = impRead(m.text); m.resText = m.text;
    if (m.res.rows.length && !m.opp) { const t2 = impTab((m.text.match(/week\s+20\d{2}-\d{2}-\d{2}[^\t\n]*/i) || [""])[0]); if (t2) m.opp = t2.opp; }
    S.focusId = "imp-sum"; render();
  }
  function impNewPlayer(x) {
    const name = x.name.trim().replace(/\s+/g, " ").slice(0, 80);
    const ex = Array.from(S.players.values()).find(p => p.name.toLowerCase() === name.toLowerCase()); if (ex) return ex.id;
    if (x.sex !== "M" && x.sex !== "F") return "";
    const id = newPlayerId(name);
    S.players.set(id, normPlayer(id, { name: name, sex: x.sex, active: false, available: false, positions: [] }));
    save("players/" + id, 0); return id;
  }
  // Saves one read game: rows matched to players, "new" adds an inactive player, "sub:" uses a sub. Returns the new game id, or "" when no row matched.
  function impStore(r, date, opp) {
    const order = [], seen = new Set(), subK = { M: 0, F: 0 };
    r.rows.forEach(x => {
      let pid = x.pid; if (!pid) return;
      if (pid === "new") pid = impNewPlayer(x);
      else if (pid.indexOf("sub:") === 0) { const sx = pid === "sub:F" ? "F" : "M"; subK[sx]++; pid = subK[sx] <= MAX_SUBS ? ensureSub(sx, subK[sx]) : ""; }
      else if (!S.players.has(pid)) pid = "";
      if (!pid || seen.has(pid)) return; seen.add(pid);
      order.push({ p: pid, pos: fit(x.pos, r.n) });
    });
    if (!order.length) return "";
    let id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
    while (S.games.has(id)) id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
    S.games.set(id, normGame(id, { date: date, opponent: (opp || "").trim().slice(0, 80), innings: r.n, order: order, createdAt: new Date().toISOString() }));
    save("games/" + id, 0); learnCache.key = null;
    return id;
  }
  // Import everything that is ready in the file, in one go.
  function impAll() {
    const m = S.ui.imp, f = m && m.file; if (!f || !guard()) return;
    const todo = f.games.filter(g => g.inc && !g.saved && isDate(g.date)); if (!todo.length) return;
    const real = () => Array.from(S.players.keys()).filter(id => !SUB_RE.test(id)).length, before = real(); let n = 0;
    todo.forEach(g => { if (impStore(g.res, g.date, g.opp)) { g.saved = true; n++; } });
    const added = real() - before;
    f.sel = -1; S.ui.imp = Object.assign(impNew(), { file: f }); impPlan(f.games);
    toast("Imported " + n + " " + plural(n, "game", "games") + (added ? " and added " + added + " " + plural(added, "player", "players") + " (inactive)" : "") + ".");
    S.focusId = "imp-games"; render();
  }
  function impSave() {
    const m = S.ui.imp; if (!m || !m.res || !guard()) return;
    if (m.text !== m.resText) { toast("The pasted cells changed. Tap Read it again first."); return; }
    if (!isDate(m.date)) { toast("Pick the game date first."); S.focusId = "imp-date"; render(); return; }
    if (!impStore(m.res, m.date, m.opp)) { toast("Match at least one player first."); return; }
    const f = m.file, what = "Saved " + (m.opp ? "vs " + m.opp.trim() + ", " : "") + fmtLong(m.date) + ". ";
    if (f) {
      // Back to the list: this game is marked saved, and the others on the same date now show as already in history.
      const g = f.games[f.sel]; if (g) g.saved = true; f.sel = -1;
      S.ui.imp = Object.assign(impNew(), { file: f }); impPlan(f.games);
      toast(what + (f.games.some(x => !x.saved) ? "Pick the next game, or close." : "That was the last one."));
      S.focusId = f.games.length > 1 ? "imp-games" : "imp-pick";
    } else {
      toast(what + "Paste the next tab, or close.");
      S.ui.imp = impNew(); S.focusId = "imp-opp";
    }
    render();
  }

  /* ---------- Reading an Excel file, a PDF or a .csv for the importer ---------- */
  // Everything is read in the browser. Excel is a zip of XML files, opened with the browser's own inflate (no library).
  // A PDF is opened with PDF.js, loaded only when a PDF is chosen. Each tab or page becomes a grid of cells that impRead understands.
  const IMP_MAX = { xlsx: 15e6, pdf: 25e6, text: 2e6, image: 25e6 };
  const impErr = code => Object.assign(new Error(code), { imp: code });
  const impColN = ref => { let n = 0; String(ref).replace(/[^A-Za-z]/g, "").toUpperCase().split("").forEach(ch => { n = n * 26 + ch.charCodeAt(0) - 64; }); return n - 1; };
  const impGridText = rows => rows.map(r => { const a = r.slice(); while (a.length && !a[a.length - 1]) a.pop(); return a.map(c => (/[\t\r\n"]/.test(c) ? '"' + c.replace(/"/g, '""') + '"' : c)).join("\t"); }).join("\n");
  async function impInflate(raw, cap) {
    if (typeof DecompressionStream === "undefined") throw impErr("nostream");
    const rd = new Blob([raw]).stream().pipeThrough(new DecompressionStream("deflate-raw")).getReader();
    const parts = []; let n = 0;
    for (;;) { const x = await rd.read(); if (x.done) break; n += x.value.length; if (n > cap) { rd.cancel().catch(() => {}); throw impErr("big"); } parts.push(x.value); }
    const out = new Uint8Array(n); let o = 0; parts.forEach(p => { out.set(p, o); o += p.length; }); return out;
  }
  // Reads the named parts of a zip as text. The total unpacked size is capped, so a zip bomb stops early.
  async function impZip(buf, want, cap) {
    const u = new Uint8Array(buf), dv = new DataView(buf), dec = new TextDecoder(), out = Object.create(null); let used = 0, e = -1;
    for (let i = u.length - 22; i >= Math.max(0, u.length - 65557); i--) if (dv.getUint32(i, true) === 0x06054b50) { e = i; break; }
    if (e < 0) throw impErr("zip");
    const n = Math.min(dv.getUint16(e + 10, true), 3000); let p = dv.getUint32(e + 16, true);
    for (let k = 0; k < n; k++) {
      if (p + 46 > u.length || dv.getUint32(p, true) !== 0x02014b50) break;
      const meth = dv.getUint16(p + 10, true), csz = dv.getUint32(p + 20, true), nl = dv.getUint16(p + 28, true), ex = dv.getUint16(p + 30, true), cm = dv.getUint16(p + 32, true), lo = dv.getUint32(p + 42, true);
      const name = dec.decode(u.subarray(p + 46, p + 46 + nl)); p += 46 + nl + ex + cm;
      if (!want(name) || csz === 0xffffffff || lo + 30 > u.length || dv.getUint32(lo, true) !== 0x04034b50) continue;
      const ds = lo + 30 + dv.getUint16(lo + 26, true) + dv.getUint16(lo + 28, true);
      if (ds + csz > u.length) continue;
      const raw = u.subarray(ds, ds + csz), bytes = meth === 0 ? raw : meth === 8 ? await impInflate(raw, cap - used) : null;
      if (bytes) { used += bytes.length; if (used > cap) throw impErr("big"); out[name] = dec.decode(bytes); }
    }
    return out;
  }
  function impXml(text) {
    if (/<!DOCTYPE|<!ENTITY/i.test(text)) throw impErr("xml"); // real Excel files never carry a DTD
    const d = new DOMParser().parseFromString(text, "application/xml");
    if (d.getElementsByTagName("parsererror").length) throw impErr("xml");
    return d;
  }
  const impTags = (n, name) => Array.from(n.getElementsByTagNameNS("*", name));
  const IMP_XL_DATE = new Set([14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58]);
  function impSheetRows(doc, ss, dateXf) {
    const rows = [];
    impTags(doc, "row").forEach(row => {
      const ri = Number(row.getAttribute("r")) - 1; if (!(ri >= 0 && ri < 400)) return;
      const cells = rows[ri] || (rows[ri] = []);
      Array.from(row.children).forEach(c => {
        if (c.localName !== "c") return;
        const ref = c.getAttribute("r"), ci = ref ? impColN(ref) : cells.length; if (!(ci >= 0 && ci < 60)) return;
        const t = c.getAttribute("t"), ve = impTags(c, "v")[0]; let v = "";
        if (t === "s") v = ss[Number(ve && ve.textContent)] || "";
        else if (t === "inlineStr") v = impTags(c, "t").map(x => x.textContent).join("");
        else if (t === "str") v = ve ? ve.textContent : "";
        else if (t === "b") v = ve && ve.textContent === "1" ? "TRUE" : "FALSE";
        else if (t !== "e" && ve) {
          const x = Number(ve.textContent);
          v = !Number.isFinite(x) ? ve.textContent : dateXf.has(Number(c.getAttribute("s"))) && x >= 1 ? new Date(Date.UTC(1899, 11, 30) + Math.floor(x) * 864e5).toISOString().slice(0, 10) : String(x);
        }
        cells[ci] = String(v).trim().slice(0, 120);
      });
    });
    return Array.from(rows, r => Array.from(r || [], x => x || ""));
  }
  async function impXlsx(buf) {
    const f = await impZip(buf, n => /^xl\/(workbook\.xml|_rels\/workbook\.xml\.rels|sharedStrings\.xml|styles\.xml|worksheets\/[^\/]+\.xml)$/.test(n), 60e6);
    if (!f["xl/workbook.xml"]) throw impErr("xlsx");
    const ss = f["xl/sharedStrings.xml"] ? impTags(impXml(f["xl/sharedStrings.xml"]), "si").slice(0, 200000).map(si => impTags(si, "t").filter(t => t.parentNode.localName !== "rPh").map(t => t.textContent).join("")) : [];
    // A cell styled as a date holds a day number; it becomes 2026-11-10.
    const dateXf = new Set();
    if (f["xl/styles.xml"]) {
      const st = impXml(f["xl/styles.xml"]), codes = Object.create(null), cx = impTags(st, "cellXfs")[0];
      impTags(st, "numFmt").forEach(x => { codes[x.getAttribute("numFmtId")] = x.getAttribute("formatCode") || ""; });
      if (cx) Array.from(cx.children).forEach((x, i) => { const id = x.getAttribute("numFmtId"), code = codes[id]; if (code != null ? /[dy]/i.test(code.replace(/"[^"]*"|\[[^\]]*\]|\\./g, "")) : IMP_XL_DATE.has(Number(id))) dateXf.add(i); });
    }
    const rels = Object.create(null);
    if (f["xl/_rels/workbook.xml.rels"]) impTags(impXml(f["xl/_rels/workbook.xml.rels"]), "Relationship").forEach(r => { rels[r.getAttribute("Id")] = r.getAttribute("Target") || ""; });
    const out = [];
    impTags(impXml(f["xl/workbook.xml"]), "sheet").slice(0, 80).forEach(s => {
      const rid = s.getAttributeNS("http://schemas.openxmlformats.org/officeDocument/2006/relationships", "id") || s.getAttribute("r:id");
      let path = ""; try { path = new URL(rels[rid] || "", "http://x/xl/").pathname.slice(1); } catch (e) { return; }
      if (f[path]) out.push({ name: String(s.getAttribute("name") || "").slice(0, 120), rows: impSheetRows(impXml(f[path]), ss, dateXf) });
    });
    return out;
  }
  /* ---------- Volo scores from a screenshot or screen recording (read on this device, nothing is uploaded) ---------- */
  const VOL_MAX = 200 * 1024 * 1024;
  let volWorkerP = null;
  const volNew = () => ({ busy: false, msg: "", err: "", rows: [], raw: "", seq: 0, done: "" });
  function volScript(src) { return new Promise((res, rej) => { const s = document.createElement("script"); s.src = src; s.onload = res; s.onerror = () => rej(new Error("load")); document.head.appendChild(s); }); }
  function volWorker() {
    if (!volWorkerP) volWorkerP = (async () => {
      if (!window.Tesseract) await volScript("vendor/tesseract/tesseract.min.js");
      const base = new URL("vendor/tesseract/", document.baseURI).href;
      return window.Tesseract.createWorker("eng", 1, { workerPath: base + "worker.min.js", corePath: base, langPath: base, workerBlobURL: false, gzip: true });
    })().catch(e => { volWorkerP = null; throw e; });
    return volWorkerP;
  }
  // Grayscale, upscale small screens, flip dark-mode screens to dark-on-light: what the reader does best with.
  function volPrep(src, w, h) {
    const sc = Math.max(1, Math.min(2.5, 1800 / Math.max(1, w), Math.sqrt(12e6 / Math.max(1, w * h))));
    const c = document.createElement("canvas"); c.width = Math.round(w * sc); c.height = Math.round(h * sc);
    const x = c.getContext("2d", { willReadFrequently: true }); x.imageSmoothingQuality = "high"; x.drawImage(src, 0, 0, c.width, c.height);
    const im = x.getImageData(0, 0, c.width, c.height), d = im.data; let sum = 0;
    for (let i = 0; i < d.length; i += 4) { const g = d[i] * 0.299 + d[i + 1] * 0.587 + d[i + 2] * 0.114; d[i] = d[i + 1] = d[i + 2] = g; sum += g; }
    const inv = sum / (d.length / 4) < 120;
    for (let i = 0; i < d.length; i += 4) { let g = inv ? 255 - d[i] : d[i]; g = Math.max(0, Math.min(255, (g - 128) * 1.35 + 128)); d[i] = d[i + 1] = d[i + 2] = g; }
    x.putImageData(im, 0, 0); return c;
  }
  // Tall screenshots are read in overlapping bands so small text stays readable.
  async function volRead(canvas) {
    const wk = await volWorker(), band = 4200, over = 160; let text = "";
    for (let y = 0; y < canvas.height; y += band - over) {
      const hh = Math.min(band, canvas.height - y), part = document.createElement("canvas"); part.width = canvas.width; part.height = hh;
      part.getContext("2d").drawImage(canvas, 0, y, canvas.width, hh, 0, 0, canvas.width, hh);
      const r = await wk.recognize(part); text += "\n" + (r && r.data ? r.data.text : "");
      if (y + hh >= canvas.height) break;
    }
    return text;
  }
  function volKind(b) {
    const u = new Uint8Array(b);
    if (u[0] === 0x89 && u[1] === 0x50 && u[2] === 0x4e && u[3] === 0x47) return "image";
    if (u[0] === 0xff && u[1] === 0xd8 && u[2] === 0xff) return "image";
    if (u[0] === 0x52 && u[1] === 0x49 && u[2] === 0x46 && u[3] === 0x46 && u[8] === 0x57 && u[9] === 0x45) return "image";
    if (u[4] === 0x66 && u[5] === 0x74 && u[6] === 0x79 && u[7] === 0x70) return "video";
    if (u[0] === 0x1a && u[1] === 0x45 && u[2] === 0xdf && u[3] === 0xa3) return "video";
    return "";
  }
  // Same game seen in more than one frame or band: keep one. A score with no date folds into a dated one with the same numbers.
  function volMerge(rows) {
    const out = [], key = r => (r.date ? r.date.m + "/" + r.date.d : "?") + "|" + r.us + "|" + r.them;
    rows.forEach(r => { if (!out.some(o => key(o) === key(r))) out.push(r); });
    return out.filter(r => r.date || !out.some(o => o.date && o.us === r.us && o.them === r.them));
  }
  // The game on that date: the one closest to today when the year isn't printed.
  function volGame(d, used) {
    const today = Date.now(); let best = null, bd = Infinity;
    liveGames().forEach(g => {
      const x = parseD(g.date); if (!x || used.has(g.id) || x.getMonth() + 1 !== d.m || x.getDate() !== d.d || (d.y && x.getFullYear() !== d.y)) return;
      const k = Math.abs(x.getTime() - today); if (k < bd) { bd = k; best = g; }
    });
    return best;
  }
  function volRowsFor(found) {
    const used = new Set();
    return volMerge(found).map((r, k) => {
      const g = r.date ? volGame(r.date, used) : null; if (g) used.add(g.id);
      return { k: k, on: !!g, gid: g ? g.id : "", us: r.us, them: r.them, how: r.how, line: r.line, label: r.date ? MON3[r.date.m - 1] + " " + r.date.d : "no date" };
    });
  }
  const MON3 = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
  async function volFile(file) {
    const v = S.ui.vol; if (!v || v.busy) return;
    const stop = m => { v.busy = false; v.err = m; render(); };
    if (file.size > VOL_MAX) return stop("That file is over 200 MB. Trim the recording and try again.");
    let kind = ""; try { kind = volKind(await file.slice(0, 16).arrayBuffer()); } catch (e) { kind = ""; }
    if (!kind) return stop("Use a PNG or JPEG screenshot, or an MP4 / MOV screen recording.");
    v.busy = true; v.err = ""; v.done = ""; v.rows = []; v.raw = ""; v.msg = "Loading the reader (first time only)..."; render();
    const own = teamName(); const found = [], cards = []; let raw = "";
    try {
      await volWorker();
      if (kind === "image") {
        v.msg = "Reading the screenshot..."; render();
        const bmp = await createImageBitmap(file); const t = await volRead(volPrep(bmp, bmp.width, bmp.height)); bmp.close && bmp.close();
        raw = t; cards.push.apply(cards, ALG.volCards(t)); found.push.apply(found, ALG.volRows(t, own));
      } else {
        const url = URL.createObjectURL(file), vid = document.createElement("video");
        vid.muted = true; vid.playsInline = true; vid.preload = "auto"; vid.src = url;
        try {
          await new Promise((res, rej) => { vid.onloadeddata = res; vid.onerror = () => rej(new Error("video")); setTimeout(() => rej(new Error("video")), 20000); });
          const dur = vid.duration; if (!isFinite(dur) || dur <= 0) throw new Error("video");
          const step = Math.max(0.5, dur / 70); let prev = null, n = 0;
          for (let tm = 0.05; tm < dur; tm += step) {
            vid.currentTime = tm; await new Promise(res => { const to = setTimeout(res, 4000); vid.onseeked = () => { clearTimeout(to); res(); }; });
            // Skip frames that look like the last one read (a pause in the scroll).
            const sg = document.createElement("canvas"); sg.width = 24; sg.height = 40; const sx = sg.getContext("2d", { willReadFrequently: true });
            sx.drawImage(vid, 0, 0, 24, 40); const sd = sx.getImageData(0, 0, 24, 40).data; let diff = 0;
            if (prev) for (let i = 0; i < sd.length; i += 4) diff += Math.abs(sd[i] - prev[i]);
            if (prev && diff / (sd.length / 4) < 4) continue; prev = sd;
            n++; v.msg = "Reading the recording: frame " + n + " (" + Math.min(100, Math.round(tm / dur * 100)) + "%)..."; render();
            const t = await volRead(volPrep(vid, vid.videoWidth, vid.videoHeight)); raw += "\n" + t; cards.push.apply(cards, ALG.volCards(t)); found.push.apply(found, ALG.volRows(t, own));
          }
        } finally { URL.revokeObjectURL(url); vid.removeAttribute("src"); vid.load(); }
      }
    } catch (e) { return stop(e && e.message === "video" ? "That video wouldn't play here. Try a screenshot, or an MP4 recording." : "Couldn't read that file. Try a clearer screenshot, or type the scores in below."); }
    v.busy = false; v.raw = raw.replace(/\n{2,}/g, "\n").trim().slice(0, 6000); const voted = cards.length ? ALG.volVote(cards, own) : []; v.rows = volRowsFor(voted.length ? voted : found); v.seq = v.rows.length;
    v.msg = v.rows.length ? "" : "No scores found in that file. Check the picture shows dates and scores, or add them by hand below.";
    render();
  }
  function volSave() {
    const v = S.ui.vol; if (!v || !guard()) return;
    const todo = v.rows.filter(r => r.on && r.gid && S.games.get(r.gid) && Number.isInteger(r.us) && Number.isInteger(r.them) && r.us >= 0 && r.them >= 0 && r.us <= 99 && r.them <= 99);
    if (!todo.length) { toast("Pick a game and a score for at least one row."); return; }
    const before = todo.map(r => ({ id: r.gid, was: S.games.get(r.gid).final ? Object.assign({}, S.games.get(r.gid).final) : null }));
    todo.forEach(r => { const g = S.games.get(r.gid); g.final = { us: r.us, them: r.them }; touch(g); });
    S.ui.vol = null; S.focusId = "vol-open"; render();
    undoToast(todo.length + " " + plural(todo.length, "score", "scores") + " added from Volo.", () => { before.forEach(b => { const g = S.games.get(b.id); if (g) { if (b.was) g.final = b.was; else delete g.final; touch(g); } }); render(); toast("Scores removed."); }, 12000);
  }
  function volHtml() {
    const v = S.ui.vol;
    const games = liveGames().slice().sort((a, b) => (b.date || "").localeCompare(a.date || ""));
    const gopt = sel => `<option value="">Pick a game</option>` + games.map(g => `<option value="${esc(g.id)}"${g.id === sel ? " selected" : ""}>${esc(fmtLong(g.date))}${g.opponent ? " vs " + esc(g.opponent) : ""}${hasScore(g) ? " (has a score)" : ""}</option>`).join("");
    const rows = v.rows.map((r, k) => `<div class="vrow${r.on ? "" : " off"}"><label class="vchk"><input type="checkbox" id="vol-on-${k}" data-field="vol-on" data-k="${k}"${r.on ? " checked" : ""}><span>${esc(r.label)}</span></label>` +
      `<select id="vol-game-${k}" data-field="vol-game" data-k="${k}" aria-label="Game for ${esc(r.label)}">${gopt(r.gid)}</select>` +
      `<span class="vsc"><input type="number" inputmode="numeric" min="0" max="99" id="vol-us-${k}" data-field="vol-us" data-k="${k}" value="${Number.isInteger(r.us) ? r.us : ""}" aria-label="Our runs"><b>to</b><input type="number" inputmode="numeric" min="0" max="99" id="vol-them-${k}" data-field="vol-them" data-k="${k}" value="${Number.isInteger(r.them) ? r.them : ""}" aria-label="Their runs"></span>` +
      `<button type="button" class="btn small" data-act="vol-swap" data-k="${k}" aria-label="Swap the two scores">⇄</button>` +
      (r.how === "check" && r.us !== r.them ? `<small class="vwarn">Check which score is ours.</small>` : "") + (r.line ? `<small class="vline">${esc(r.line)}</small>` : "") + `</div>`).join("");
    return `<section class="panel impbox" id="vol" aria-labelledby="vol-h"><div class="sec-head"><h2 id="vol-h">Add scores from Volo</h2><button type="button" class="btn small" id="vol-close" data-act="vol-close">Close</button></div>` +
      `<p class="sub">Choose a screenshot or a screen recording of your Volo scores. It is read on this device (nothing is uploaded) and matched to your games by date. Check each row, then save.</p>` +
      `<div class="imp-file"><button type="button" class="btn${v.rows.length ? "" : " primary"}" id="vol-pick" data-act="vol-pick"${v.busy ? " disabled" : ""}>${v.rows.length ? "Choose another file" : "Choose a screenshot or video"}</button>` +
      `<input type="file" id="vol-file" data-field="vol-file" accept="image/png,image/jpeg,image/webp,video/mp4,video/quicktime,video/webm" hidden tabindex="-1" aria-hidden="true"></div>` +
      (v.busy ? `<p class="sub" role="status">${esc(v.msg)}</p>` : "") + (v.err ? `<p class="sub bad" role="alert">${esc(v.err)}</p>` : "") + (!v.busy && v.msg ? `<p class="sub" role="status">${esc(v.msg)}</p>` : "") +
      (v.rows.length || v.seq || (!v.busy && v.msg) ? `<div class="vols">${rows}</div><div class="imp-acts"><button type="button" class="btn" id="vol-add" data-act="vol-add">+ Add a row</button><button type="button" class="btn primary" id="vol-save" data-act="vol-save">Save scores</button></div>` : "") +
      (v.raw ? `<details class="volraw"><summary>What it read</summary><pre>${esc(v.raw)}</pre></details>` : "") + `</section>`;
  }

  let impPdfMod = null;
  async function impPdfLib() {
    try {
      if (!impPdfMod) impPdfMod = import("./vendor/pdfjs/pdf.min.js");
      const lib = await impPdfMod; lib.GlobalWorkerOptions.workerSrc = new URL("vendor/pdfjs/pdf.worker.min.js", document.baseURI).href; return lib;
    } catch (e) { impPdfMod = null; throw impErr("pdflib"); }
  }
  // One PDF page to a grid. The row with Name and the inning numbers gives the columns; every other piece of text goes in the column whose centre is nearest.
  function impPdfGrid(items) {
    const its = items.filter(i => typeof i.str === "string" && i.str.trim()).map(i => ({ s: i.str.trim().slice(0, 120), x: i.transform[4], y: -i.transform[5], w: i.width || 0 }));
    if (!its.length || its.length > 6000) return null;
    its.forEach(i => { i.c = i.x + i.w / 2; });
    its.sort((a, b) => a.y - b.y || a.x - b.x);
    const lines = []; its.forEach(i => { const l = lines[lines.length - 1]; if (l && Math.abs(i.y - l.y) <= 3) l.it.push(i); else lines.push({ y: i.y, it: [i] }); });
    lines.forEach(l => l.it.sort((a, b) => a.x - b.x));
    const hi = lines.findIndex(l => { const a = l.it.map(i => i.s); return a.some(x => IMP_NAMEH.test(x)) && ["1", "2", "3"].every(d => a.some(x => impInn(x) === d)); });
    if (hi < 0) return null;
    const pre = lines.slice(0, hi), cols = lines[hi].it; let opp = "";
    pre.forEach(l => l.it.forEach((i, k) => { if (!opp && /^opponent:?$/i.test(i.s) && l.it[k + 1]) opp = l.it[k + 1].s; }));
    const colOf = i => { const a = i.w > 45 ? i.x + 6 : i.c; let b = 0, bd = 1e9; cols.forEach((h, k) => { const d = Math.abs(a - h.c); if (d < bd) { bd = d; b = k; } }); return b; };
    const rows = lines.slice(hi, hi + 400).map(l => { const row = cols.map(() => ""); l.it.forEach(i => { const k = colOf(i); row[k] = row[k] ? row[k] + " " + i.s : i.s; }); return row; });
    return { rows: rows, date: impDate(pre.map(l => l.it.map(i => i.s).join("  ")).join("\n")), opp: opp.slice(0, 80) };
  }
  async function impPdf(buf) {
    const lib = await impPdfLib();
    const doc = await lib.getDocument({ data: new Uint8Array(buf), isEvalSupported: false, useSystemFonts: false, disableFontFace: true, enableXfa: false, verbosity: 0 }).promise;
    const out = [];
    try {
      for (let p = 1; p <= Math.min(doc.numPages, 150); p++) {
        const page = await doc.getPage(p), g = impPdfGrid((await page.getTextContent()).items); page.cleanup();
        if (g) out.push({ name: "Page " + p, rows: g.rows, date: g.date, opp: g.opp });
      }
    } finally { doc.destroy(); }
    return out;
  }
  // Each tab or page that holds a lineup becomes a game in the list: newest date first.
  function impGames(sheets) {
    const out = [];
    sheets.forEach(s => {
      const text = impGridText(s.rows), r = impRead(text); if (!r.rows.length) return;
      const t = impTab(s.name);
      out.push({ name: s.name, text: text, date: (t && t.date) || s.date || impDate(text) || "", opp: (t && t.opp) || s.opp || "", n: r.n, count: r.rows.length, saved: false, dupe: false, k: out.length });
    });
    return out.sort((a, b) => (b.date || "").localeCompare(a.date || "") || a.k - b.k);
  }
  // Decides what "Import all" does. Names not on the roster are added as inactive players (when the sheet gives M or F). A game is ready when
  // it is not saved yet, not already in history, and passes the same checks as the single review. If a date has several ready pages (drafts),
  // only the fullest one is picked; the rest stay unticked. A tick the captain sets by hand is kept.
  function impPlan(games) {
    games.forEach(g => {
      g.res = impRead(g.text); g.res.rows.forEach(x => { if (!x.pid && x.sex && x.name.split(/[\s,]+/).filter(Boolean).length >= 2) x.pid = "new"; });
      g.dupe = !g.saved && !!impDupe({ res: g.res, date: g.date, opp: g.opp });
      g.issues = g.saved ? [] : impChecks({ res: g.res, date: g.date, opp: g.opp }); g.skip = "";
    });
    const ready = g => !g.saved && !g.dupe && !g.issues.length, best = new Map();
    games.forEach(g => { if (ready(g)) { const b = best.get(g.date); if (!b || g.count > b.count || (g.count === b.count && g.k < b.k)) best.set(g.date, g); } });
    games.forEach(g => { if (ready(g) && best.get(g.date) !== g) g.skip = best.get(g.date).name; if (!g.incSet) g.inc = ready(g) && !g.skip; });
  }
  const IMP_FILE_ERR = {
    type: "That file type isn't supported. Choose a screenshot, an Excel file (.xlsx), a PDF or a .csv.",
    image: "That picture couldn't be read. Try a sharper screenshot of the lineup, or paste the cells instead.",
    noshot: "Couldn't find the lineup in that picture. Crop the screenshot to the table (Lineup Spot, Batter Sex, Name and the inning numbers), or paste the cells instead.",
    shotlib: "The screenshot reader didn't load. Check the connection and try again, or paste the cells instead.",
    xls: "Old Excel files (.xls) can't be read. Save it as .xlsx first, or download it as Excel from Google Sheets.",
    big: "That file is too big to read here. Download just the game tabs, or paste one tab's cells instead.",
    zip: "That doesn't look like a real Excel file. Download it again from Google Sheets as Microsoft Excel (.xlsx).",
    xlsx: "That doesn't look like a real Excel file. Download it again from Google Sheets as Microsoft Excel (.xlsx).",
    xml: "That Excel file couldn't be read. Download it again as Microsoft Excel (.xlsx), or paste the cells instead.",
    pdf: "That doesn't look like a real PDF. Download it again from Google Sheets as PDF.",
    nostream: "This browser can't open Excel files. Update it, or copy the cells from the sheet and paste them instead.",
    pdflib: "The PDF reader didn't load. Check the connection and try again, or paste the cells instead.",
    pass: "That PDF is password protected. Remove the password first.",
    none: "No lineup found in that file. A game needs a table with a Name column and the inning numbers 1, 2, 3 across the top.",
    other: "That file couldn't be read. Try downloading it again, or copy the cells from the sheet and paste them instead."
  };
  // A screenshot of the old sheet: read on this device, then handled exactly like a one-tab PDF.
  // New lineup > From a screenshot: read Adrian's sheet, check names, then make this week's lineup exactly as the sheet has it.
  function shotState(ng) { return ng.shot || (ng.shot = { busy: "", err: "", res: null }); }
  function shotHtml(ng) {
    const sh = shotState(ng);
    let h = `<div class="sec-head ng-who"><h3>Upload the sheet</h3><span class="sub">A screenshot of the Google Sheet lineup</span></div>` +
      `<div class="imp-file"><button type="button" class="btn${sh.res ? "" : " primary"}" id="ng-shot-pick" data-act="ng-shot-pick"${sh.busy ? " disabled" : ""}>${sh.res ? "Choose another screenshot" : "Choose a screenshot"}</button>` +
      `<input type="file" id="ng-shot-file" data-field="ng-shot-file" accept="image/*" hidden tabindex="-1" aria-hidden="true"><span class="sub">Or drag it onto this page, or paste it (Ctrl+V). It is read on this device and not uploaded.</span></div>`;
    if (sh.busy) h += `<p class="imp-sum" id="ng-shot-status" role="status">${esc(sh.busy)}</p>`;
    if (sh.err) h += `<p class="imp-bad" role="alert" id="ng-shot-err" tabindex="-1">${esc(sh.err)}</p>`;
    if (sh.res) {
      const r = sh.res, m = { res: r, date: ng.date, opp: ng.opp }, warn = impChecks(m), dupe = impDupe(m);
      h += `<p class="imp-sum" role="status">${r.rows.length} players, ${r.n} innings, for ${esc(fmtLong(ng.date))}. Check each name, then make the lineup.</p>` + impTable(r, "ng-shot-map");
      if (dupe) warn.unshift("You already have " + (dupe.opponent ? "vs " + dupe.opponent + " on " : "a lineup on ") + fmtLong(dupe.date) + ". Making this one adds a second copy.");
      if (warn.length) h += `<ul class="imp-warn">${warn.map(w => `<li>${esc(w)}</li>`).join("")}</ul>`;
      h += `<p class="hint">EH is the bench. The batting order and every position stay exactly as on the sheet; you can still change anything after.</p>`;
    }
    return h;
  }
  async function shotFile(file) {
    const ng = S.ui.ng; if (!ng || !file || !guard()) return;
    const sh = shotState(ng); if (sh.busy) return;
    if (!/^image\//.test(file.type || "") && !/\.(png|jpe?g|webp|gif|bmp)$/i.test(file.name || "")) { sh.err = IMP_FILE_ERR.image; render(); return; }
    if (file.size > IMP_MAX.image) { sh.err = IMP_FILE_ERR.big; render(); return; }
    sh.err = ""; sh.res = null; sh.busy = "Reading the screenshot..."; render();
    const say = t => { sh.busy = t + "..."; const el = document.getElementById("ng-shot-status"); if (el) el.textContent = sh.busy; };
    try {
      const sheets = await impShot(file, say);
      if (S.ui.ng !== ng) return;
      const games = impGames(sheets); if (!games.length) throw impErr("noshot");
      impPlan(games); sh.res = games[0].res; sh.busy = ""; S.focusId = "ng-make";
    } catch (e) {
      if (S.ui.ng !== ng) return;
      sh.busy = ""; sh.err = IMP_FILE_ERR[e && e.imp ? e.imp : "other"] || IMP_FILE_ERR.other; S.focusId = "ng-shot-err";
    }
    render();
  }
  function createFromShot() {
    const ng = ngState(), sh = ng.shot;
    if (!sh || !sh.res) { toast("Choose a screenshot of the sheet first."); return; }
    if (sh.busy) { toast("Still reading the screenshot..."); return; }
    const date = isDate(ng.date) ? ng.date : todayIso();
    const id = impStore(sh.res, date, (ng.opp || "").trim());
    if (!id) { toast("Match at least one player first."); return; }
    S.ui.newOpen = false; S.ui.ng = null; S.ui.inn = 0;
    location.hash = "game-" + id;
  }
  async function impShot(file, say) {
    if (typeof SHOTGRID === "undefined") throw impErr("shotlib");
    let g;
    try { g = await SHOTGRID.read(file, volWorker, { innings: S.settings.innings }, say); }
    catch (e) { throw impErr(e && e.message === "load" ? "shotlib" : "image"); }
    if (!g) throw impErr("noshot");
    const text = impGridText(g.rows);
    return [{ name: "Screenshot", rows: g.rows, date: impDate(text), opp: "" }];
  }
  async function impFile(file) {
    const m = S.ui.imp; if (!m || !file || !guard()) return;
    const name = String(file.name || "file").slice(0, 120), ext = (name.match(/\.([a-z0-9]+)$/i) || ["", ""])[1].toLowerCase();
    const kind = ext === "xlsx" || ext === "xlsm" ? "xlsx" : ext === "pdf" ? "pdf" : /^(csv|tsv|txt)$/.test(ext) ? "text" : /^(png|jpe?g|webp|gif|bmp)$/.test(ext) || /^image\/(png|jpe?g|webp|gif|bmp)$/.test(file.type || "") ? "image" : "";
    const fail = code => { m.busy = ""; m.err = IMP_FILE_ERR[code] || IMP_FILE_ERR.other; S.focusId = "imp-err"; render(); };
    if (!kind) return fail(ext === "xls" ? "xls" : "type");
    if (file.size > IMP_MAX[kind]) return fail("big");
    m.err = ""; m.busy = "Reading " + name + "..."; m.file = null; m.res = null; m.text = ""; m.opp = ""; m.date = ""; render();
    try {
      const buf = await file.arrayBuffer(), head = String.fromCharCode.apply(null, Array.from(new Uint8Array(buf, 0, Math.min(5, buf.byteLength))));
      let sheets;
      if (kind === "xlsx") { if (head.slice(0, 2) !== "PK") throw impErr("zip"); sheets = await impXlsx(buf); }
      else if (kind === "pdf") { if (head !== "%PDF-") throw impErr("pdf"); sheets = await impPdf(buf); }
      else if (kind === "image") sheets = await impShot(file, t => { m.busy = t + "..."; const el = document.querySelector("#imp .imp-sum[role=status]"); if (el) el.textContent = m.busy; else render(); });
      else sheets = [{ name: name.replace(/\.[^.]+$/, ""), rows: impCells(new TextDecoder().decode(buf)) }];
      if (S.ui.imp !== m) return;
      const games = impGames(sheets); m.busy = "";
      if (!games.length) return fail("none");
      impPlan(games);
      m.file = { name: name, kind: kind, games: games, skipped: sheets.length - games.length, sel: -1 };
      if (games.length === 1) impPickGame(0); else { S.focusId = "imp-games"; render(); }
    } catch (e) {
      if (S.ui.imp !== m) return;
      fail(e && e.imp ? e.imp : e && e.name === "PasswordException" ? "pass" : e && e.name === "InvalidPDFException" ? "pdf" : "other");
    }
  }
  function impPickGame(k) {
    const m = S.ui.imp, f = m && m.file, g = f && f.games[k]; if (!g) return;
    f.sel = k; m.text = g.text; m.opp = g.opp; m.date = g.date || ""; impReadNow();
  }

  // Makes the k-th sub of a sex if it does not exist yet (any captain may create player records).
  function ensureSub(sex, k) {
    const id = subId(sex, k);
    if (!S.players.has(id)) {
      S.players.set(id, subDoc(id, sex));
      save("players/" + id, 0);
    }
    return id;
  }
  function subDoc(id, sex) { return normPlayer(id, { name: subLabel(id, null), sex: sex, active: true, available: false, positions: [], dnp: ["P", "SS", "LC", "RC", "LF"], maxInnings: 3 }); }
  function subIds(sex, count) { const out = []; for (let k = 1; k <= count; k++) out.push(ensureSub(sex, k)); return out; }
  function addPlayer(src, toGame) {
    if (!guard()) return null;
    const name = (src.name || "").trim().replace(/\s+/g, " ").slice(0, 80); const sex = src.sex;
    if (!name) { toast("Type the player's name first, like Last, First."); return null; }
    if (sex !== "M" && sex !== "F") { toast("Pick M or F so the co-ed rules work."); return null; }
    if (Array.from(S.players.values()).some(p => p.name.toLowerCase() === name.toLowerCase())) { toast(name + " is already on the roster."); return null; }
    const id = newPlayerId(name);
    S.players.set(id, normPlayer(id, { name: name, sex: sex, active: true, available: !!toGame, positions: src.pos ? [src.pos] : [] }));
    save("players/" + id, 0);
    toast(fullName({ name: name }) + " added");
    return id;
  }
  function copy(text, label) {
    const done = () => { S.ui.copyText = null; toast(label + " copied"); render(); };
    const fail = () => { S.ui.copyText = text; S.ui.copyFocus = true; render(); toast("Copying is blocked here. Select the text below and copy it."); };
    try { const p = navigator.clipboard && navigator.clipboard.writeText(text); if (p && p.then) p.then(done, fail); else fail(); } catch (e) { fail(); }
  }
  function savePlayerDlg() {
    const d = S.ui.pd; const g = S.games.get(d.gid); const pl = S.players.get(d.pid);
    if (!g || !guard()) return;
    const idx = g.order.findIndex(e => e.p === d.pid); if (idx < 0) { S.ui.pd = null; render(); return; }
    let changed = false;
    if (pl && (pl.injury !== d.inj || (d.inj === "limited" && pl.maxInnings !== d.max))) { pl.injury = d.inj; if (d.inj === "limited") pl.maxInnings = d.max; save("players/" + pl.id); changed = true; }
    snap(g);
    const e = g.order[idx]; const wasGone = e.pos.indexOf("OUT");
    if (d.att === "gone") { markNoShow(g, idx); changed = true; }
    else if (d.att === "left") { e.pos = e.pos.map((p, i) => i >= d.after ? "OUT" : p === "OUT" ? "" : p); changed = true; }
    else { e.pos = e.pos.map(p => p === "OUT" ? "" : p); if (wasGone >= 0) changed = true; }
    touch(g);
    S.ui.pd = null;
    if (d.att === "gone") { S.ui.pd = null; replanAfterNoShow(g, S.ui.inn, nameMap(g).get(d.pid) || (pl ? fullName(pl) : "They")); return; }
    if (changed) { S.ui.rb = { gid: g.id, from: d.att === "left" ? Math.min(d.after, g.innings - 1) : Math.min(S.ui.inn, g.innings - 1) }; S.focusId = "rb-go"; }
    else { S.focusId = "pn-" + d.pid; toast("Saved"); }
    render();
  }

  // Same-spot highlight in the lineup grid: hover a cell (computer) or tap one (phone, tablet) to see that spot in
  // every inning. A tapped cell stays lit while it's selected, through redraws; hover wins while the mouse is on a cell.
  function spotHl(cell) {
    document.querySelectorAll("table.hl").forEach(t => t.classList.remove("hl"));
    document.querySelectorAll(".cell.same").forEach(c => c.classList.remove("same"));
    if (!cell || !cell.dataset.pos) { const pk = S.ui.pick; cell = pk ? document.getElementById("c-" + pk.pid + "-" + pk.i) : null; }
    const q = cell && cell.dataset.pos, tb = cell && cell.closest("table"); if (!q || !tb) return;
    tb.querySelectorAll(".cell[data-pos]").forEach(c => { if (c.dataset.pos === q) c.classList.add("same"); });
    tb.classList.add("hl");
  }
  document.addEventListener("mouseover", ev => { const c = ev.target.closest && ev.target.closest(".cell"); spotHl(c && c.dataset.pos ? c : null); });
  document.addEventListener("focusin", ev => { const c = ev.target.closest && ev.target.closest(".cell"); spotHl(c && c.dataset.pos ? c : null); });
  document.addEventListener("click", ev => {
    if (S.suppressClick) { S.suppressClick = false; ev.preventDefault(); return; }
    const t = ev.target.closest("[data-act]"); if (!t) return;
    const act = t.dataset.act; const r = route();
    const g = r.id ? S.games.get(r.id) : null;
    switch (act) {
      case "gr-arch": gameAction("arch", t.dataset.gid); break;
      case "gr-del": gameAction("del", t.dataset.gid); break;
      case "imp-open": if (!guard()) return; S.ui.imp = impNew(); S.focusId = "imp-pick"; render(); break;
      case "imp-close": S.ui.imp = null; S.focusId = "imp-open"; render(); break;
      case "vol-open": if (!guard()) return; S.ui.vol = volNew(); S.focusId = "vol-pick"; render(); break;
      case "vol-close": S.ui.vol = null; S.focusId = "vol-open"; render(); break;
      case "vol-pick": { const fi = document.getElementById("vol-file"); if (fi && guard()) fi.click(); break; }
      case "vol-swap": { const r = S.ui.vol && S.ui.vol.rows[+t.dataset.k]; if (r) { const a = r.us; r.us = r.them; r.them = a; r.how = "name"; S.focusId = t.id; render(); } break; }
      case "vol-add": if (S.ui.vol) { const v = S.ui.vol; v.rows.push({ k: v.rows.length, on: true, gid: "", us: NaN, them: NaN, how: "", line: "", label: "by hand" }); v.seq = v.rows.length; S.focusId = "vol-game-" + (v.rows.length - 1); render(); } break;
      case "vol-save": volSave(); break;
      case "imp-pick": { const fi = document.getElementById("imp-file"); if (fi && guard()) fi.click(); break; }
      case "imp-unfile": if (S.ui.imp) { S.ui.imp = impNew(); S.focusId = "imp-ta"; render(); } break;
      case "imp-g": impPickGame(Number(t.dataset.k)); break;
      case "imp-all": impAll(); break;
      case "imp-read": impReadNow(); break;
      case "imp-save": impSave(); break;
      case "ng-shot-pick": { const fi = document.getElementById("ng-shot-file"); if (fi && guard()) fi.click(); break; }
      case "ng-mode": { const ng = ngState(); ng.mode = t.dataset.v; S.focusId = t.id; render(); break; }
      case "new-open": if (!guard()) return; S.ui.newOpen = true; S.ui.ng = null; S.focusId = "ng-date"; render(); break;
      case "ng-toggle": { const ng = ngState(); const id = t.dataset.pid; if (ng.sel.has(id)) ng.sel.delete(id); else ng.sel.add(id); S.focusId = t.id; render(); break; }
      case "ng-use-game": {
        const sel = document.getElementById("ng-roster-src"); const sg = sel ? S.games.get(sel.value) : null; if (!sg) return;
        const ng = ngState(); ng.sel = new Set(sg.order.map(e => e.p).filter(id => { const p = S.players.get(id); return p && p.active && !/^sub-/.test(id); }));
        ng.subM = Math.min(MAX_SUBS, sg.order.filter(e => /^sub-m/.test(e.p)).length); ng.subF = Math.min(MAX_SUBS, sg.order.filter(e => /^sub-f/.test(e.p)).length);
        const ns = ng.subM + ng.subF;
        toast("Picked the " + ng.sel.size + " players" + (ns ? " and " + ns + " " + plural(ns, "sub", "subs") : "") + " from that game"); S.focusId = "ng-make"; render(); break;
      }
      case "ng-sub": {
        const ng = ngState(); const k = t.dataset.sex === "F" ? "subF" : "subM";
        ng[k] = Math.max(0, Math.min(MAX_SUBS, (ng[k] || 0) + Number(t.dataset.d)));
        S.focusId = t.id; render(); break;
      }
      case "add-sub": {
        if (!g || !guard()) return;
        const sex = t.dataset.sex === "F" ? "F" : "M"; let k = 1;
        while (k <= MAX_SUBS && g.order.some(e => e.p === subId(sex, k))) k++;
        if (k > MAX_SUBS) { toast("That's already " + MAX_SUBS + " subs."); return; }
        const id = ensureSub(sex, k);
        snap(g); toggleAvail(g, id); touch(g);
        toast(subLabel(id, g) + " added. Tap Auto-fill to place them."); S.focusId = "chip-" + id; render(); break;
      }
      case "dup-game": {
        if (!g || !guard()) return;
        const date = defaultNextDate(g); let id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
        while (S.games.has(id)) id = "g-" + date.replace(/-/g, "") + "-" + rid(4);
        S.games.set(id, { id: id, date: date, opponent: "", innings: g.innings, order: copyOrder(g, g.innings), createdAt: new Date().toISOString() });
        save("games/" + id, 0); S.ui.inn = 0; toast("Copied. Set the date and who you are playing."); location.hash = "game-" + id; break;
      }
      case "load-game": {
        if (!g || !guard()) return;
        const sel = document.getElementById("load-src"); const sg = sel ? S.games.get(sel.value) : null; if (!sg) return;
        snap(g); g.order = copyOrder(sg, g.innings); touch(g);
        toast("Loaded the lineup from " + fmtLong(sg.date) + ". Tap Undo to go back."); S.focusId = "btn-undo"; render(); break;
      }
      case "ng-make": createGame(t.dataset.mode === "copy" ? "copy" : t.dataset.mode === "empty" ? "empty" : t.dataset.mode === "shot" ? "shot" : "fill"); break;
      case "help-off": S.ui.helpOff = true; try { localStorage.setItem("acc-lineups-help-off", "1"); } catch (e) { /* storage blocked */ } render(); break;
      case "new-close": S.ui.newOpen = false; S.focusId = "btn-new"; render(); break;
      case "who-toggle": if (!g) return; S.ui.whoOpen = S.ui.whoOpen === g.id ? null : g.id; S.focusId = "btn-who"; render(); break;
      case "ns-back": if (!g || !guard() || !(g.ns || []).includes(t.dataset.pid)) return; snap(g); toggleAvail(g, t.dataset.pid); touch(g); toast(`${fullName(S.players.get(t.dataset.pid))} is back in. Tap Auto-fill to place them.`); S.focusId = "btn-rebuild"; render(); break;
      case "avail": if (!g || !guard()) return; snap(g); toggleAvail(g, t.dataset.pid); touch(g); S.focusId = t.id; render(); break;
      case "pick": {
        if (!g || !guard()) return;
        const i = +t.dataset.i; S.ui.pick = { gid: g.id, pid: t.dataset.pid, i: i }; S.ui.inn = i;
        S.focusId = pickFocusId(g, t.dataset.pid, i); render(); break;
      }
      case "set": {
        const pk = S.ui.pick; const gp = pk ? S.games.get(pk.gid) : null;
        if (!gp || !guard()) return;
        const idx = gp.order.findIndex(e => e.p === pk.pid); if (idx < 0) { closePick(); return; }
        snap(gp);
        const msg = assign(gp, idx, pk.i, t.dataset.pos); touch(gp);
        if (msg) toast(msg);
        if (prefs.auto && pk.i < gp.innings - 1) { pk.i++; S.ui.inn = pk.i; S.focusId = pickFocusId(gp, pk.pid, pk.i); render(); }
        else closePick();
        break;
      }
      case "pk-step": {
        const pk = S.ui.pick; const gp = pk ? S.games.get(pk.gid) : null; if (!gp) return;
        pk.i = Math.max(0, Math.min(gp.innings - 1, pk.i + Number(t.dataset.d))); S.ui.inn = pk.i;
        S.focusId = t.id; render(); break;
      }
      case "close-pick": closePick(); break;
      case "cmp-toggle": { const g2 = g; if (!g2) return; S.ui.cmpOpen = S.ui.cmpOpen === g2.id ? null : g2.id; S.focusId = "btn-cmp"; render(); break; }
      case "inn": S.ui.inn = +t.dataset.i; S.ui.dsel = null; S.focusId = t.id || null; render(); break;
      case "pl-view": S.ui.plView = t.dataset.v === "cards" ? "cards" : "list"; try { localStorage.setItem("acc-lineups-plview", S.ui.plView); } catch (e) { /* storage blocked */ } S.focusId = t.id; render(); break;
      case "run": {
        if (!g || !guard()) return;
        const who = t.dataset.who === "them" ? "them" : "us"; const i = Math.max(0, Math.min(S.ui.inn, g.innings - 1));
        if (!g.runs) g.runs = { us: [], them: [] };
        const a = g.runs[who]; while (a.length < g.innings) a.push(0);
        if (Number(t.dataset.d) < 0) {
          // Fixing a mistake: take a run off the inning on screen, or else the latest inning that has one.
          let k = a[i] > 0 ? i : -1;
          if (k < 0) for (let j = a.length - 1; j >= 0; j--) if (a[j] > 0) { k = j; break; }
          if (k < 0) return;
          a[k]--; if (k !== i) toast(`Took a run off inning ${k + 1}`);
        } else a[i] = Math.min(99, (a[i] || 0) + 1);
        touch(g); S.focusId = t.id; render(); break;
      }
      case "g-home": if (!g || !guard()) return; g.home = t.dataset.v === "away" ? "away" : "home"; touch(g); S.focusId = t.id; render(); break;
      case "ng-level": {
        const ng = ngState(); ng.level = levelOf(t.dataset.v).k; const pv = document.getElementById("ng-pv");
        if (pv) {
          pvSync(ng.level); const k = LEVELS.findIndex(l => l.k === ng.level);
          pv.scrollTo({ left: k * pv.clientWidth, behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "auto" : "smooth" });
          break;
        }
        S.focusId = t.id; render(); break;
      }
      case "show-open": {
        const id = t.dataset.gid; if (!S.games.has(id)) return;
        // Browser full screen needs this tap; the board still fills the window if the browser says no.
        try { const d = document.documentElement; if (d.requestFullscreen && !document.fullscreenElement) d.requestFullscreen({ navigationUI: "hide" }).catch(() => {}); } catch (e) { /* not allowed here */ }
        location.hash = "show-" + id; break;
      }
      // Captains go back to the lineup they were changing; the team goes back to the tab it came from.
      case "show-exit": S.ui.dsel = null; location.hash = isEditor() ? "game-" + t.dataset.gid : backTab(); break;
      case "undo": if (!g || !guard()) return; if (undo(g)) toast("Undone"); S.focusId = "btn-undo"; render(); break;
      case "rb-open": if (!g || !guard()) return; S.ui.rb = { gid: g.id, from: -1 }; S.focusId = "rb-go"; render(); break;
      case "rb-from": if (S.ui.rb) { S.ui.rb.from = +t.dataset.f; S.focusId = t.id; render(); } break;
      case "rb-new": S.ui.newer = S.ui.newer === false; S.focusId = "rb-new"; render(); break;
      case "rb-level": if (S.ui.rb) { S.ui.rb.level = levelOf(t.dataset.v).k; S.focusId = t.id; render(); } break;
      case "rb-close": S.ui.rb = null; S.focusId = route().v === "show" ? "sh-replan" : "btn-rebuild"; render(); break;
      case "bp-open": if (!g || !guard()) return; S.ui.dsel = null; S.ui.bp = { gid: g.id, pid: t.dataset.pid }; S.focusId = "bp-cancel"; render(); break;
      case "bp-close": { const d = S.ui.bp; S.ui.bp = null; if (d) S.focusId = "bp-" + d.pid; render(); break; }
      case "bp-out": {
        const d = S.ui.bp; const gg = d ? S.games.get(d.gid) : null; if (!gg || !guard()) return;
        const idx = gg.order.findIndex(e => e.p === d.pid); S.ui.bp = null;
        if (idx < 0) { render(); return; }
        const from = Math.max(0, Math.min(+t.dataset.from || 0, gg.innings - 1)); const nm = nameMap(gg).get(d.pid);
        snap(gg);
        if (!from) { markNoShow(gg, idx); touch(gg); replanAfterNoShow(gg, S.ui.inn, nm); break; }
        // Innings before they left keep whatever they played (a spot wrongly marked Out earlier opens up again).
        else gg.order[idx].pos = gg.order[idx].pos.map((p, k) => k >= from ? "OUT" : p === "OUT" ? "" : p);
        touch(gg);
        const open = gapPlan(gg, from).length;
        toast(`${nm} ${from ? "left after inning " + from + ", out from inning " + (from + 1) + " on" : "is out of this game"}.${open ? " Their spots are open: drag someone in or tap Fill." : ""} Undo is at the top.`);
        S.focusId = open ? "sh-fill" : "sh-undo"; render(); break;
      }
      case "bp-back": {
        const d = S.ui.bp; const gg = d ? S.games.get(d.gid) : null; if (!gg || !guard()) return;
        const e = gg.order.find(x => x.p === d.pid); S.ui.bp = null; if (!e) { render(); return; }
        snap(gg); e.pos = e.pos.map(p => p === "OUT" ? "" : p); touch(gg);
        toast(`${nameMap(gg).get(d.pid)} is back in. Tap their empty squares to place them, or Re-plan.`);
        S.focusId = "bp-" + d.pid; render(); break;
      }
      case "fill-gaps": {
        if (!g || !guard()) return;
        const i = Math.max(0, Math.min(S.ui.inn, g.innings - 1)); const moves = gapPlan(g, i); if (!moves.length) return;
        snap(g); moves.forEach(m => { g.order[m.idx].pos[m.k] = m.p; }); touch(g);
        const names = nameMap(g); const first = moves.filter(m => m.k === i).map(m => `${names.get(g.order[m.idx].p)} to ${m.p}`);
        toast(`Filled ${moves.length} open ${plural(moves.length, "spot", "spots")}${first.length ? ` (inning ${i + 1}: ${first.join(", ")})` : ""}. Undo is at the top.`);
        S.focusId = "sh-undo"; render(); break;
      }
      case "sh-replan": { if (!g || !guard()) return; S.ui.rb = { gid: g.id, from: Math.max(0, Math.min(S.ui.inn, g.innings - 1)) }; S.focusId = "rb-go"; render(); break; }
      case "rb-go": {
        const rb = S.ui.rb; const gg = rb ? S.games.get(rb.gid) : null; if (!gg || !guard()) return;
        snap(gg); gg.level = levelOf(rb.level || gg.level || S.settings.level).k; rebuild(gg, rb.from); touch(gg); S.ui.rb = null;
        const A2 = analyze(gg);
        toast(A2.fails ? `Done, but ${A2.fails} ${plural(A2.fails, "thing is", "things are")} still to fix. See the list at the top.` : rb.from < 0 ? "Done. Tap Undo to go back to the old lineup." : `Filled in innings ${rb.from + 1}-${gg.innings}.`);
        S.focusId = "btn-rebuild"; render(); break;
      }
      case "pd-open": {
        if (!g || !guard()) return;
        const pl = S.players.get(t.dataset.pid); const e = g.order.find(x => x.p === t.dataset.pid); if (!e) return;
        const k = e.pos.indexOf("OUT");
        S.ui.pd = { gid: g.id, pid: t.dataset.pid, inj: pl ? pl.injury : "healthy", max: pl ? pl.maxInnings : 3, att: k >= 0 ? "left" : "here", after: k > 0 ? k : Math.max(1, Math.min(S.ui.inn + 1, g.innings - 1)) };
        S.focusId = "pd-save"; render(); break;
      }
      case "pd-inj": if (S.ui.pd) { S.ui.pd.inj = t.dataset.v; S.focusId = t.id; render(); } break;
      case "pd-max": if (S.ui.pd) { const gg = S.games.get(S.ui.pd.gid); S.ui.pd.max = Math.max(1, Math.min((gg ? gg.innings : 6) - 1, S.ui.pd.max + Number(t.dataset.d))); S.focusId = t.id; render(); } break;
      case "pd-att": if (S.ui.pd) { S.ui.pd.att = t.dataset.v; S.focusId = t.id; render(); } break;
      case "pd-close": { const d = S.ui.pd; S.ui.pd = null; if (d) S.focusId = "pn-" + d.pid; render(); break; }
      case "pd-save": savePlayerDlg(); break;
      case "qa-open": if (!guard()) return; S.ui.qa = { name: "", sex: "", pos: "" }; S.focusId = "qa-name"; render(); break;
      case "qa-close": S.ui.qa = null; S.focusId = "btn-qa"; render(); break;
      case "qa-sex": if (S.ui.qa) { S.ui.qa.sex = t.dataset.sex; S.focusId = t.id; render(); } break;
      case "confirm": if (!(t.dataset.what === "clear" ? guard() : adminGuard())) return; S.ui.confirm = t.dataset.what; render(); break;
      case "cancel-confirm": S.ui.confirm = null; render(); break;
      case "clear-yes": if (!g || !guard()) return; snap(g); g.order.forEach(e => { e.pos = e.pos.map(p => p === "OUT" ? "OUT" : ""); }); S.ui.confirm = null; touch(g); toast("Positions cleared. Undo brings them back."); render(); break;
      case "del-yes": if (!g || !adminGuard()) return; S.games.delete(g.id); S.ui.confirm = null; removeDoc("games/" + g.id); toast("Game deleted"); location.hash = "games"; break;
      case "copy-text": { const gg = S.games.get(t.dataset.gid) || g; if (gg) copy(chatText(gg), "Lineup text"); break; }
      case "copy-tsv": { const gg = S.games.get(t.dataset.gid) || g; if (gg) copy(sheetTsv(gg), "Sheet rows"); break; }
      case "print": { const gg = S.games.get(t.dataset.gid) || g; if (gg) printCard(gg); break; }
      case "pl-open": S.ui.openPl = t.dataset.id; S.ui.confirm = null; S.focusId = "pl-x"; render(); break;
      case "pl-close": { const id = S.ui.openPl; S.ui.openPl = null; S.ui.confirm = null; if (id) S.focusId = "pl-open-" + id; render(); break; }
      case "pl-step": if (t.dataset.id && S.players.has(t.dataset.id)) { S.ui.openPl = t.dataset.id; S.ui.confirm = null; S.focusId = t.id; render(); } break;
      case "pl-sex": { if (!adminGuard()) return; const p = S.players.get(t.dataset.id); if (!p) return; p.sex = t.dataset.sex; save("players/" + p.id); S.focusId = t.id; render(); break; }
      case "pl-inj": { if (!guard()) return; const p = S.players.get(t.dataset.id); if (!p) return; p.injury = t.dataset.v; save("players/" + p.id); S.focusId = t.id; render(); break; }
      case "pl-cyc": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.id); const q = t.dataset.q; if (!p) return;
        if (p.positions.indexOf(q) >= 0) { p.positions = p.positions.filter(x => x !== q); p.dnp.push(q); }
        else if (p.dnp.indexOf(q) >= 0) p.dnp = p.dnp.filter(x => x !== q);
        else p.positions.push(q);
        save("players/" + p.id); S.focusId = t.id; render(); break;
      }
      case "pl-tag": { if (!adminGuard()) return; const p = S.players.get(t.dataset.id); if (!p || SUB_RE.test(p.id)) return; setTag(p, t.dataset.q, t.dataset.v); S.focusId = t.id; render(); break; }
      case "dc-mv": {
        if (!adminGuard()) return; const q = t.dataset.q; if (!isField(q)) return;
        const a = depthNow()[q].slice(), k = a.indexOf(t.dataset.id), j = k + (t.dataset.d === "1" ? 1 : -1);
        if (k < 0 || j < 0 || j >= a.length) return;
        a[k] = a[j]; a[j] = t.dataset.id; S.settings.depth = Object.assign({}, S.settings.depth, { [q]: a }); save("team/settings");
        S.focusId = "dc-" + q + "-" + t.dataset.id + (t.dataset.d === "1" ? "-d" : "-u"); render(); break;
      }
      case "core-tog": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.pid); if (!p || SUB_RE.test(p.id)) return;
        p.core = !p.core; save("players/" + p.id); S.focusId = t.id; render(); break;
      }
      case "cflex-tog": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.pid); if (!p || SUB_RE.test(p.id) || !p.core) return;
        p.cflex = !p.cflex; save("players/" + p.id); S.focusId = t.id; render(); break;
      }
      case "lg-tog": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.pid); if (!p || SUB_RE.test(p.id)) return;
        p.lg = !p.lg; save("players/" + p.id); S.focusId = t.id; render(); break;
      }
      case "dc-reset": {
        if (!adminGuard()) return; const q = t.dataset.q; if (!isField(q)) return;
        const d = Object.assign({}, S.settings.depth); delete d[q]; S.settings.depth = d; save("team/settings"); render(); break;
      }
      case "tag-cyc": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.id); const q = t.dataset.q; if (!p || SUB_RE.test(p.id) || !isField(q)) return;
        const steps = NO_BACKUP.indexOf(q) >= 0 ? ["S", "R", "M", "X"] : ["S", "R", "B", "M", "X"];
        const cur = tagsOf(p)[q] || "X"; setTag(p, q, steps[(steps.indexOf(cur) + 1) % steps.length]); S.focusId = t.id; render(); break;
      }
      case "tags-saveall": {
        if (!adminGuard()) return; const un = untagged();
        un.forEach(p => { p.tags = autoTags(p); applyTags(p); save("players/" + p.id); });
        toast(`Saved tags for ${un.length} ${plural(un.length, "player", "players")}. Auto-fill uses them now.`); S.focusId = "tc-" + (un[0] ? un[0].id : "") + "-P"; render(); break;
      }
      case "pl-learn": {
        if (!adminGuard()) return; const p = S.players.get(t.dataset.id); const h = p && learnedAll().H[p.id]; if (!p || !h || p.tags) return;
        const extra = Object.keys(h.raw).filter(q => h.raw[q] >= 2 && p.positions.indexOf(q) < 0 && p.dnp.indexOf(q) < 0).sort((a, b) => h.raw[b] - h.raw[a]);
        p.positions = p.positions.concat(extra).slice(0, 10); save("players/" + p.id); toast(`Added ${listText(extra)} to ${fullName(p)}'s positions`);
        S.focusId = "pl-open-" + p.id; render(); break;
      }
      case "pl-del-yes": { if (!adminGuard()) return; const p = S.players.get(t.dataset.id); if (!p) return; S.players.delete(p.id); S.ui.confirm = null; S.ui.openPl = null; removeDoc("players/" + p.id); toast(fullName(p) + " deleted"); render(); break; }
      case "copy-team": copy(location.origin + location.pathname, "Team link"); break;
      case "signin-open": S.ui.signin = { err: "", busy: false }; S.focusId = "si-pin"; render(); break;
      case "signin-close": S.ui.signin = null; S.focusId = "btn-signin"; render(); break;
      case "view-team": if (!session) return; S.ui.teamView = true; S.canWrite = false; S.ui.pick = null; S.ui.rb = null; S.ui.pd = null; S.ui.confirm = null; S.ui.newOpen = false; S.focusId = "vw-team"; if (/^#(game|roster)/.test(location.hash)) { location.hash = /^#game-/.test(location.hash) ? "card-" + location.hash.slice(6) : "games"; } render(); break;
      case "view-captain": if (!session) return; S.ui.teamView = false; S.canWrite = true; S.focusId = "vw-captain"; render(); break;
      case "ed-add": { const E = edState(); E.form = { id: "", name: "", pin: "", role: "coach", view: "full", show: false, busy: false, err: "" }; E.del = null; S.focusId = "ed-name"; render(); break; }
      case "ed-edit": { const E = edState(); const x = (E.list || []).find(e => e.id === t.dataset.id); if (!x) return; E.form = { id: x.id, name: x.name, pin: "", role: x.role, view: x.view, show: false, busy: false, err: "" }; E.del = null; S.focusId = "ed-name"; render(); break; }
      case "ed-cancel": { const E = edState(); E.form = null; S.focusId = "ed-add"; render(); break; }
      case "ed-role": { const f = edState().form; if (!f) return; f.role = t.dataset.v === "admin" ? "admin" : "coach"; S.focusId = t.id; render(); break; }
      case "ed-show": { const f = edState().form; if (!f) return; f.show = !f.show; S.focusId = "ed-pin"; render(); break; }
      case "ed-del": { const E = edState(); if (!UUID_RE.test(String(t.dataset.id))) return; E.del = t.dataset.id; E.form = null; S.focusId = "ed-del-yes"; render(); break; }
      case "ed-del-no": { const E = edState(); const id = E.del; E.del = null; S.focusId = id ? "ed-del-" + id : "ed-add"; render(); break; }
      case "ed-del-yes": removeEditor(t.dataset.id); break;
      case "ed-retry": { const E = edState(); E.err = ""; loadEditors(); break; }
      case "lock": { const tok = session; forgetSession(); S.canWrite = false; if (tok && sb) { rpc("logout", { p_token: tok }).catch(() => {}); } toast("Signed out on this device."); location.hash = "games"; render(); break; }
      case "np-sex": S.ui.np.sex = t.dataset.sex; S.focusId = t.id; render(); break;
    }
  });

  // Importer: a screenshot pasted while the importer is open is read straight away.
  document.addEventListener("paste", ev => {
    const ngp = S.ui.ng && S.ui.ng.mode === "shot" && document.getElementById("ng-shot-file") ? S.ui.ng : null;
    if (!S.canWrite || (ngp ? ngp.shot && ngp.shot.busy : !S.ui.imp || S.ui.imp.busy)) return;
    const it = Array.from((ev.clipboardData && ev.clipboardData.items) || []).find(x => x.kind === "file" && /^image\//.test(x.type));
    const f = it && it.getAsFile(); if (!f) return;
    ev.preventDefault(); if (ngp) shotFile(f); else impFile(f);
  });
  // Importer / New lineup > From a screenshot: drop a file anywhere while it is open. A missed drop would otherwise open the file in place of the app.
  const dropBox = () => document.getElementById("imp") || document.querySelector(".ng-shot-drop") || document.querySelector(".imp-file");
  ["dragover", "drop"].forEach(type => document.addEventListener(type, ev => {
    if (!ev.dataTransfer || Array.from(ev.dataTransfer.types || []).indexOf("Files") < 0) return;
    const ngp = S.ui.ng && S.ui.ng.mode === "shot" && document.getElementById("ng-shot-file") ? S.ui.ng : null;
    if (!S.ui.imp && !ngp) return;
    ev.preventDefault(); const box = dropBox();
    if (type === "dragover") { if (box) box.classList.add("imp-drag"); return; }
    if (box) box.classList.remove("imp-drag");
    const f = ev.dataTransfer.files[0]; if (!f || !S.canWrite) return;
    if (ngp) { if (!(ngp.shot && ngp.shot.busy)) shotFile(f); } else impFile(f);
  }));
  document.addEventListener("dragleave", ev => { if (!ev.relatedTarget) document.querySelectorAll(".imp-drag").forEach(x => x.classList.remove("imp-drag")); });

  document.addEventListener("input", ev => {
    const el = ev.target; const f = el.dataset && el.dataset.field; if (!f) return;
    const r = route(); const g = r.v === "game" || r.v === "show" ? S.games.get(r.id) : null;
    switch (f) {
      case "g-opp": if (g && S.canWrite) {
        g.opponent = el.value.slice(0, 80); touch(g);
        const hg = r.v === "show" && document.querySelector(".sh-game"); if (hg) hg.textContent = showGameText(g, true);
      } break;
      case "ng-date": ngState().date = el.value; break;
      case "ng-opp": ngState().opp = el.value; break;
      case "imp-opp": if (S.ui.imp) S.ui.imp.opp = el.value.slice(0, 120); break;
      case "imp-text": if (S.ui.imp) { S.ui.imp.text = el.value.slice(0, 200000); if (ev.inputType === "insertFromPaste") impReadNow(); } break;
      case "ed-name": if (S.ui.eds && S.ui.eds.form) S.ui.eds.form.name = el.value.slice(0, 40); break;
      case "ed-pin": if (S.ui.eds && S.ui.eds.form) S.ui.eds.form.pin = el.value.slice(0, 6); break;
      case "np-name": S.ui.np.name = el.value; break;
      case "qa-name": if (S.ui.qa) S.ui.qa.name = el.value; break;
      case "pl-name": { const p = S.players.get(el.dataset.id); if (p && canAdmin()) { p.name = el.value.slice(0, 80); save("players/" + p.id, 700); } break; }
      case "set-team": if (canAdmin()) { S.settings.teamName = el.value.slice(0, 60); save("team/settings", 700); const b = document.querySelector(".brand span"); if (b) b.innerHTML = brandHtml(); } break;
    }
  });

  document.addEventListener("change", ev => {
    const el = ev.target; const f = el.dataset && el.dataset.field; if (!f) return;
    const r = route(); const g = r.v === "game" ? S.games.get(r.id) : null;
    const pl = el.dataset.id ? S.players.get(el.dataset.id) : null;
    const setNum = (k, lo, hi, def) => { if (adminGuard()) { S.settings[k] = clampInt(el.value, lo, hi, def); save("team/settings"); render(); } };
    switch (f) {
      case "g-date": if (g && guard() && isDate(el.value)) { g.date = el.value; touch(g); } break;
      case "g-inn": if (g && guard()) { snap(g); const n = clampInt(el.value, 3, 12, g.innings); g.innings = n; g.order.forEach(e => { e.pos = fit(e.pos, n); }); if (S.ui.inn >= n) S.ui.inn = n - 1; touch(g); render(); } break;
      case "ng-src": ngState().src = el.value; break;
      case "ng-shot-file": { const fl = el.files && el.files[0]; el.value = ""; if (fl) shotFile(fl); break; }
      case "ng-shot-map": { const sh = S.ui.ng && S.ui.ng.shot, x = sh && sh.res && sh.res.rows[Number(el.dataset.k)]; if (x) { x.pid = String(el.value).slice(0, 80); S.focusId = el.id; render(); } break; }
      case "ng-same": ngState().same = el.value; break;
      case "imp-inc": { const g = S.ui.imp && S.ui.imp.file && S.ui.imp.file.games[Number(el.dataset.k)]; if (g && !g.saved) { g.inc = el.checked; g.incSet = true; S.focusId = el.id; render(); } break; }
      case "vol-file": { const fl = el.files && el.files[0]; el.value = ""; if (fl) volFile(fl); break; }
      case "vol-on": { const r = S.ui.vol && S.ui.vol.rows[+el.dataset.k]; if (r) { r.on = el.checked; S.focusId = el.id; render(); } break; }
      case "vol-game": { const r = S.ui.vol && S.ui.vol.rows[+el.dataset.k]; if (r) { r.gid = S.games.has(el.value) ? el.value : ""; if (r.gid) r.on = true; S.focusId = el.id; render(); } break; }
      case "vol-us": case "vol-them": { const r = S.ui.vol && S.ui.vol.rows[+el.dataset.k]; if (r) { const n = parseInt(el.value, 10); r[f === "vol-us" ? "us" : "them"] = Number.isInteger(n) ? Math.max(0, Math.min(99, n)) : NaN; } break; }
      case "imp-file": { const fl = el.files && el.files[0]; el.value = ""; if (fl) impFile(fl); break; }
      case "imp-date": if (S.ui.imp) { S.ui.imp.date = isDate(el.value) ? el.value : ""; if (S.ui.imp.res) { S.focusId = el.id; render(); } } break;
      case "imp-map": { const m = S.ui.imp, x = m && m.res && m.res.rows[Number(el.dataset.k)]; if (x) { x.pid = String(el.value).slice(0, 80); S.focusId = el.id; render(); } break; }
      case "me": S.ui.me = el.value; try { localStorage.setItem("acc-lineups-me", S.ui.me); } catch (e) { /* storage blocked */ } S.focusId = "me-sel"; render(); break;
      case "ng-date": ngState().date = el.value; break;
      case "qa-pos": if (S.ui.qa) S.ui.qa.pos = el.value; break;
      case "np-pos": S.ui.np.pos = el.value; break;
      case "set-innings": setNum("innings", 3, 12, 6); break;
      case "set-maxmen": setNum("maxMenInRow", 1, 12, 3); break;
      case "set-minw": setNum("minWomenOnField", 0, 10, 3); break;
      case "set-maxsits": setNum("maxSits", 0, 12, 2); break;
      case "set-strategy": if (adminGuard()) { S.settings.sitStrategy = el.value === "experience" ? "experience" : "even"; save("team/settings"); render(); } break;
      case "set-wrap": if (adminGuard()) { S.settings.wrapOrder = el.checked; save("team/settings"); render(); } break;
      case "set-hist": setNum("histWeight", 0, 3, 2); break;
      case "set-level": if (adminGuard()) { S.settings.level = levelOf(el.value).k; save("team/settings"); render(); } break;
      case "ss-since": if (isDate(el.value) || el.value === "") { if (canAdmin()) { S.settings.seasonStart = el.value; S.ui.since = ""; save("team/settings"); } else S.ui.since = el.value; render(); } break;
      case "ss-sort": S.ui.sort = el.value; render(); break;
      case "pl-sort": S.ui.plSort = el.value; S.focusId = "pl-sort"; render(); break;
      case "pl-avail": if (pl && guard()) { pl.available = el.checked; save("players/" + pl.id); render(); } break;
      case "pl-active": if (pl && adminGuard()) { pl.active = el.checked; save("players/" + pl.id); render(); } break;
      case "pl-bat": if (pl && adminGuard()) { pl.bat = clampInt(el.value, 0, 99, 0); save("players/" + pl.id); render(); } break;
      case "pl-rate": if (pl && adminGuard()) { const q = el.dataset.q; const v = clampInt(el.value, 1, 5, 0); const def = ALG.skillOf({ positions: pl.positions, rate: null, hist: null }, q); pl.posRating = pl.posRating || {}; if (v && v !== def) pl.posRating[q] = v; else delete pl.posRating[q]; save("players/" + pl.id); render(); } break;
      case "pl-bx": if (pl && adminGuard()) { pl.batExp = clampInt(el.value, 0, 5, 0); save("players/" + pl.id); render(); } break;
      case "pl-fx": if (pl && adminGuard()) { pl.fieldExp = clampInt(el.value, 0, 5, 0); save("players/" + pl.id); render(); } break;
      case "pl-max": if (pl && guard()) { pl.maxInnings = clampInt(el.value, 1, 12, 3); save("players/" + pl.id); render(); } break;
      case "pd-after": if (S.ui.pd) S.ui.pd.after = clampInt(el.value, 1, 11, 1); break;
      case "pk-auto": prefs.auto = el.checked; savePrefs(); break;
    }
  });

  // Keep "Other ways to start" open across re-renders (tapping names re-draws the form).
  document.addEventListener("toggle", ev => { if (ev.target && ev.target.id === "ng-more" && S.ui.ng) S.ui.ng.more = ev.target.open; }, true);
  document.addEventListener("submit", ev => {
    ev.preventDefault();
    // Enter (or Done on a tablet keyboard) in the date or team box only closes the keyboard: the lineup is made by its button, after checking who is here.
    if (ev.target.id === "signform") doSignIn(); else if (ev.target.id === "edform") saveEditor(); else if (ev.target.id === "newform") { const a = document.activeElement; if (a && a.blur) a.blur(); }
    else if (ev.target.id === "addform") {
      if (addPlayer(S.ui.np, false)) { S.ui.np = { name: "", sex: "", pos: "" }; S.focusId = "np-name"; render(); }
    } else if (ev.target.id === "qaform") {
      const g = S.games.get(route().id); if (!g || !S.ui.qa) return;
      const id = addPlayer(S.ui.qa, true);
      if (id) { snap(g); g.order.push({ p: id, pos: fit([], g.innings) }); touch(g); S.ui.qa = null; S.focusId = "pn-" + id; render(); }
    }
  });

  document.addEventListener("keydown", ev => {
    // Done on the board's team-name box: close the keyboard and show the name everywhere.
    if (ev.key === "Enter" && ev.target && ev.target.id === "sh-opp") { ev.preventDefault(); ev.target.blur(); render(); return; }
    if (ev.key === "Escape") {
      if (S.ui.rb) { ev.preventDefault(); S.ui.rb = null; S.focusId = "btn-rebuild"; render(); return; }
      if (S.ui.bp) { ev.preventDefault(); S.ui.bp = null; render(); return; }
      if (S.ui.openPl && route().v === "roster") { ev.preventDefault(); const id = S.ui.openPl; S.ui.openPl = null; S.ui.confirm = null; S.focusId = "pl-open-" + id; render(); return; }
      if (S.ui.pd) { ev.preventDefault(); const d = S.ui.pd; S.ui.pd = null; S.focusId = "pn-" + d.pid; render(); return; }
      if (S.ui.pick) { ev.preventDefault(); closePick(); return; }
    }
    const h = ev.target.closest && ev.target.closest("[data-drag]");
    if (h && (ev.key === "ArrowUp" || ev.key === "ArrowDown")) {
      ev.preventDefault();
      const g = S.games.get(route().id); if (!g || !guard()) return;
      const from = +h.dataset.drag; const to = from + (ev.key === "ArrowUp" ? -1 : 1);
      if (to >= 0 && to < g.order.length) moveRow(g, from, to);
    }
  });

  /* Drag: batting order by the number handle (mouse, pen, touch); swap two badges in one inning (mouse, pen) */
  document.addEventListener("pointerdown", ev => {
    S.pointerDown = true;
    if (!S.canWrite) return;
    const spot = route().v === "show" && ev.target.closest && ev.target.closest("[data-fpos], [data-bpid], [data-bench]");
    if (spot && ev.button === 0) { startPinDrag(ev, spot); return; }
    const h = ev.target.closest && ev.target.closest("[data-drag]");
    const cell = !h && ev.target.closest && ev.target.closest(CELL_SEL);
    // Touch drags only on the board's cells: the editor table scrolls sideways on phones.
    if (cell && (ev.pointerType !== "touch" || cell.classList.contains("bcell")) && ev.button === 0) { startCellDrag(ev, cell); return; }
    if (!h || (ev.pointerType === "mouse" && ev.button !== 0)) return;
    const g = S.games.get(route().id); if (!g) return;
    const tr = h.closest("tr"); const rows = Array.from(tr.parentElement.children);
    const from = rows.indexOf(tr); const rects = rows.map(x => x.getBoundingClientRect());
    const startY = ev.clientY; const hgt = rects[from].height + 3;
    let to = from, moved = false;
    S.dragging = true; tr.classList.add("dragging");
    try { h.setPointerCapture(ev.pointerId); } catch (e) { /* capture unsupported */ }
    const onMove = e => {
      const dy = e.clientY - startY; if (Math.abs(dy) > 4) moved = true;
      tr.style.transform = `translateY(${dy}px)`;
      const mid = rects[from].top + rects[from].height / 2 + dy;
      to = 0; rects.forEach((rc, j) => { if (j !== from && mid > rc.top + rc.height / 2) to++; });
      rows.forEach((row, j) => {
        if (j === from) return;
        const shift = (from < to && j > from && j <= to) ? -hgt : (from > to && j >= to && j < from) ? hgt : 0;
        row.style.transform = shift ? `translateY(${shift}px)` : "";
      });
      e.preventDefault();
    };
    const onUp = () => {
      h.removeEventListener("pointermove", onMove); h.removeEventListener("pointerup", onUp); h.removeEventListener("pointercancel", onUp);
      rows.forEach(row => { row.style.transform = ""; }); tr.classList.remove("dragging");
      S.dragging = false; S.pointerDown = false;
      // Find the dragged batter by id, not by row number, in case the lineup refreshed mid-drag.
      const pid = (h.id || "").replace(/^drag-/, ""); const at = g.order.findIndex(e => e.p === pid); const src = at >= 0 ? at : from;
      if (moved && to !== src) moveRow(g, src, Math.min(to, g.order.length - 1)); else if (S.needRender) render();
    };
    h.addEventListener("pointermove", onMove); h.addEventListener("pointerup", onUp); h.addEventListener("pointercancel", onUp);
  }, true);
  const CELL_SEL = ".cell[data-act='pick'], .bcell[data-act='pick']";
  /* Game-day board: move players on the diamond by dragging (or tap one, then tap where they go).
     src/dst are {pid, pos}: a field spot (pos), a player (pid), or the bench (pos "EH"). */
  function boardMove(g, i, src, dst, rest) {
    if (!src || !dst) return "";
    const names = nameMap(g); const n = g.innings; const last = rest ? n - 1 : i;
    const row = pid => g.order.find(e => e.p === pid);
    let a = src.pid ? row(src.pid) : null, b = dst.pid ? row(dst.pid) : null, target = "";
    if (a && b) {
      if (a === b || (src.pos === "EH" && dst.pos === "EH")) return "";
      snap(g);
      for (let k = i; k <= last; k++) { if (a.pos[k] === "OUT" || b.pos[k] === "OUT") continue; const x = a.pos[k]; a.pos[k] = b.pos[k]; b.pos[k] = x; }
      touch(g);
      return `${names.get(a.p)} and ${names.get(b.p)} traded places ${rest ? "from inning " + (i + 1) + " on" : "in inning " + (i + 1)}`;
    }
    if (!a && b) { a = b; target = src.pos; } else target = dst.pos;
    if (!a || !target || target === a.pos[i]) return "";
    snap(g);
    for (let k = i; k <= last; k++) {
      if (a.pos[k] === "OUT") continue;
      const old = a.pos[k];
      const h = target !== "EH" ? g.order.find(e => e !== a && e.pos[k] === target) : null;
      a.pos[k] = target; if (h) h.pos[k] = old;
    }
    touch(g);
    return target === "EH" ? `${names.get(a.p)} sits ${rest ? "from inning " + (i + 1) + " on" : "inning " + (i + 1)}` : `${names.get(a.p)} plays ${target} ${rest ? "from inning " + (i + 1) + " on" : "in inning " + (i + 1)}`;
  }
  const spotOf = el => el.dataset.bench && !el.dataset.bpid ? { pid: "", pos: "EH" } : { pid: el.dataset.pid || el.dataset.bpid || "", pos: el.dataset.fpos || "EH" };
  function boardDrop(src, dst) {
    const g = S.games.get(route().id); if (!g || !guard()) return;
    const i = Math.max(0, Math.min(S.ui.inn, g.innings - 1));
    const msg = boardMove(g, i, src, dst, false); // moves on the board only ever change the inning on screen
    S.ui.dsel = null; if (msg) toast(msg + ". Undo is at the top."); render();
  }
  function startPinDrag(ev, el) {
    const src = spotOf(el); const sx = ev.clientX, sy = ev.clientY; let moved = false, target = null, ghost = null;
    const slop = ev.pointerType === "touch" ? 14 : 8; // a fingertip wobbles during a tap; don't read that as a drag
    const label = (el.querySelector && el.querySelector(".pin-name") ? el.querySelector(".pin-name").textContent : el.textContent).trim();
    const onMove = e => {
      if (!moved && Math.hypot(e.clientX - sx, e.clientY - sy) < slop) return;
      if (!moved) {
        if (!src.pid) return; // an open spot can be tapped, not dragged
        moved = true; S.dragging = true; el.classList.add("lift");
        ghost = document.createElement("div"); ghost.className = "dghost"; ghost.textContent = label; document.body.appendChild(ghost);
      }
      ghost.style.left = e.clientX + "px"; ghost.style.top = e.clientY + "px";
      const hit = document.elementFromPoint(e.clientX, e.clientY);
      const t = hit && hit.closest ? hit.closest("[data-fpos], [data-bpid], [data-bench]") : null;
      const ok = t && t !== el ? t : null;
      if (ok !== target) { if (target) target.classList.remove("drop"); target = ok; if (target) target.classList.add("drop"); }
      e.preventDefault();
    };
    const onUp = () => {
      document.removeEventListener("pointermove", onMove, true); document.removeEventListener("pointerup", onUp, true); document.removeEventListener("pointercancel", onUp, true);
      S.dragging = false; S.pointerDown = false;
      if (ghost) ghost.remove(); el.classList.remove("lift"); if (target) target.classList.remove("drop");
      if (moved) { S.suppressClick = true; setTimeout(() => { S.suppressClick = false; }, 0); if (target) boardDrop(src, spotOf(target)); else render(); return; }
      // Tap: first tap picks a player or an open spot, second tap says where they go.
      const cur = S.ui.dsel;
      if (!cur) { if (src.pid || src.pos !== "EH") { S.ui.dsel = src; render(); } return; }
      if ((cur.pid && cur.pid === src.pid) || (!cur.pid && !src.pid && cur.pos === src.pos)) { S.ui.dsel = null; render(); return; }
      boardDrop(cur, src);
    };
    document.addEventListener("pointermove", onMove, true); document.addEventListener("pointerup", onUp, true); document.addEventListener("pointercancel", onUp, true);
  }
  function startCellDrag(ev, cell) {
    const g = S.games.get(route().id); if (!g) return;
    const i = +cell.dataset.i; const sx = ev.clientX, sy = ev.clientY; let moved = false, target = null;
    const slop = ev.pointerType === "touch" ? 14 : 6;
    const onMove = e => {
      if (!moved && Math.hypot(e.clientX - sx, e.clientY - sy) < slop) return;
      if (!moved) { moved = true; S.dragging = true; cell.classList.add("lift"); }
      const el = document.elementFromPoint(e.clientX, e.clientY);
      const c = el && el.closest && el.closest(CELL_SEL);
      if (e.cancelable) e.preventDefault();
      const ok = c && c !== cell && +c.dataset.i === i ? c : null;
      if (ok !== target) { if (target) target.classList.remove("drop"); target = ok; if (target) target.classList.add("drop"); }
    };
    const onUp = () => {
      document.removeEventListener("pointermove", onMove, true); document.removeEventListener("pointerup", onUp, true); document.removeEventListener("pointercancel", onUp, true);
      if (!moved) return;
      S.suppressClick = true; setTimeout(() => { S.suppressClick = false; }, 0);
      cell.classList.remove("lift"); if (target) target.classList.remove("drop");
      S.dragging = false; S.pointerDown = false;
      if (target) {
        const a = g.order.findIndex(e => e.p === cell.dataset.pid), b = g.order.findIndex(e => e.p === target.dataset.pid);
        if (a >= 0 && b >= 0) {
          snap(g);
          const pa = g.order[a].pos[i]; g.order[a].pos[i] = g.order[b].pos[i]; g.order[b].pos[i] = pa;
          touch(g); S.ui.inn = i; toast(`Swapped in inning ${i + 1}`);
        }
      }
      render();
    };
    document.addEventListener("pointermove", onMove, true); document.addEventListener("pointerup", onUp, true); document.addEventListener("pointercancel", onUp, true);
  }
  // Safety net: once every drag handler has had its turn, a drag still marked as running is stuck (its finger-up was lost),
  // and a stuck drag would block every redraw. Clear it so the board keeps answering taps.
  const endPointer = () => { S.pointerDown = false; flushDeferred(); setTimeout(() => { if (S.dragging && !S.pointerDown) { S.dragging = false; document.querySelectorAll(".lift, .drop, tr.dragging").forEach(x => x.classList.remove("lift", "drop", "dragging")); render(); } }, 60); };
  document.addEventListener("pointerup", endPointer, true);
  document.addEventListener("pointercancel", endPointer, true);
  document.addEventListener("focusout", flushDeferred);

  window.addEventListener("hashchange", () => {
    if (staleKeyLink()) return;
    S.ui.pick = null; S.ui.confirm = null; S.ui.copyText = null; S.ui.newOpen = false; S.ui.rb = null; S.ui.pd = null; S.ui.qa = null; S.ui.bp = null; S.ui.openPl = null;
    render(); window.scrollTo(0, 0);
  });

  let toastT = 0;
  function undoToast(msg, fn, ms) {
    const el = document.getElementById("toast"); el.textContent = "";
    const sp = document.createElement("span"); sp.textContent = msg;
    const b = document.createElement("button"); b.type = "button"; b.className = "t-undo"; b.id = "t-undo"; b.textContent = "Undo";
    b.addEventListener("click", () => { el.classList.remove("on", "act"); fn(); }, { once: true });
    el.append(sp, b); el.classList.add("on", "act"); clearTimeout(toastT); toastT = setTimeout(() => el.classList.remove("on", "act"), ms || 6000);
  }
  function toast(msg) { const el = document.getElementById("toast"); el.classList.remove("act"); el.textContent = msg; el.classList.add("on"); clearTimeout(toastT); toastT = setTimeout(() => el.classList.remove("on"), 3000); }

  boot();
})();
