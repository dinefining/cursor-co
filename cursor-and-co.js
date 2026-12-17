/* Cursor & Co. · A Maybe Machine by Ravi Popat
   A line of tiny ink people follows your visitors' cursor (or finger) round your site.
   Paste this before </body>, then call CursorAndCo.start({ ...settings }). It draws on a see-through layer
   that never takes a click. CursorAndCo.set({...}) changes settings live; CursorAndCo.stop() takes it away. */
(function cursorAndCo() {
'use strict';
// Only ever one line on a page. If this script runs again (the snippet pasted in two places, or a site that runs its
// scripts again on every page change), the second copy steps aside: CursorAndCo.start() then reaches the line already
// there, which just takes the new settings and keeps walking.
if (window.CursorAndCo && window.CursorAndCo.start) return;
// Each person is a tiny 3D rig (hips, knees, ankles, shoulders, elbows) seen from a slightly raised camera,
// so they walk correctly in any direction. Everything is inked with one hand-drawn pen: pressure, tremor, overshoot.
const DEFAULTS = {
  people: 7, first: 0, line: null, size: 1.2, gap: 19, speed: 1, dog: 1, cat: 1, balloon: 1, // the line; first: who's at the front (0–11); line: your own people, front first; dog, cat, balloon: how many (0–3)
  ink: '#1a1817', paper: '#ffffff', texture: .6, opacity: 1, // the look; paper fills the white coats and faces
  chatter: 1, birds: true, wind: true, offLead: true, // life: 0 = silent, 1 = now and then, 2 = chatty, 3 = talkative
  wander: 0, poke: true, // seconds of a still cursor before they wander off on their own (0 = they wait); click someone and they jump
  fadeOverFields: true, fadeOver: '', // fade out over text fields, and over anything matching this selector
  devices: 'all', reducedMotion: true, layer: 'top', // 'all' | 'mouse' | 'touch'; sit out when the visitor asks for less motion; 'top' | 'behind'
  toggle: 'bottom-right', // a small switch so a visitor can send them home: 'bottom-right' | 'bottom-left' | 'top-right' | 'top-left' | 'none'
};
const FIELDS = 'textarea, select, [contenteditable=""], [contenteditable="true"], input:not([type=range]):not([type=checkbox]):not([type=radio]):not([type=color]):not([type=button]):not([type=submit])';
let O = Object.assign({}, DEFAULTS), cv = null, ctx = null, running = false, raf = 0, ptrPx = null, ptrT = 0, faded = false;
let INK = '#1a1817', PAPER = '#ffffff';
const FONT = 'ui-monospace, "SF Mono", Menlo, Consolas, monospace';
let INK_ = INK;
const LW = 1.05, VY = .62, STRIDE = 28, TOP = 40; // TOP: nobody's feet go higher up the screen than this
let GAP = 19, SPEED = 44;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const rnd = (a, b) => a + Math.random() * (b - a);
const pickM = a => a[Math.floor(Math.random() * a.length)];
const wrap = a => Math.atan2(Math.sin(a), Math.cos(a));
let W, H, dpr, U = 1, Wu, Hu, dry, dryAt = [0, 0];

// ---------- pen ----------
const seeded = a => () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
let R = seeded(1);
const pen = s => { R = seeded(s); };
const pick = a => a[Math.floor(R() * a.length)];
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
const mid = (a, b) => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
const jit = (pts, a) => pts.map(([x, y]) => [x + (R() - .5) * 2 * a, y + (R() - .5) * 2 * a]);
const ring = (cx, cy, rx, ry, n = 12) => Array.from({ length: n }, (_, i) => { const a = i / n * Math.PI * 2; return [cx + Math.cos(a) * rx, cy + Math.sin(a) * ry]; });

function bez(a, c, b, out) {
  const n = Math.max(2, Math.ceil((dist(a, c) + dist(c, b)) / 1.1));
  for (let i = 1; i <= n; i++) { const t = i / n, u = 1 - t; out.push([u * u * a[0] + 2 * u * t * c[0] + t * t * b[0], u * u * a[1] + 2 * u * t * c[1] + t * t * b[1]]); }
}
function path(pts, closed) { // smooth curve through midpoints, sampled about every unit
  const n = pts.length, out = [];
  if (closed) { let s = mid(pts[n - 1], pts[0]); out.push(s); for (let i = 0; i < n; i++) { const e = mid(pts[i], pts[(i + 1) % n]); bez(s, pts[i], e, out); s = e; } }
  else if (n === 2) { const k = Math.max(1, Math.ceil(dist(pts[0], pts[1]) / 1.1)); for (let i = 0; i <= k; i++) out.push([pts[0][0] + (pts[1][0] - pts[0][0]) * i / k, pts[0][1] + (pts[1][1] - pts[0][1]) * i / k]); }
  else { out.push(pts[0]); let s = pts[0]; for (let i = 1; i < n - 1; i++) { const e = i === n - 2 ? pts[n - 1] : mid(pts[i], pts[i + 1]); bez(s, pts[i], e, out); s = e; } }
  return out;
}
// One pen stroke: it swells and thins with pressure and wanders a little. A closed loop starts anywhere and runs on
// past its start, but its wobble goes round the loop a whole number of times, so the overlap lies exactly on top of
// where it began: the outline never forks or splits, and the pen only lifts away by thinning out.
// prof(u), u from 0 to 1 along the stroke: an optional width profile (the wind's strokes swell in the middle).
let RIM = 0; // while it's set, everything draws in paper and this much wider: a silhouette's paper edge, laid down first
function stroke(P, w, closed, steady, prof) {
  w += RIM; // steady: a calm line that never thins to nothing, for seams
  let Q = P, Lp = 0;
  if (closed) {
    const n = P.length - 1, k = Math.floor(R() * n), rot = P.slice(k, n).concat(P.slice(0, k + 1));
    const ov = Math.max(2, Math.round(n * (.05 + R() * .08)));
    Q = rot.concat(rot.slice(1, ov + 1));
    for (let i = 1; i < rot.length; i++) Lp += dist(rot[i], rot[i - 1]);
  }
  const m = Q.length; if (m < 2) return;
  const s = [0]; for (let i = 1; i < m; i++) s.push(s[i - 1] + dist(Q[i], Q[i - 1]));
  const S = s[m - 1] || 1, f1 = R() * 9, f2 = R() * 9, f3 = R() * 9, amp = steady ? .05 : .16 + R() * .1;
  // the wobble's wavelengths (as before: 2π × 6.5, 2.3 and 8 units), nudged on a loop so each fits round it a whole number of times
  // a loop shorter than the wave gets no wave round it at all, as before; a longer one fits a whole number of them
  const TAU = 2 * Math.PI, fit = l => !Lp ? l : Math.round(Lp / l) ? Lp / Math.round(Lp / l) : Infinity, l1 = fit(TAU * 6.5), l2 = fit(TAU * 2.3), l3 = fit(TAU * 8);
  const Lf = [], Rt = [];
  for (let i = 0; i < m; i++) {
    const a = Q[Math.max(0, i - 1)], b = Q[Math.min(m - 1, i + 1)];
    let nx = a[1] - b[1], ny = b[0] - a[0]; const nl = Math.hypot(nx, ny) || 1; nx /= nl; ny /= nl;
    const off = amp * (Math.sin(TAU * s[i] / l1 + f1) * .7 + Math.sin(TAU * s[i] / l2 + f2) * .3);
    let taper;
    if (steady) taper = 1;
    else if (Lp) taper = s[i] <= Lp ? 1 : .28 + .72 * (1 - Math.min(1, (s[i] - Lp) / (S - Lp || 1))); // full all the way round, thinning only on the way off, on top of the line
    else { const e = Math.min(s[i], S - s[i]); taper = .28 + .72 * Math.min(1, e / Math.min(3.2, S * .3)); }
    const pr = prof ? prof(s[i] / S) : 1;
    const hw = w * LW * .5 * taper * pr * (steady ? .92 + .1 * Math.sin(TAU * s[i] / l3 + f3) : .8 + .32 * Math.sin(TAU * s[i] / l3 + f3)); // steady: 82–102% of its width, no more
    const x = Q[i][0] + nx * off, y = Q[i][1] + ny * off;
    Lf.push([x + nx * hw, y + ny * hw]); Rt.push([x - nx * hw, y - ny * hw]);
  }
  ctx.beginPath(); ctx.moveTo(...Lf[0]);
  for (const p of Lf) ctx.lineTo(...p);
  for (let i = m - 1; i >= 0; i--) ctx.lineTo(...Rt[i]);
  ctx.closePath();
  if (RIM) ctx.fillStyle = PAPER;
  else if (INK_ === INK && dry) { dry.setTransform(ctx.getTransform().invertSelf().translateSelf(...dryAt)); ctx.fillStyle = dry; } else ctx.fillStyle = INK_; // dry ink, pinned to the screen's pixels
  ctx.fill();
}
// Stripes and hatching sit on one grid per figure, not per shape, so a sleeve's stripes carry straight on from the body's
const nth = i => { const v = Math.sin(i * 12.9898) * 43758.5453; return v - Math.floor(v); }; // a fixed little wobble for line i
function texture(kind, P) {
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (const [x, y] of P) { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  if (kind === 'stripe') for (let i = Math.floor((y0 - .6) / 3.1); i * 3.1 < y1; i++) { const y = i * 3.1 + .6 + (nth(i) - .5) * .5; stroke(path([[x0 - 1, y + (nth(i + 99) - .5) * .6], [x1 + 1, y + (nth(i + 7) - .5) * .6]], false), .55, false); }
  if (kind === 'hatch') for (let i = Math.floor((x0 - (y1 + 1)) / 2.3) - 1; i * 2.3 + (y0 - 1) < x1 + 2; i++) { const b = i * 2.3 + (nth(i) - .5) * .4; stroke(path([[b + (y1 + 1), y1 + 1], [b + (y0 - 1), y0 - 1]], false), .42, false); } // lines x - y = b: the same 45° grid everywhere
  if (kind === 'dot') for (let y = y0 + 1.5, r = 0; y < y1; y += 2.8, r++) for (let x = x0 + 1 + (r & 1) * 1.4; x < x1; x += 2.8) dot(x + (R() - .5) * .5, y + (R() - .5) * .5, .5);
}
function fill(P, kind) {
  ctx.beginPath(); ctx.moveTo(...P[0]); for (const p of P) ctx.lineTo(...p); ctx.closePath();
  ctx.fillStyle = kind === 'k' && !RIM ? INK : PAPER; ctx.fill();
  if (kind !== 'k' && kind !== 'w' && !RIM) { ctx.save(); ctx.clip(); texture(kind, P); ctx.restore(); }
}
function shape(pts, kind = 'w', w = 1, a = .12, halo) { // halo: a paper edge so black on black still reads
  const P = path(jit(pts, a), true);
  if (halo) { const c = INK_; INK_ = PAPER; stroke(P, 1.5, true, true); INK_ = c; } // the paper edge goes underneath, so it never eats into the shape: thin and even, just enough to read
  fill(P, kind);
  stroke(P, w, true);
}
function line(pts, w = 1, a = .08) { stroke(path(jit(pts, a), false), w, false); }
function dot(x, y, r) { r += RIM / 2; ctx.beginPath(); ctx.ellipse(x, y, r * (.85 + R() * .3), r * (.85 + R() * .3), R() * 3, 0, 7); ctx.fillStyle = RIM ? PAPER : INK_; ctx.fill(); }
function hull(pts) {
  pts = pts.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cr = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]), lo = [], up = [];
  for (const p of pts) { while (lo.length > 1 && cr(lo[lo.length - 2], lo[lo.length - 1], p) <= 0) lo.pop(); lo.push(p); }
  for (let i = pts.length - 1; i >= 0; i--) { const p = pts[i]; while (up.length > 1 && cr(up[up.length - 2], up[up.length - 1], p) <= 0) up.pop(); up.push(p); }
  lo.pop(); up.pop(); return lo.concat(up);
}
function unit(a, b) { const dx = b[0] - a[0], dy = b[1] - a[1], l = Math.hypot(dx, dy); return l < 1e-3 ? [0, 1] : [dx / l, dy / l]; }
function limbPts(a, b, c, w1, w2) { // the outline of a bendable sausage: hip-knee-ankle or shoulder-elbow-hand
  const d1 = unit(a, b), d2 = unit(b, c), n1 = [-d1[1], d1[0]], n2 = [-d2[1], d2[0]];
  let nk = [n1[0] + n2[0], n1[1] + n2[1]]; const l = Math.hypot(...nk) || 1; nk = [nk[0] / l, nk[1] / l];
  const wk = (w1 + w2) / 4, h1 = w1 / 2, h2 = w2 / 2;
  return [[a[0] + n1[0] * h1, a[1] + n1[1] * h1], [b[0] + nk[0] * wk, b[1] + nk[1] * wk], [c[0] + n2[0] * h2, c[1] + n2[1] * h2], [c[0] + d2[0] * h2, c[1] + d2[1] * h2],
    [c[0] - n2[0] * h2, c[1] - n2[1] * h2], [b[0] - nk[0] * wk, b[1] - nk[1] * wk], [a[0] - n1[0] * h1, a[1] - n1[1] * h1], [a[0] - d1[0] * h1 * .6, a[1] - d1[1] * h1 * .6]];
}
function limb(a, b, c, w1, w2, kind, sep) { shape(limbPts(a, b, c, w1, w2), kind, .9, .05, sep && kind === 'k'); }
// one silhouette from several pieces: every outline goes down first, then every fill on top, so the seams inside vanish
function edge(P, w, halo) {
  if (halo) { const c = INK_; INK_ = PAPER; stroke(P, 2.6 + w, true); INK_ = c; }
  stroke(P, w * 1.7, true); // wider, because the fill will cover its inner half
}
function handText(str, x, y, size, light) { // light: written in paper instead, over a dark page
  ctx.font = `600 ${size}px ${FONT}`; ctx.fillStyle = INK; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  let cx = x - ctx.measureText(str).width / 2;
  const g = [];
  for (const ch of str) { const cw = ctx.measureText(ch).width; g.push([ch, cx + cw / 2, y + (R() - .5) * .5, (R() - .5) * .14]); cx += cw; }
  ctx.strokeStyle = PAPER; ctx.lineWidth = 2 * EDGE + .1; ctx.lineJoin = 'round'; // the same fine paper edge as the figures
  if (light) ctx.fillStyle = PAPER;
  for (const pass of light ? ['fillText'] : ['strokeText', 'fillText']) for (const [ch, gx, gy, r] of g) {
    ctx.save(); ctx.translate(gx, gy); ctx.rotate(r);
    if (pass === 'fillText' && dry && !light) { ctx.globalAlpha = .55; ctx.fillStyle = INK; ctx.fillText(ch, 0, 0); ctx.globalAlpha = 1; dry.setTransform(ctx.getTransform().invertSelf().translateSelf(...dryAt)); ctx.fillStyle = dry; } // dry ink over a softer solid one: a little of the paper's tooth, not much
    ctx[pass](ch, 0, 0); ctx.restore();
  }
}

// ---------- rig ----------
// Ground axes: x to the right, z towards the viewer (drawn squashed by VY). F = forward, Lat = the person's right.
let C = 1, S = 0;
const P3 = (F, Lat, y) => [F * C - Lat * S, y + (F * S + Lat * C) * VY];
const A = .42;
function ellipsoid(cF, cL, cy, a, b, c, keep) { // the outline of a soft 3D lump, seen from this angle
  const pts = [];
  for (let i = 0; i < 14; i++) for (let j = 0; j < 7; j++) {
    const u = i / 14 * Math.PI * 2, v = j / 7 * Math.PI, F = cF + a * Math.cos(u), L = cL + b * Math.sin(u) * Math.cos(v), y = cy + c * Math.sin(u) * Math.sin(v);
    if (!keep || keep(F, L, y)) pts.push(P3(F, L, y));
  }
  return hull(pts);
}
// a walk is a stride angle, a knee lift, a step length, a bounce, an arm swing and a lean
const WALKS = {
  steady:  { A: .42, kn: 1,    stride: 28, bob: 0,   arm: 1,    lean: .07 },
  brisk:   { A: .47, kn: 1.05, stride: 32, bob: 0,   arm: 1.15, lean: .09 },
  shuffle: { A: .32, kn: .7,   stride: 22, bob: 0,   arm: .55,  lean: .04 },
  stroll:  { A: .4,  kn: .9,   stride: 30, bob: .35, arm: .8,   lean: .02 },
  bouncy:  { A: .46, kn: 1.15, stride: 23, bob: .9,  arm: 1.1,  lean: .05 },
};
function gait(p, wk, g = WALKS.steady) { // thigh angle, knee bend, foot planted?
  const A = g.A; let th, kn;
  // A planted foot moves back at exactly the walking speed, so it never skates. The swing leaves and lands at that
  // same speed (a smooth curve with a little follow-through behind and a reach in front), so nothing ever jerks.
  if (p < .5) { const t = p / .5; th = A * (1 - 2 * t); kn = .12 * Math.sin(Math.PI * t) ** 2; }
  else { const q = (p - .5) / .5, q2 = q * q, q3 = q2 * q, v = -2 * A; th = -A * (2 * q3 - 3 * q2 + 1) + v * (q3 - 2 * q2 + q) + A * (3 * q2 - 2 * q3) + v * (q3 - q2); kn = .85 * Math.sin(Math.PI * q) ** 2; } // the knee bends most as the leg passes under you, so the foot clears the ground without kicking up behind
  return [th * wk, kn * wk * g.kn, p < .5];
}

const SPEC = ['kid', 'h', 'w', 'hair', 'hat', 'hatFill', 'coat', 'long', 'trousers', 'bag', 'walk', 'grump', 'phone'];
function makePerson(id, kid, spec) { // dice for everything, unless a spec says otherwise
  pen(id * 7331 + 17);
  const coat = pick(['w', 'w', 'k', 'k', 'stripe', 'hatch']);
  const m = {
    id, kid: !!kid, h: .94 + R() * .12, w: .9 + R() * .25, coat, long: R() < .3,
    trousers: coat === 'k' ? pick(['w', 'k']) : pick(['k', 'k', 'w']),
    hair: pick(['short', 'short', 'long', 'bun', 'bald']), phone: !kid && R() < .4, grump: R() < .3, balloon: !!kid, phase: R() * 3,
    hat: R() < .38 ? pick(kid ? ['beanie'] : ['beanie', 'cap', 'bowler']) : null, hatFill: pick(['k', 'stripe']),
    bag: !kid && R() < .4 ? pick(['back', 'tote']) : null, cool: 0, shove: 0, kind: 'person',
    x: 0, y: 0, vx: 0, vz: 0, psi: 0, tpsi: 0, psiH: 0, look: 0, ph: R(), wk: 0, z: 0, jv: 0, act: null, next: rnd(2, 6), say: null, top: -50,
  };
  if (m.hat === 'bowler' && m.hair !== 'bald') m.hair = 'short';
  m.walk = kid ? 'bouncy' : pick(['steady', 'steady', 'brisk', 'brisk', 'shuffle', 'stroll']);
  if (spec) for (const k of SPEC) if (spec[k] !== undefined) m[k] = spec[k] === '' ? null : spec[k];
  m.kid = !!m.kid; m.with = spec && spec.with || ''; m.gt = WALKS[m.walk] || WALKS.steady;
  Object.assign(m, { hold: 0, still: 0, dip: 0, dipV: 0, gaze: null, swayF: (kid ? 1.1 : .65) + R() * .45, hatOff: false, chase: null });
  return m;
}

function drawPerson(m) { // over a dark part of the page, a paper edge first: the whole figure in paper, a touch wider, with the same pen
  if (m.rim > .03) { RIM = EDGE * m.rim; inkPerson(m); RIM = 0; }
  inkPerson(m);
}
function inkPerson(m) {
  const sc = m.kid ? .76 * m.h : m.h, w = m.w, act = m.act && m.act.kind, wk = m.wk;
  pen(m.id * 977 + Math.floor(time * 7 + m.phase * 3));
  m.bxy = null;
  ctx.save(); ctx.translate(m.x, m.y);
  shadow(7.5 * sc * (m.wide || 1) * (1 - Math.min(.5, m.z / 40)));
  ctx.translate(0, -m.z);
  const wl = wind(m.x), hat = m.hatOff ? null : m.hat;
  ctx.rotate(-wl * .05); // a gust: lean into it
  ctx.scale(1 + m.dip * .05, 1 - m.dip * .1); // squash down to get going, stretch a touch on the way up
  C = Math.cos(m.psi); S = Math.sin(m.psi);
  // standing a while, nobody stands still: the weight drifts onto one foot, lingers, and drifts across to the other
  const rest = clamp((m.still - .4) / 1.2, 0, 1) * (1 - wk) * (act === 'tap' ? 0 : 1);
  const ss = (a, b, x) => { const u = clamp((x - a) / (b - a), 0, 1); return u * u * (3 - 2 * u); };
  const su = act === 'stoop' ? m.act.t / m.act.dur : 0, cr = act === 'stoop' ? ss(0, .42, su) * (1 - ss(.62, 1, su)) : 0, bend = 1 * cr; // bending for something on the ground: eases down, a beat at the bottom, eases up
  const shift = (1 - cr) * rest * Math.tanh(Math.sin(time * m.swayF + m.phase * 2.1) * 2.2) / Math.tanh(2.2), hs = shift * 1.1 * sc;

  // legs: the planted foot sets the height of the hips, so the body rises and falls on its own
  const T = 8.4 * sc, SH = 8.2 * sc, lat = 2.1 * sc * Math.min(1.1, w);
  const leg = side => {
    const p = side > 0 ? m.ph : (m.ph + .5) % 1;
    let [th, kn, stance] = gait(p, wk, m.gt);
    if (act === 'tap' && side > 0 && (Math.floor(time * 5) & 1)) { th = .12; kn = .34; stance = false; }
    const easy = Math.max(0, -side * shift); // the leg with no weight on it bends at the knee, heel up
    if (rest > .3) { stance = true; kn += .32 * easy; th += .15 * easy; }
    if (cr) { stance = true; th += (side > 0 ? .72 : .82) * cr; kn += (side > 0 ? 1.35 : 1.55) * cr; } // knees give a little as the back bends
    const kF = Math.sin(th) * T, kY = Math.cos(th) * T;
    return { side, p, th, kF, kY, aF: kF + Math.sin(th - kn) * SH, aY: kY + Math.cos(th - kn) * SH, stance, kn };
  };
  const L = [leg(1), leg(-1)], st = L.filter(l => l.stance);
  // The planted leg sets the hips, but only half of its vault shows: the foot rolls heel-to-toe to take up the rest
  const plant = st.length ? Math.max(...st.map(l => l.aY)) : Math.max(L[0].aY, L[1].aY), stand = T + SH;
  const hipY = -1 - (plant + (stand - plant) * .5 * (1 - cr)) - m.gt.bob * Math.sin(m.ph * Math.PI * 2) ** 2 * wk;
  const lean = m.gt.lean * wk + Math.tan(bend), up = y => lean * (hipY - y);
  const br = (Math.floor(time * 1.4 + m.phase) & 1) * .3;
  const sy = hipY - 15 * sc * Math.cos(bend) - br, hem = m.long ? hipY + 8.5 * sc : hipY + 2.8 * sc;

  const drawLeg = l => {
    const Lt = l.side * lat;
    const hip = P3(0, Lt + hs, hipY), kn = P3(l.kF, Lt * 1.03 + hs * .5, hipY + l.kY), an = P3(l.aF, Lt * 1.05, hipY + l.aY);
    limb(hip, kn, an, 3.5 * sc, 3 * sc, m.trousers);
    const toe = l.stance ? 0 : .9 * Math.min(1, l.kn);
    // a planted foot whose ankle sits above the ground rolls: on its heel in front of you, up on its toes behind
    const gap = l.stance ? Math.max(0, -1 - (hipY + l.aY)) : 0, roll = f => l.th < 0 ? -gap * (3.9 - f) / 3.9 : -Math.min(1.4, gap * (f + 1.3) / 1.3);
    const box = [];
    for (const f of [-1.3, 1.6, 3.9]) for (const lt of [-1.2, 1.2]) for (const yy of [-1, 1]) // a shoe: a heel, a flatter toe that sticks out in front
      box.push(P3(l.aF + f * sc, Lt * 1.05 + lt * (f > 3 ? .85 : 1) * sc, -1 - gap + (yy < 0 && f > 3 ? -.45 : yy) * sc + (f > 0 ? toe * f / 3.9 : 0) + (l.stance ? gap + roll(f) : hipY + l.aY + 1 + gap)));
    shape(hull(box), 'k', .9, .05);
  };
  const legDepth = l => l.side * lat * C + l.aF * S;
  L.slice().sort((a, b) => legDepth(a) - legDepth(b)).forEach(drawLeg);
  { const o = P3(0, hs, 0); ctx.translate(o[0], o[1]); ctx.translate(0, hipY); ctx.rotate(-o[0] * .025); ctx.translate(0, -hipY); } // the body rides over the standing leg, shoulders tipping the other way

  // arms swing against the legs, elbows bend more on the way forward
  const sw = 4.7 * sc * w, Rh = m.kid ? 5.1 : 5.4, headTop = sy - .8 - 2 * Rh;
  const arm = side => {
    const l = side > 0 ? L[0] : L[1]; // the arm swings back as its own leg swings forward
    // a pendulum, not a copy of the leg: fully back as its own heel lands, a beat behind it, swinging evenly both ways
    const a = (-1.3 * m.gt.arm * m.gt.A * wk * Math.cos(2 * Math.PI * (l.p - .04)) + .05) * (1 - cr) + .5 * cr, b = .2 + .6 * Math.log(1 + Math.exp(a * 8)) / 8, UA = 6.8 * sc, FA = 6.2 * sc;
    const sh = [up(sy + 1.7) + a * .9 * sc, side * sw * .9, sy + 1.7]; // the shoulder goes forward with its arm: the chest turns against the hips
    let el = [sh[0] + Math.sin(a) * UA, side * (sw * .9 + .4), sh[2] + Math.cos(a) * UA];
    let hd = [el[0] + Math.sin(a + b) * FA, side * (sw * .9 + .6), el[2] + Math.cos(a + b) * FA];
    const t = m.act ? m.act.t : 0;
    if (act === 'startle') { el = [.5, side * (sw + 2.2), sy + .5]; hd = [1, side * (sw + 3), sy - 6]; }
    else if (act === 'stoop' && side > 0) { // the arm hangs and reaches on down to it
      const r = m.act.reach, F = sh[0] + 1 + (r - sh[0] - 1) * cr, Y = (sy + 14) * (1 - cr) - 6.6 * cr;
      hd = [F, side * sw * (.9 - .35 * cr), Y]; el = [(sh[0] + F) / 2 + .8, side * (sw + .5), (sh[2] + Y) / 2];
    }
    else if (act === 'donhat' && side > 0) { const u = Math.min(1, t / (m.act.dur * .75)), e = u * u * (3 - 2 * u); hd = [up(sy) * (1 - e) + (up(sy - 1 - Rh) + .6) * e + 3 * (1 - e), side * (sw * .5 * (1 - e) + .3), (sy + 7) * (1 - e) + (sy - .8 - Rh - Rh * .55) * e]; el = [1.5, side * (sw + 1.2), (sy + 6) * (1 - e) + (sy + 1) * e]; } // up and onto the head
    else if (act === 'blow' && t < 3) { el = [2.4, side * (sw + .6), sy + 5]; hd = [up(sy) + Rh + .4, side * .5, sy - .8 - Rh + 3]; } // both hands at the mouth
    else if (act === 'blow' && t < 3.9) { el = [1.6, side * (sw + .5), sy + 7]; hd = [Rh * .9, side * .6, sy + 4.5 + Math.sin(t * 30 + side) * .5]; } // tying the knot
    else if (act === 'blow' && side > 0) { el = [3.6, side * sw * .85, sy + 4.5]; hd = [7.8, side * sw * .5, sy + 3]; } // here you are
    else if (act === 'reach' && side > 0) { el = [3.2, side * sw, sy + 4]; hd = [6.8, side * sw * .5, sy + 2]; }
    else if ((act === 'whistle' || act === 'yawn') && side > 0) { el = [2.4, side * (sw + .6), sy + 5]; hd = [up(sy) + Rh + .6, side * .5, sy - .8 - Rh + 2.8]; }
    else if (act === 'phone' && side > 0) { el = [1.5, side * (sw + .4), sy + 8]; hd = [Rh + 1.2, side * 1.4, sy + 3]; }
    else if (act === 'watch' && side < 0) { el = [2.2, side * (sw + .6), sy + 7.5]; hd = [4.4, side * .6, sy + 6]; }
    else if (m.swap && !act) { // passing the lead from one hand to the other: both hands meet in front, at the waist
      const u = Math.sin(Math.PI * clamp(m.swap.t / SWAP, 0, 1)), mix = (p, q) => p.map((v, i) => v + (q[i] - v) * u);
      el = mix(el, [1.9, side * (sw + .5), sy + 7]); hd = mix(hd, [3.6, side * .7, sy + 10.5]);
    }
    else if (m.balloon && side > 0 && !act) { el = [1, side * (sw + 1), sy + 6.5]; hd = [2.4, side * (sw + 1.6), sy + 9]; }
    else if (m.pockets && !act && !m.swap && !(side === (m.lh || 1) && m.dog) && !(side > 0 && m.balloon) && !(side < 0 && m.bag === 'tote')) { // hands in pockets: elbows out a touch, no swing
      el = [-.4, side * (sw + .9), sy + 6.6]; hd = [1, side * sw * .78, hipY + 1.4]; return { side, sh, el, hd, pocket: true, d: (sh[0] + hd[0]) / 2 * S + side * sw * C };
    }
    if (m.bag === 'tote' && side < 0) { el[1] += side * 1.2; hd[1] += side * 1.6; } // the arm hangs outside the tote, never between it and the body
    return { side, sh, el, hd, d: (sh[0] + hd[0]) / 2 * S + side * sw * C };
  };
  const AR = [arm(1), arm(-1)];
  let coatPts = null; // set once the coat is down: arms drawn after it are in front of it
  const drawArm = a => {
    const hp = P3(...a.hd), s0 = P3(...a.sh);
    let toteH = null, toteBag = null;
    if (m.bag === 'tote' && a.side < 0) { // a canvas tote on the left shoulder, always: a big square bag flat against the hip, its handles looped over the top of the shoulder
      const Lt = a.side * (sw * .95), f0 = up(hipY) * .5 + .4, top = hipY - 6.4 * sc, bot = hipY + 5.4 * sc, sway = Math.sin(m.ph * Math.PI * 2) * .5 * wk, hw = 3.9 * sc;
      const edge = (p0, p1, n) => Array.from({ length: n }, (_, i) => p0.map((v, k) => v + (p1[k] - v) * i / n)); // straight sides with crisp corners
      const C4 = [[f0 - hw + sway, Lt, top], [f0 + hw + sway, Lt, top], [f0 + hw * 1.06 + sway * 1.6, Lt, bot], [f0 - hw * 1.06 + sway * 1.6, Lt, bot]];
      const pts = []; for (let i = 0; i < 4; i++) { const p0 = C4[i], p1 = C4[(i + 1) % 4]; for (const q of [p0, ...edge(p0, p1, 6).slice(1), p1.map((v, k) => v + (p0[k] - v) * .04)]) pts.push(P3(...q)); }
      toteBag = () => shape(pts, m.coat === 'k' ? 'w' : 'k', .85, .02);
      if (coatPts) toteBag(); // on our side of the body: the bag first, the arm hangs over it
      // one handle from the front of the bag and one from the back, up the arm, and over the shoulder where they meet
      const sx = a.sh[0], sl = a.sh[1] * 1.02, sz = a.sh[2], mid = (top + sz) / 2;
      toteH = [[P3(f0 + 1.8 * sc + sway, Lt, top + .1), P3((f0 + sx) / 2 + 1.6 * sc, (Lt + sl) / 2, mid), P3(sx + 1.5 * sc, sl, sz - .6), P3(sx + .6, sl, sz - 2.1), P3(sx - .6, sl, sz - 2.1), P3(sx - 1.5 * sc, sl, sz - .6), P3((f0 + sx) / 2 - 1.6 * sc, (Lt + sl) / 2, mid), P3(f0 - 1.8 * sc + sway, Lt, top + .1)]];
    }
    { // The sleeve is the same coat, so it has no line where it meets the shoulder: its outline is rubbed out round the joint,
      // but only inside the coat. Where the arm stands proud of the body its edge stays, so it never looks cut off.
      // An arm behind the body needs none of this: the coat covers its joint.
      const P = path(jit(limbPts(s0, P3(...a.el), hp, 3.2 * sc, 2.7 * sc), .025), true), dark = m.coat === 'k'; // a steadier, finer line than the coat's
      if (!coatPts) { fill(P, m.coat); stroke(P, .9, true); } // behind the body: a plain arm, the coat goes over its joint
      else { // in front: one outline round arm and body together, and a fine line for the sleeve where it lies on the coat
        const poly = pts => pts.forEach((q, i) => i ? ctx.lineTo(...q) : ctx.moveTo(...q));
        const cx = coatPts.reduce((t, q) => t + q[0], 0) / coatPts.length, cy = coatPts.reduce((t, q) => t + q[1], 0) / coatPts.length;
        const inner = coatPts.map(([x, y]) => { const d = Math.hypot(x - cx, y - cy) || 1, k = Math.max(0, 1 - 1.4 / d); return [cx + (x - cx) * k, cy + (y - cy) * k]; }); // the coat, less its edge
        const seam = (w, ink) => { // on the coat, clear of its edge and of the shoulder joint
          ctx.save(); ctx.beginPath(); poly(inner); ctx.closePath(); ctx.clip();
          ctx.beginPath(); ctx.rect(-999, -999, 1998, 1998); ctx.ellipse(s0[0], s0[1] - .3, 2.9 * sc, 3.3 * sc, 0, 0, 7); ctx.clip('evenodd');
          const c = INK_; INK_ = ink; stroke(P, w, true, true); INK_ = c; ctx.restore();
        };
        if (dark) seam(1.15, PAPER); // a thin paper edge, so a dark sleeve reads against a dark coat
        fill(P, m.coat); // covers the coat's own outline wherever the arm lies over it
        ctx.save(); ctx.beginPath(); ctx.rect(-999, -999, 1998, 1998); poly(coatPts); ctx.closePath(); ctx.clip('evenodd'); stroke(P, 1, true); ctx.restore(); // off the coat: the figure's edge
        seam(.7, INK_);
      }
    }
    if (act === 'phone' && a.side > 0) shape([[hp[0] - .9, hp[1] - 3.2], [hp[0] + 1.2, hp[1] - 3.2], [hp[0] + 1.2, hp[1] + .5], [hp[0] - .9, hp[1] + .5]], 'k', .8, .05);
    if (!a.pocket) shape(ring(hp[0], hp[1], 1.35 * sc, 1.35 * sc, 7), 'w', .85, .05); // a hand in a pocket doesn't show
    if (toteBag && !coatPts) toteBag(); // the far side: the bag hangs between us and the arm, so it covers it; only what swings past its edges shows
    if (toteH) { if (m.coat === 'k') { const c = INK_; INK_ = PAPER; toteH.forEach(h => line(h, 1.5, .02)); INK_ = c; } toteH.forEach(h => line(h, .7, .02)); } // the handles lie over the sleeve, with a paper edge on a dark coat
    if (a.side > 0) { m.hand = [m.x + hp[0], m.y - m.z + hp[1]]; m.hp = hp; }
    (m.hands || (m.hands = {}))[a.side] = [m.x + hp[0], m.y - m.z + hp[1]];
    if (m.hatInHand && a.side > 0) hatShape(m.hat, m.hatFill, hp[0], hp[1] + .45 * Rh, Rh, Math.cos(m.psiH), Math.sin(m.psiH));
    if (m.balloon && a.side > 0) { // a balloon: tall, knotted, shiny, well clear of every head
      // It floats straight up over the hand. The hand swings as they walk, and the balloon follows a beat behind,
      // trailing a touch behind the way they're going, so the string only ever leans a little.
      const dtb = clamp(time - (m.bt == null ? time : m.bt), 0, .1); m.bt = time;
      m.bh = m.bh == null ? hp[0] : m.bh + (hp[0] - m.bh) * Math.min(1, dtb * 3.5);
      const bx = m.bh + .4 + Math.sin(time * 1.3 + m.phase) * .8 - clamp(m.vx * .05, -2, 2) + wl * 9, by = Math.min(hp[1] - 26, headTop - 12);
      m.bxy = [m.x + bx, m.y - m.z + by];
      const sx = (bx - hp[0]) / (hp[1] - by - 5.6); // how far the string leans per unit up
      line([[bx, by + 5.6], [bx + .5, by + 9], ...[.35, .7].map(u => { const y = by + 5.6 + (hp[1] - by - 5.6) * u; return [hp[0] + sx * (hp[1] - y) + (u < .5 ? -.35 : .3), y]; }), hp], .45);
      balloonShape(bx, by, 1);
    }
  };
  const pack = () => hull(ellipsoid(-5 * sc, 0, sy + 5.6 * sc, 2.3 * sc, 3.6 * sc * w, 5.3 * sc)); // a soft, rounded pack
  if (m.bag === 'back' && S >= -.4) shape(pack(), 'w', .9, .04);
  AR.filter(a => a.d < -1).forEach(drawArm);

  // coat: wide from the front, narrow from the side
  const [tx, ty0] = P3(up(sy), 0, sy), ty = ty0 - sy; // leaning towards or away from you moves the shoulders up or down the page too
  const wS = Math.hypot(4.9 * sc * w * S, 3.4 * sc * C), wH = Math.hypot(5.3 * sc * w * S * (m.long ? 1.1 : 1), 4 * sc * C * (m.long ? 1.15 : 1));
  // The hem is a ring of cloth round the thighs, seen from this angle and kept nearly flat. Each thigh pushes on it where
  // it passes: the whole hem swings a little with the stride, and a leg striding out stretches it forward and lifts it
  // a touch over the knee. A long coat, reaching further down the thigh, gets pushed about the most.
  const rF = 4 * sc * (m.long ? 1.15 : 1), rL = 5.3 * sc * w * (m.long ? 1.1 : 1), wx = wl * (m.long ? 1.8 : .7), ring_ = [];
  // The cloth answers the knees a beat late: it follows a softened copy of where each knee is, so it sways rather than snaps.
  const dtc = clamp(time - (m.ct == null ? time : m.ct), 0, .1); m.ct = time;
  if (!m.kFl || m.kFl.length !== L.length) m.kFl = L.map(l => l.kF);
  L.forEach((l, i) => { m.kFl[i] += (l.kF - m.kFl[i]) * Math.min(1, dtc * 11); });
  const give = m.long ? .55 : .3; // how far the hem goes with the knee
  // The swing follows the knee a beat late, but the cover doesn't: wherever the leg reaches between the hip and the hem
  // right now (the knee, if it's lifted above the hem; or the shin, where it crosses the hem), the cloth is already out past it.
  const dh = hem - hipY;
  const reach = l => {
    const atHem = l.kY >= dh ? l.kF * dh / Math.max(.5, l.kY) : l.kF + (l.aF - l.kF) * clamp((dh - l.kY) / Math.max(.5, l.aY - l.kY), 0, 1);
    const far = l.kY < dh ? [l.kF, atHem] : [atHem];
    return far.reduce((a, b) => Math.abs(b) > Math.abs(a) ? b : a);
  };
  const push = L.map((l, i) => {
    const t = l.kY > .5 ? clamp(dh / l.kY, 0, 1) : 1, F = m.kFl[i] * t, r = reach(l), Lt = l.side * lat;
    const kc = Math.max(.5, Math.exp(-((Lt / (rL * .65)) ** 2))); // the leg is a little off the middle, so push harder to cover it
    return { Lt, F, out: Math.max(0, (Math.abs(r) + 2.4 * sc - rF * .85 - Math.abs(F) * give * Math.sign(F) * Math.sign(r)) / kc) * Math.sign(r) };
  });
  for (let i = 0; i < 24; i++) {
    const a = i / 24 * Math.PI * 2, ca = Math.cos(a), sa = Math.sin(a), Lt = rL * sa;
    let F = rF * ca, lift = 0;
    for (const q of push) {
      const k = Math.exp(-(((Lt - q.Lt) / (rL * .65)) ** 2));
      F += (q.F * give + q.out * Math.max(0, ca * Math.sign(q.out))) * k;
      lift += Math.abs(q.out) * Math.max(0, ca * Math.sign(q.out)) * k * .35;
    }
    ring_.push({ x: F * C - Lt * S + wx, y: hem - lift + (F * S + Lt * C) * VY * .22, d: F * S + Lt * C });
  }
  let iR = 0, iL = 0; ring_.forEach((p, i) => { if (p.x > ring_[iR].x) iR = i; if (p.x < ring_[iL].x) iL = i; });
  const arc = dir => { const o = []; for (let i = iR; ; i = (i + dir + 24) % 24) { o.push(ring_[i]); if (i === iL) return o; } };
  const A1 = arc(1), A2 = arc(-1), near = A1[A1.length >> 1].d >= A2[A2.length >> 1].d ? A1 : A2; // the half of the hem nearer to you: right round to left
  // The sides hinge at the hips: above them the coat sits on the body and stays put; below, the cloth goes where the hem goes.
  // A long coat has a lot of cloth below the hips, so it bends a lot; a short one ends near them, so it barely bends at all.
  const fH = clamp((hipY - sy - 2.6) / Math.max(1, hem - sy - 2.6), 0, 1), hipAt = side => (tx + side * (wS + .2)) * (1 - fH) + (side * wH + wx) * fH;
  const coat = [[tx - wS + 1.1, sy - .7 + ty], [tx, sy - 1.2 + ty], [tx + wS - 1.1, sy - .7 + ty], [tx + wS + .2, sy + 2.6 + ty * .9], [hipAt(1), hipY + ty * (1 - fH) * .9], ...near.map(p => [p.x, p.y]), [hipAt(-1), hipY + ty * (1 - fH) * .9], [tx - wS - .2, sy + 2.6 + ty * .9]];
  shape(coat, m.coat); coatPts = coat;
  if (m.coat === 'w' && S > .25) { const a = P3(up(sy + 1.5) + 3.2 * sc, 0, sy + 1.5), b = P3(3.6 * sc, 0, hem); line([a, b], .6); }
  if (m.bag === 'back' && S > .2) { if (m.coat === 'k') INK_ = PAPER; for (const s2 of [-1, 1]) line([P3(up(sy) + .4, s2 * 2.2 * sc * w, sy + .2), P3(up(sy + 3) + 1.9 * sc, s2 * 2.7 * sc * w, sy + 3.2 * sc), P3(1.2 * sc, s2 * 3.5 * sc * w, sy + 6.2 * sc)], .8, .03); INK_ = INK; } // straps from the front: over the shoulder and down under the arm
  if (m.bag === 'back' && S <= .2 && S >= -.4) { // from the side: the near strap comes over the shoulder and back under the arm
    const Ln = (C >= 0 ? 1 : -1) * 3.1 * sc * w;
    if (m.coat === 'k') INK_ = PAPER;
    line([P3(up(sy) - 3.4 * sc, Ln, sy + .6), P3(up(sy) - .4 * sc, Ln, sy - .4), P3(up(sy) + 2.2 * sc, Ln, sy + 1.6), P3(up(sy + 5) + 2.6 * sc, Ln, sy + 5 * sc), P3(-3.4 * sc, Ln, sy + 8 * sc)], .75, .03);
    INK_ = INK;
  }
  if (m.bag === 'back' && S <= .2 && S < -.4) { // from behind: the bag, a flap, and the straps running up to the shoulders
    const t = (F, Lt, y) => P3(F, Lt * sc * w, y);
    if (m.coat === 'k') INK_ = PAPER;
    for (const s2 of [-1, 1]) line([t(-.4 * sc, s2 * 2.5, sy - .9), t(-2.2 * sc, s2 * 2.6, sy - .2), t(-4 * sc, s2 * 2, sy + 3.4)], 1, .03); INK_ = INK;
    shape(pack(), 'w', .9, .04);
    line([t(-7 * sc, -3.2, sy + 3 * sc), t(-7.2 * sc, 0, sy + 3.3 * sc), t(-7 * sc, 3.2, sy + 3 * sc)], .6, .03); // the flap: one seam across the top
  }

  // head: turns on its own and leads the body round
  const hp = bend ? P3(up(sy) + (Rh + .9) * Math.sin(bend) + .5 * sc, 0, sy - (.8 + Rh) * Math.cos(bend)) // bent over: the head carries on along the line of the back
    : P3(up(sy - 1 - Rh) + .5 * sc, 0, sy - .8 - Rh), hx = hp[0], hy = hp[1];
  const Ch = Math.cos(m.psiH), Sh = Math.sin(m.psiH);
  const Q = (F, Lt, u) => [hx + F * Ch - Lt * Sh, hy + u + (F * Sh + Lt * Ch) * .2];
  const hairBack = () => {
    const lg = m.hair === 'long', bx = hx - Ch * Rh * (lg ? .42 : .5) + wl * (lg ? 2.6 : .5), by = hy - Rh * .1 - Sh * Rh * .12, rb = Rh * ((lg ? .88 : .8) + .14 * Math.max(0, -Sh));
    if (m.hair === 'long') shape(ring(bx, by + Rh * .45 - Math.abs(wl) * 1.2, rb * (1.05 + Math.abs(wl) * .35), rb * (1.4 - Math.abs(wl) * .25), 12), 'k', .9); // streams out downwind
    else shape(ring(bx, by, rb, rb, 12), 'k', .9);
    if (m.hair === 'bun') shape(ring(hx - Ch * Rh * .75, hy - Rh * .92, 2.2, 2.1, 8), 'k', .9);
  };
  const facing = Sh > .5, hair = m.hair !== 'bald';
  if (hair && facing) hairBack();
  shape(ring(hx, hy, Rh, Rh * 1.04, 12), 'w');
  if (hair && !facing) hairBack();
  if (hair && hat !== 'beanie' && hat !== 'cap') { // a hat hides the hairline
    const cap = [];
    for (let i = 0; i <= 8; i++) { const t = Math.PI * (1.08 + .84 * i / 8); cap.push([hx + Math.cos(t) * Rh * 1.07, hy + Math.sin(t) * Rh * 1.07]); }
    cap.push([hx + Rh * .62, hy - Rh * .38], [hx, hy - Rh * .52], [hx - Rh * .62, hy - Rh * .38]);
    shape(cap, 'k', .9);
  }
  if (hat) hatShape(hat, m.hatFill, hx, hy, Rh, Ch, Sh);
  const pitch = act === 'phone' || act === 'watch' ? 1.2 : act === 'stoop' ? 2 * cr : 0, vis = (F, Lt) => F * Sh + Lt * Ch;
  for (const lt of [-.42, .42]) if (vis(.82, lt) > .06) { const e = Q(.82 * Rh, lt * Rh, -.15 * Rh + pitch); dot(e[0], e[1], .62); }
  if (Sh > -.2) line([Q(.93 * Rh, 0, -.7 + pitch), Q(Rh + 1.2, 0, .7 + pitch), Q(.93 * Rh, 0, 1.4 + pitch)], .85, .03);
  if (Sh > -.05) {
    if (act === 'startle' || m.say) { const o = Q(.96 * Rh, 0, 2.8 + pitch); shape(ring(o[0], o[1], .7, .9, 6), 'k', .7, .02); }
    else { const g = m.grump ? .3 : 0; line([Q(.8 * Rh, -.9, 2.6 + pitch + g), Q(.97 * Rh, 0, 2.6 + pitch + (m.grump ? -.25 : .35)), Q(.8 * Rh, .9, 2.6 + pitch + g)], .75, .02); }
  }

  AR.filter(a => a.d >= -1).sort((a, b) => a.d - b.d).forEach(drawArm);
  if (act === 'blow' && m.act.t > .5) { // a new balloon: blown up in three puffs, knotted, handed over
    const t = m.act.t, u = clamp((t - .6) / 2.4, 0, 1), n = Math.min(2, Math.floor(u * 3)), f = Math.min(1, (u * 3 - n) * 1.8), k = .22 + .78 * (n + (u >= 1 ? 1 : f * f * (3 - 2 * f))) / 3;
    if (t < 3) { const mo = Q(.96 * Rh, 0, 2.8), dir = Ch >= 0 ? 1 : -1; balloonShape(mo[0] + dir * .3, mo[1] - 5 * k, k, dir * Math.PI / 2 * Math.min(1, Math.abs(Ch) * 2)); }
    else if (m.hp && t < 3.9) balloonShape(m.hp[0], m.hp[1] - 10.5, 1);
    else if (m.hp) { const bx = m.hp[0] + 1, by = m.hp[1] - 15; line([[bx, by + 5.6], [bx + .8, by + 9], [m.hp[0], m.hp[1]]], .45); balloonShape(bx, by, 1); }
  }
  m.top = hy - Rh * (hat === 'bowler' ? 1.8 : hat ? 1.4 : 1.1) - 2;
  ctx.restore();
}
function balloonShape(bx, by, k, ang = 0) { // tall, knotted, shiny; k is how blown up it is
  if (ang) { ctx.save(); ctx.translate(bx, by + 5 * k); ctx.rotate(ang); ctx.translate(-bx, -by - 5 * k); }
  const pts = []; for (let i = 0; i < 14; i++) { const t = i / 14 * Math.PI * 2, pinch = 1 - .3 * Math.max(0, Math.sin(t)) ** 2; pts.push([bx + Math.cos(t) * 4 * k * pinch, by + Math.sin(t) * 5 * k]); }
  shape(pts, 'w', 1, .08 * k);
  const kn = Math.max(.6, k); shape([[bx - .9 * kn, by + 5 * k + .9 * kn], [bx + .9 * kn, by + 5 * k + .9 * kn], [bx, by + 5 * k - .3]], 'k', .6, .02);
  if (k > .6) line([[bx - 2.4 * k, by - .8 * k], [bx - 2.1 * k, by - 2.6 * k], [bx - 1 * k, by - 3.8 * k]], .75, .02);
  if (ang) ctx.restore();
}
function hatShape(kind, fill, hx, hy, Rh, Ch, Sh) { // on a head, or blowing down the street on its own
  const Q = (F, Lt, u) => [hx + F * Ch - Lt * Sh, hy + u + (F * Sh + Lt * Ch) * .2];
  const Qh = (F, Lt, u) => Q(F * Rh, Lt * Rh, u * Rh), disc = (r, u, f0 = 0) => hull(Array.from({ length: 16 }, (_, i) => Qh(f0 + Math.cos(i / 16 * Math.PI * 2) * r, Math.sin(i / 16 * Math.PI * 2) * r, u)));
  const dome = (r0, top, base) => { const pts = []; for (let i = 0; i <= 8; i++) { const t = Math.PI * (1 + i / 8); pts.push([hx + Math.cos(t) * Rh * r0, hy + base * Rh + Math.sin(t) * Rh * (base - top)]); } return pts; };
  if (kind === 'beanie') { shape(dome(1.1, -1.2, -.42).concat([[hx + Rh * 1.1, hy - Rh * .32], [hx - Rh * 1.1, hy - Rh * .32]]), fill, .95); shape(ring(hx, hy - Rh * 1.32, 1.4, 1.3, 7), 'w', .8, .05); }
  if (kind === 'cap') { if (Sh > -.3) shape(disc(.62, -.36, 1.02), 'k', .8, .03); shape(dome(1.06, -1.12, -.3), 'k', .9); }
  if (kind === 'bowler') { shape(disc(1.38, -.52), 'k', .9, .03); shape(dome(.86, -1.75, -.58), 'k', .9); INK_ = PAPER; line([[hx - Rh * .8, hy - Rh * .78], [hx + Rh * .8, hy - Rh * .8]], .9, .03); INK_ = INK; }
}
function hullBox(f0, f1, l0, l1, y0, y1) { const b = []; for (const f of [f0, f1]) for (const l of [l0, l1]) for (const y of [y0, y1]) b.push(P3(f, l, y)); return hull(b); }
// ---------- dogs ----------
const DOGS = 1.5, SHK = 1.45; // dog scale; how long a shake-off takes, stopping first
// Each dog and each cat has its own temperament, fixed by its id, so with two or three of them they don't all do the same
// thing at once: a bouncy dog is first off the lead and does more zoomies, a nosy one sniffs more, a settled one sits and
// lies down more; an aloof cat keeps to itself, a playful one stalks and swats more, a lazy one naps longer.
// The first of each is an all-rounder; the second and third are clearly different, so a group never moves as one.
const jit2 = (id, k) => { const x = Math.sin(id * 127.1 + k * 311.7) * 43758.5453; return (x - Math.floor(x) - .5) * .16; }; // a touch of each animal's own on top
const DOG_WAYS = [{ energy: .6, nose: .5, settle: .5 }, { energy: .9, nose: .35, settle: .2 }, { energy: .2, nose: .85, settle: .9 }]; // all-rounder; bouncy; nosy and sleepy
const CAT_WAYS = [{ aloof: .35, play: .55, lazy: .4 }, { aloof: .85, play: .25, lazy: .85 }, { aloof: .3, play: .95, lazy: .15 }]; // all-rounder; aloof napper; little hunter
const temper = (ways, k, id) => { const w = ways[k % 3], o = {}; let i = 0; for (const key in w) o[key] = clamp(w[key] + jit2(id, ++i), 0, 1); return o; };
function makeDog(id, owner) {
  pen(id * 91 + 3);
  return { id, kind: 'dog', owner, fill: (pick(['w', 'w', 'k']), 'w'), x: owner.x + 6, y: owner.y + 6, vx: 0, vz: 0, psi: 0, tpsi: 0, ph: 0, wk: 0, walking: false,
    pe: temper(DOG_WAYS, Math.max(0, Math.round((id - 101) / 13)), id),
    z: 0, jv: 0, say: null, top: -25, t: 0, off: [8, 7], sniff: 0, cool: 0, shove: 0, phase: R() * 3, state: 'lead', mode: null, cool2: 2, mt: 0, goal: null, sitFor: 0, sitA: 0, shk: 0, lieFor: 0, lieA: 0, lieT: 0, str: 13 };
}
// A paw on the ground stays on that spot of ground until it lifts: whatever the body does meanwhile (turns, speeds up,
// slows, gets tugged) moves the leg, never the paw. In the air it travels from where it left to where it will land.
// Works in ground units; k is the animal's drawing scale. Gives back the paw in the animal's own frame: [forward, side].
function plant(a, i, p, F0, Lt, X, k) {
  const P = a.paws || (a.paws = []), C_ = Math.cos(a.psi), S_ = Math.sin(a.psi), ax = a.x, az = a.y / VY;
  const toW = (F, L) => [ax + (F * C_ - L * S_) * k, az + (F * S_ + L * C_) * k];
  const toL = w => { const dx = (w[0] - ax) / k, dz = (w[1] - az) / k; return [dx * C_ + dz * S_, -dx * S_ + dz * C_]; };
  let s = P[i];
  if (p < .5) { // down
    if (!s || !s.down) s = P[i] = { down: true, w: toW(F0 + X * (1 - 4 * p), Lt) };
    let [F, L] = toL(s.w);
    const reach = 2 * X + 3.4; // a leg can only stretch so far: past that, the paw is picked up early, not dragged
    if (Math.abs(F - F0) > reach || Math.abs(L - Lt) > 4.2) { s.w = toW(clamp(F, F0 - reach, F0 + reach), clamp(L, Lt - 4.2, Lt + 4.2)); [F, L] = toL(s.w); }
    return [F, L];
  }
  if (!s || s.down) s = P[i] = { down: false, from: s ? s.w : toW(F0 - X, Lt) };
  const q = (p - .5) * 2, e = q * q * (3 - 2 * q), to = toW(F0 + X, Lt); // lands where a step of this length puts it
  return toL([s.from[0] + (to[0] - s.from[0]) * e, s.from[1] + (to[1] - s.from[1]) * e]);
}
function drawDog(d) { // a small round dog: big head, floppy ears, stubby legs, a stub of a tail
  pen(d.id * 613 + Math.floor(time * 7 + d.phase));
  ctx.save(); ctx.translate(d.x, d.y); ctx.scale(DOGS, DOGS); shadow(5.5); ctx.translate(0, -d.z);
  C = Math.cos(d.psi); S = Math.sin(d.psi);
  const wk = d.wk, k = d.fill, dark = k === 'k', mode = d.state === 'free' ? d.mode : null, stare = mode === 'stare';
  const sniff = !d.walking && !d.shk && (d.sniff > 0 || mode === 'sniff');
  // a shake-off: it starts at the head and runs back down the body to the tail, the ears flying out a beat behind
  const su = SHK - d.shk - .35, env = t => d.shk > 0 && t > 0 && t < .85 ? Math.sin(Math.PI * t / .85) : 0, wob = (t, a) => env(t) * a * Math.sin(t * 46);
  const hL = wob(su, 1.3), bL = wob(su - .08, .8), rL = wob(su - .16, .7), tL = wob(su - .24, 2.2), earUp = env(su - .07);
  const run = clamp((Math.hypot(d.vx, d.vz) - 50) / 30, 0, 1); // 0 = trot, 1 = gallop
  const la = d.lieA, by = -6.6 + 3.7 * la - (run ? run * Math.abs(Math.sin(d.ph * Math.PI * 2)) * 1.2 : Math.abs(Math.sin(d.ph * Math.PI * 4)) * .35) * wk;
  const sa = d.sitA, ch = by - 2 * sa, rump = by + 4.4 * sa; // sitting: the rump goes right down onto the ground, the chest comes up
  const parts = []; // drawn back to front
  const add = (dep, f) => parts.push({ dep, f });

  // legs: little pills that swing from the hip, trotting in diagonal pairs or galloping front-then-back
  const legs = [];
  for (const front of [true, false]) for (const side of [1, -1]) {
    const F0 = front ? 2.6 - .3 * sa : -2.8 + 1.6 * sa, Lt = side * 1.55;
    const p = (d.ph + (run > .5 ? (front ? 0 : .5) + (side > 0 ? .07 : 0) : front === side > 0 ? 0 : .5)) % 1;
    // a planted paw slides back at exactly the speed the ground goes by, so it never skates; the swing leaves and lands at that speed
    const on = Math.min(1, wk * 2.5), X = d.str * Math.max(.45, wk) / (4 * DOGS) * on;
    let fF, fy;
    if (p < .5) { fF = F0 + X * (1 - 4 * p); fy = 0; }
    else { const q = (p - .5) * 2, q2 = q * q, q3 = q2 * q, v = -2 * X; fF = F0 - X * (2 * q3 - 3 * q2 + 1) + v * (q3 - 2 * q2 + q) + X * (3 * q2 - 2 * q3) + v * (q3 - q2); fy = -Math.sin(Math.PI * q) * (1.3 + run * 1.3) * on; }
    let fL = Lt;
    if (sa < .2 && la < .2 && !stare && !d.z) [fF, fL] = plant(d, (front ? 0 : 2) + (side > 0 ? 0 : 1), p, F0, Lt, X, DOGS); else d.paws = null;
    fF += front ? 0 : 1.9 * sa; // sitting, the back paws tuck in under the chest
    if (la) { fF += (F0 + (front ? 3.8 : 1.3) - fF) * la; fy *= 1 - la; } // lying: front paws out in front, back legs folded under
    if (stare && front && side * C >= -.05) { fF = F0 + 1.8; fy = -3; } // one paw up
    const top = P3(F0, Lt + (front ? bL : rL) * .7, (front ? ch : rump) + .2), foot = P3(fF, fL * (front ? 1 : 1 + .45 * la), fy - .5), mid = [(top[0] + foot[0]) / 2, (top[1] + foot[1]) / 2];
    legs.push({ dep: F0 * S + Lt * C, P: [path(jit(limbPts(top, mid, foot, 2.7, 2.2), .05), true), path(jit(ellipsoid(fF + .45, fL, fy - .5, 1.25, .95, .6), .02), true)] });
  }
  legs.sort((a, b) => a.dep - b.dep);
  // tail: a short stub that wags; held straight out when it's staring something down
  const happy = d.walking || d.say || d.state !== 'lead', w = stare ? 0 : Math.sin(time * (happy ? 18 : 9) + d.phase) * (happy ? 1.5 : 1) * (1 - earUp) + tL;
  if (sa > .5 || la > .5) add(-4 * S, () => line([P3(-3.2, 0, -1.6), P3(-4.8, w * .5, -.8), P3(-6.2, w * 1.1, -.5)], 1.7, .03)); // sitting: the tail sweeps the ground
  else add(-4 * S, () => line(stare ? [P3(-3.9, 0, by - 1.2), P3(-5.8, 0, by - 1.8), P3(-7.2, 0, by - 2.1)]
    : [P3(-3.9, 0, by - 1.3), P3(-4.7 + w * .2, w * .5, by - 3.3), P3(-4.9 + w * .5, w, by - 5)], 1.7, .03));
  // body: a round bean, chest a little fuller than the rump, with the legs growing out of it as one shape.
  // Body outline first, then each leg (outline and fill, so the legs still read apart from each other),
  // then the body's fill on top: it covers where the legs join, so there's no line across the hip.
  add(0, () => {
    let bp = ellipsoid(-.8 + .6 * sa, rL, rump, 3.4 - .8 * sa, 2.5, 2.5).concat(ellipsoid(1.4 - .2 * sa, bL, ch - .3, 3, 2.7, 2.8));
    if (sa > .05) for (const sd of [-1, 1]) bp = bp.concat(ellipsoid(-.6, sd * 1.4, rump + .3, 2.2 * sa, 1.3, 2 * sa)); // haunches
    const B = path(jit(hull(bp), .03), true);
    edge(B, 1, false);
    for (const l of legs) { l.P.forEach(P => edge(P, .85, false)); l.P.forEach(P => fill(P, k)); }
    fill(B, k);
    line([-1.8, -.9, 0, .9, 1.8].map(l => P3(3.6 - .3 * sa - Math.abs(l) * .2, l + (bL + hL) / 2, ch - 2.3)), .8, .02); // collar
    const cl = P3(3.6 - .3 * sa, (bL + hL) / 2, ch - 2.2); d.collar = [d.x + cl[0] * DOGS, d.y + (cl[1] - d.z) * DOGS];
  });
  // head: big and round, a white muzzle, black nose, shiny eyes, ears that flop (and perk up at a bird)
  const hF = 4.6 - .5 * sa + 1.4 * la + (sniff ? 1.4 : 0), hy = ch - 4 - .4 * sa + 2.3 * la * (d.lieT > 1.5 ? 1 : .55) + (sniff ? 3.6 : stare ? -.7 : 0), R = 3.3; // lying: the head goes down onto the paws after a moment
  const flop = Math.sin(d.ph * Math.PI * 4) * .5 * wk;
  add(hF * S + .5, () => {
    const ear = (sd, front) => {
      const P = path(jit(stare ? ellipsoid(hF - .6, sd * 2.4 + hL, hy - 2, .9, .6, 1.5) : ellipsoid(hF - 1.2, sd * (2.7 + earUp * 1.4) + hL * .6, hy + .9 + flop * sd - earUp * (2.2 + sd * Math.sin(su * 46 - 1) * 1.2), 1.1, .7, 2.3 - earUp * .6), .02), true);
      if (dark && front) { const c = INK_; INK_ = PAPER; stroke(P, 1.4, true, true); INK_ = c; } // a black ear on a black dog: a thin, even paper line all the way round (both passes, so the pen stays in step)
      fill(P, 'k'); stroke(P, .75, true);
    };
    const earDep = sd => (hF - 1.2) * S + sd * 2.7 * C, hDep = hF * S;
    const muzzle = () => {
      shape(ellipsoid(hF + 2.5, hL, hy + 1.2, 1.7, 1.55, 1.25), 'w', .85, .02);
      if (S > -.5) { const n = P3(hF + 4.1, hL, hy + .7); dot(n[0], n[1], .8); }
    };
    [-1, 1].filter(sd => earDep(sd) < hDep).forEach(sd => ear(sd, false));
    if (S < -.05) muzzle();
    shape(ellipsoid(hF, hL, hy, R, R * .95, R), k, .95, .03);
    if (S >= -.05) muzzle();
    for (const sd of [-1, 1]) { // eyes, when they face you
      const nF = Math.cos(.62), nL = sd * Math.sin(.62);
      if (nF * S + nL * C < .3) continue;
      const e = P3(hF + R * .8, sd * R * .52 + hL, hy - 1);
      if (dark) { INK_ = PAPER; dot(e[0], e[1], .85); INK_ = INK; }
      if (d.lieT > 5) { if (dark) INK_ = PAPER; line([[e[0] - .7, e[1]], [e[0], e[1] + .3], [e[0] + .7, e[1]]], .55, .02); INK_ = INK; continue; } // dozing
      dot(e[0], e[1], .6); INK_ = PAPER; dot(e[0] + .2, e[1] - .2, .18); INK_ = INK;
    }
    [-1, 1].filter(sd => earDep(sd) >= hDep).forEach(sd => ear(sd, true));
  });
  // A black dog is one silhouette, like the cat: a thin paper edge round the whole outside, laid down first, then the dog
  // in ink on top, so there are no white lines inside it, only its white muzzle and eyes. Both passes use the same pen.
  const seed = d.id * 613 + Math.floor(time * 7 + d.phase) + 5;
  parts.sort((a, b) => a.dep - b.dep);
  if (dark && d.rim > .03) { RIM = EDGE * d.rim; pen(seed); parts.forEach(p => p.f()); RIM = 0; } // only when it needs one: see edges()
  pen(seed); parts.forEach(p => p.f());
  if (d.lieT > 1.3 && d.lieT < 3.2) { // a big sigh as it settles
    const n = P3(hF + 4.4, 0, hy + .9), dx = C >= 0 ? 1 : -1, g = (d.lieT - 1.3) / 1.9;
    for (let i = 0; i < 3; i++) line([[n[0] + dx * (1 + g * 2), n[1] - 1.2 + i * 1.2], [n[0] + dx * (2.4 + g * 2.5), n[1] - 1.7 + i * 1.7]], .45, .03);
  }
  if (env(su) > .35) { // spray flying off both sides
    const c0 = P3(0, 0, by - 1), rr = seeded(d.id + Math.floor(time * 12)), rn = (a, b) => a + rr() * (b - a);
    for (const sd of [-1, 1]) for (let i = 0; i < 3; i++) {
      const q = P3(rn(-3.5, 4.5), sd * rn(4.5, 6.5), by - rn(-.5, 3)), u = unit(c0, q);
      if (i) line([q, [q[0] + u[0] * 1.6, q[1] + u[1] * 1.6]], .5, .02); else dot(q[0] + u[0], q[1] + u[1], .35);
    }
  }
  ctx.restore();
}

// ---------- the cat ----------
// Nobody walks a cat. It trails its person at its own pace, stops to sit or wash, and dashes to catch up.
// It stalks birds, weaves round ankles, faces down the dog, swats its nose, gets chased up onto a shoulder,
// and on a long wait curls up against the sleeping dog.
const CATS = 1.35;
function makeCat(owner, k = 0) {
  pen(5150 + k * 37);
  const cid = 77 + k;
  return { id: cid, pe: temper(CAT_WAYS, k, cid), kind: 'cat', owner, x: owner.x - 8, y: owner.y + 4, vx: 0, vz: 0, psi: 0, tpsi: 0, ph: 0, wk: 0, walking: false,
    z: 0, jv: 0, say: null, top: -15, cool: 0, shove: 0, phase: R() * 3, mode: 'follow', mt: 0, cd: 5, sitA: 0, lieA: 0, puff: 0, crouch: 0, swat: 0,
    perch: null, pa: 0, from: null, str: 11, side: k % 2 ? -1 : 1, prey: null };
}
const cats = () => members.filter(m => m.cat).map(m => m.cat);
const gdist = (a, b) => Math.hypot(a.x - b.x, (a.y - b.y) / VY);
function shoulder(p, c) { // where on a person a cat sits: the shoulder nearer to you, at the top of the coat
  const sc = p.kid ? .76 * p.h : p.h, lat = 5.6 * sc * Math.max(1, p.w) * (Math.cos(p.psi) >= 0 ? 1 : -1), Cp = Math.cos(p.psi), Sp = Math.sin(p.psi);
  const F = -2.8 * sc; // a little towards the back, so it doesn't sit in front of their face
  return [p.x + F * Cp - lat * Sp, p.y + (F * Sp + lat * Cp) * VY + .05, -.6 + 31.4 * sc + p.z];
}
function catFlee(c) { // away from the dog and up onto somebody
  const p = members.filter(m => !m.ghost && !m.walking && !m.kid && !cats().some(o => o !== c && (o.perch === m || (o.mode === 'flee' && o.goal === m)))).sort((a, b) => gdist(a, c) - gdist(b, c))[0]; // one cat to a shoulder
  if (!p) return false;
  c.mode = 'flee'; c.goal = p; c.mt = 4; c.lieA = c.sitA = 0;
  return true;
}
function catStep(c, dt) {
  const o = c.owner, d = members.map(m => m.dog).filter(Boolean).sort((a, b) => gdist(a, c) - gdist(b, c))[0], groundBird = bird && bird.state === 'ground'; // the nearest dog is the one to worry about
  c.mt -= dt; c.cd = Math.max(0, c.cd - dt); c.swat = Math.max(0, c.swat - dt);
  if (c.say) { c.say.t -= dt; if (c.say.t <= 0) c.say = null; }
  let tx = c.x, ty = c.y, sp = 0, sit = 0, lie = 0, puff = 0, crouch = 0, stride = 11;
  // With no people, the cat is the one being followed along: its spot is right where its unseen person is, on the cursor's trail
  const Co = Math.cos(o.psi), So = Math.sin(o.psi), hf = c.hoff ? c.hoff[0] : -9, hl = c.hoff ? c.hoff[1] : 5, home = o.ghost ? [o.x, o.y] : [o.x + hf * Co - c.side * hl * So, o.y + (hf * So + c.side * hl * Co) * VY], dh = Math.hypot(home[0] - c.x, (home[1] - c.y) / VY);
  const settled = ['sit', 'wash', 'lie', 'weave'].includes(c.mode);
  if (settled && o.walking && dh > (o.ghost ? 3 : 16)) c.mode = 'follow'; // it lets you get a little way off before it bothers
  if (c.mode === 'perch') {
    const p = c.perch, [px, py, pz] = shoulder(p, c);
    c.pa = Math.min(1, c.pa + dt / .4);
    const e = c.pa * c.pa * (3 - 2 * c.pa);
    c.x = c.from[0] + (px - c.from[0]) * e; c.y = c.from[1] + (py - c.from[1]) * e; c.z = pz * e + Math.sin(Math.PI * c.pa) * 6;
    c.tpsi = p.psi; c.psi = p.psi; c.vx = c.vz = 0; c.wk = 0; c.walking = false; c.sitA = 1; c.lieA = c.puff = c.crouch = 0;
    if (c.mt <= 0 && !p.walking && !(d && gdist(d, p) < 30 && d.state === 'free')) { c.mode = 'follow'; c.perch = null; c.jv = 18; c.cd = 6; } // down it hops
    return;
  }
  if (c.mode === 'follow') {
    if (o.walking) c.hoff = c.bed = null;
    [tx, ty] = home; sp = dh > 45 ? 150 : Math.min(SPEED * (o.ghost ? 1.8 : 1.3), dh * (o.ghost ? 5 : 3)); stride = dh > 45 ? 22 : 11;
    if (dh < 2 && !o.walking) {
      const r = Math.random();
      const pe = c.pe, nap = .8 + .8 * pe.lazy, sitR = .2 + .2 * pe.lazy, washR = sitR + .1 + .2 * pe.aloof, weaveR = washR + .3 * (1 - pe.aloof);
      if (r < sitR) { c.mode = 'sit'; c.mt = rnd(3, 6) * nap; }
      else if (r < washR) { c.mode = 'wash'; c.mt = rnd(2.2, 3.4); }
      else if (r < weaveR && o.still > 1 && !o.ghost) { c.mode = 'weave'; c.mt = rnd(3, 5); c.wt = 0; c.wa = Math.atan2((c.x - o.x) / 12, (c.y - o.y) / VY / 10); } // starts the circle from where it is
      else { c.mode = calm > 6 ? 'lie' : 'sit'; c.mt = rnd(5, 10) * nap; }
      c.side = Math.random() < .5 ? -1 : 1;
      if (c.mode !== 'weave' && !(c.hoffT > time) && roomAt(c, c.x, c.y) < 1) { // too close to another cat or dog to settle: it moves round its person to a spot with more room first
        let best = null, bs = -1;
        for (const [f, l] of [[-9, 5], [-14, 9], [-4, 12], [6, 12], [-16, -2], [12, 6], [-10, -10], [2, -12], [14, -6]]) { const x = o.x + f * Co - c.side * l * So, y = o.y + (f * So + c.side * l * Co) * VY, r = roomAt(c, x, y); if (r > bs) { bs = r; best = [f, l]; } }
        c.hoff = best; c.hoffT = time + 6; c.mode = 'follow'; c.bed = [o.x + best[0] * Co - c.side * best[1] * So, o.y + (best[0] * So + c.side * best[1] * Co) * VY];
      }
    }
  }
  if (c.mode === 'sit' || c.mode === 'wash') sit = 1;
  if (c.mode === 'lie') lie = 1;
  if (c.mode === 'weave') { // round and round its person's ankles: in front of them, then behind, never through them
    c.wt += dt; const a = (c.wa || 0) + c.wt * 1.5 * c.side;
    tx = o.x + Math.sin(a) * 12; ty = o.y + Math.cos(a) * 10 * VY; sp = 34; // wide enough to clear their feet
  }
  if (settled && c.mt <= 0) c.mode = 'follow';

  // the dog: a standoff, a swat on the nose, or a truce when it's lying down
  if (d && settled && !c.cd && d.lieA < .3 && !d.shk && gdist(c, d) < 20 && (d.state === 'free' || d.sniff > 0 || Math.random() < dt * .25)) {
    c.mode = Math.random() < .15 + .5 * c.pe.play ? 'swat' : 'standoff'; c.mt = c.mode === 'swat' ? .9 : 2.4; c.cd = 12;
    c.tpsi = Math.atan2((d.y - c.y) / VY, d.x - c.x);
    if (c.mode === 'swat') later(.25, () => { c.swat = .6; d.jv = 22; d.say = { text: 'YIP', t: 1 }; d.sniff = 0; if (d.state === 'free') { d.mode = 'run'; d.goal = [clamp(d.x + (d.x - c.x) * 4, 25, Wu - 25), clamp(d.y + (d.y - c.y) * 2, Hu * .3, Hu - 15)]; } });
    else { c.say = { text: 'HSSS', t: 1.4 }; later(.5, () => { d.jv = 14; d.sniff = 0; if (d.state === 'free') { d.mode = 'run'; d.goal = [clamp(d.x + (d.x - c.x) * 5, 25, Wu - 25), clamp(d.y + (d.y - c.y) * 2, Hu * .3, Hu - 15)]; } }); }
  }
  // (it used to curl up against a sleeping dog; now everyone keeps to their own spot, so it never walks into the dog to get there)
  if (groundBird && settled && !c.cd && calm > 3 && Math.random() < dt * (.15 + .8 * c.pe.play) && gdist(c, bird) < 170) { c.mode = 'stalk'; c.prey = bird; c.mt = 9; }
  const spot = (x, y, r0, r1) => { const a = rnd(0, Math.PI * 2), r = rnd(r0, r1); return [clamp(x + Math.cos(a) * r, 25, Wu - 25), clamp(y + Math.sin(a) * r * VY, Math.max(TOP, Hu * .3), Hu - 12)]; };
  if (settled && c.mode !== 'weave' && !c.cd && calm > 5 && Math.random() < dt * .07 * (.4 + 1.2 * (1 - c.pe.lazy)) * (.7 + .6 * c.pe.aloof)) { c.mode = 'stroll'; c.sg = spot(c.x, c.y, 55, 110); c.legs = Math.random() < .5 ? 2 : 1; c.wt = 0; c.mt = 30; }

  // A stroll, now and then, while the line waits: off at an amble, a stop to sit or look about, perhaps a bit further,
  // then back the same unhurried way. If its person sets off, it drops all that and hurries after them.
  if (c.mode === 'stroll' || c.mode === 'back') {
    if (o.walking || c.mt <= 0) { c.mode = 'follow'; c.cd = 6; }
    else if (c.mode === 'back') { [tx, ty] = home; sp = Math.min(20, dh * 3); stride = 9; if (dh < 6) { c.mode = 'follow'; c.cd = 8; } }
    else if (c.wt > 0) { // a pause on the way
      c.wt -= dt; sit = c.rest;
      if (c.wt <= 0) { if (--c.legs > 0) c.sg = spot(c.x, c.y, 35, 70); else c.mode = 'back'; }
    } else {
      [tx, ty] = c.sg; sp = 18; stride = 9;
      if (Math.hypot(tx - c.x, (ty - c.y) / VY) < 3) { c.wt = rnd(1.8, 4); c.rest = Math.random() < .5 ? 1 : 0; c.tpsi = c.psi + rnd(-1.4, 1.4); }
    }
  }

  if (c.mode === 'standoff') { puff = 1; c.vx *= .5; if (d) c.tpsi = Math.atan2((d.y - c.y) / VY, d.x - c.x); if (c.mt <= 0) { c.mode = 'sit'; c.mt = rnd(2, 4); } }
  if (c.mode === 'swat') { if (d) c.tpsi = Math.atan2((d.y - c.y) / VY, d.x - c.x); if (c.mt <= 0) { c.mode = 'sit'; c.mt = rnd(2, 4); } }
  if (c.mode === 'curl') { // round the far side of the dog, and down
    if (!d || d.lieA < .5 || c.mt <= 0) { c.mode = 'follow'; c.cd = 8; }
    else {
      tx = d.x - 6 * Math.cos(d.psi); ty = d.y - 6 * Math.sin(d.psi) * VY - 2.5; const dd = Math.hypot(tx - c.x, (ty - c.y) / VY);
      sp = Math.min(SPEED, dd * 3); if (dd < 2) { lie = 1; c.tpsi = d.psi + Math.PI * .8; }
    }
  }
  if (c.mode === 'stalk' || c.mode === 'wiggle' || c.mode === 'pounce') { // low, slow, still, then everything at once
    const b = c.prey;
    if (!b || b.state !== 'ground' || c.mt <= 0 || (o.walking && dh > 60)) { c.mode = 'follow'; c.cd = 10; }
    else {
      const db = gdist(c, b); c.tpsi = Math.atan2((b.y - c.y) / VY, b.x - c.x); crouch = c.mode === 'pounce' ? 0 : 1;
      if (c.mode === 'stalk') { tx = b.x; ty = b.y; sp = db > 36 ? 15 : 0; stride = 8; if (db <= 36) { c.mode = 'wiggle'; c.wt = rnd(.7, 1.2); } }
      else if (c.mode === 'wiggle') { c.wt -= dt; if (c.wt <= 0) { c.mode = 'pounce'; c.jv = 40; } }
      else { tx = b.x; ty = b.y; sp = 170; stride = 26; }
    }
  }
  if (c.mode === 'flee') {
    const p = c.goal;
    if (!p || p.walking || c.mt <= 0) c.mode = 'follow';
    else {
      tx = p.x; ty = p.y + 1; sp = 175; stride = 26;
      if (gdist(c, p) < 7) { c.mode = 'perch'; c.perch = p; c.pa = 0; c.from = [c.x, c.y]; c.mt = rnd(5, 8); c.z = 0; c.jv = 0; return; }
    }
  }

  const dx = tx - c.x, dz = (ty - c.y) / VY, dd = Math.hypot(dx, dz);
  let vx = 0, vz = 0;
  if (dd > 1 && sp) {
    const v = Math.min(sp, dd * 4); vx = dx / dd * v; vz = dz / dd * v;
    if (!['pounce', 'curl', 'weave'].includes(c.mode)) [vx, vz] = avoid(c, vx, vz, colliders()); // it goes round people and the dog, not through them (even running away)
  }
  c.str = stride;
  move(c, vx, vz, dt, stride);
  c.x = clamp(c.x, 10, Wu - 10); c.y = clamp(c.y, TOP - 6, Hu - 6);
  ease(c, 'psi', c.tpsi, 60, dt); c.psiV = clamp(c.psiV, -8, 8); if (!c.perch) pivot(c, dt, 3.5);
  const to = (k, v, r) => { c[k] += (v - c[k]) * Math.min(1, dt * r); };
  to('sitA', sit && !c.walking ? 1 : 0, 5); to('lieA', lie && !c.walking ? 1 : 0, 3); to('puff', puff, 10); to('crouch', crouch, 6);
  if (c.jv || c.z > 0) { c.jv -= 280 * dt; c.z += c.jv * dt; if (c.z <= 0) { c.z = 0; c.jv = 0; } }
}
function drawCat(c) { // a little black cat: big round head, pointed ears, white eyes
  pen(c.id * 613 + Math.floor(time * 7 + c.phase));
  ctx.save(); ctx.translate(c.x, c.y);
  if (!c.perch) { ctx.save(); ctx.scale(CATS, CATS); shadow(4.2 * (1 - Math.min(.6, c.z / 30))); ctx.restore(); }
  ctx.translate(0, -c.z); ctx.scale(CATS * (c.perch ? .78 : 1), CATS * (c.perch ? .78 : 1)); // a little smaller up on a shoulder
  C = Math.cos(c.psi); S = Math.sin(c.psi);
  const wk = c.wk, sa = c.sitA, la = c.lieA, pf = c.puff, cr = c.crouch;
  const wig = c.mode === 'wiggle' ? Math.sin(time * 34) * .45 : 0, washing = c.mode === 'wash' && sa > .8;
  const lift = pf * 1.5;
  const rumpY = -4 - lift + 1.6 * cr + 2.1 * sa + 2 * la, chestY = -4.4 - lift + 1.9 * cr - 2.1 * sa + 2.4 * la, arch = pf * 2.3;
  let hF = 3.5 + .6 * cr - .4 * sa, hy = chestY - 2.6 + 1.1 * cr - .6 * sa;
  if (la > .5) { hF = 2.8; hy = -1.9; }
  if (washing) hy += .5 + Math.sin(time * 10) * .3;
  const legs = [];
  if (la < .6) for (const front of [true, false]) for (const side of [1, -1]) {
    const F0 = front ? 2.1 : -2.1 + .9 * sa, Lt = side * 1.05 * (1 + .25 * pf);
    const p = (c.ph + (front === side > 0 ? 0 : .5)) % 1;
    const on = Math.min(1, wk * 2.5), X = c.str * Math.max(.45, wk) / (4 * CATS) * on;
    let fF, fy;
    if (p < .5) { fF = F0 + X * (1 - 4 * p); fy = 0; }
    else { const q = (p - .5) * 2, q2 = q * q, q3 = q2 * q, v = -2 * X; fF = F0 - X * (2 * q3 - 3 * q2 + 1) + v * (q3 - 2 * q2 + q) + X * (3 * q2 - 2 * q3) + v * (q3 - q2); fy = -Math.sin(Math.PI * q) * 1.1 * on; }
    let fL = Lt;
    if (sa < .2 && !c.z && !c.perch && !(c.swat > 0) && !washing) [fF, fL] = plant(c, (front ? 0 : 2) + (side > 0 ? 0 : 1), p, F0, Lt, X, CATS); else c.paws = null;
    if (!front) fF += 1.5 * sa; // sitting: back feet tucked under
    const nearPaw = front && side === (C >= 0 ? 1 : -1);
    if (nearPaw && c.swat > 0) { const u = Math.sin(Math.PI * (1 - c.swat / .6)); fF = F0 + 3.4 * u; fy = -3.2 * u; }
    if (nearPaw && washing) { fF = hF + .6; fy = hy + 1.6; }
    const top = P3(F0, Lt * .85, (front ? chestY : rumpY) + .5), foot = P3(fF, fL, fy - .25);
    legs.push(path(jit(limbPts(top, mid(top, foot), foot, 1.6, 1.3), .04), true));
  }
  // tail: a gentle curve up walking, round the feet sitting, a bottle brush puffed, flat and twitching in a crouch
  const sway = Math.sin(time * 2.3 + c.phase), tb = [-2.7 + .7 * sa, rumpY - .3], wrapped = sa > .5 || la > .5;
  let T3, tw = [1.5, .75];
  if (wrapped) { T3 = [P3(-3, .9, -.7), P3(-.6, 2.8, -.6), P3(2.4, 2.3, -.6)]; tw = [1.2, .7]; }
  else if (pf > .5) { T3 = [P3(tb[0], 0, tb[1]), P3(tb[0] - 1, 0, tb[1] - 3.4), P3(tb[0] - .8, 0, tb[1] - 6.6)]; tw = [2.1, 1.6]; }
  else if (cr > .5) T3 = [P3(tb[0], 0, tb[1] + .2), P3(tb[0] - 3, 0, tb[1] + .7), P3(tb[0] - 5.6, Math.sin(time * 9) * .8, tb[1] + .4)];
  else T3 = [P3(tb[0], 0, tb[1]), P3(tb[0] - 2.6, sway * .4, tb[1] - 1.5), P3(tb[0] - 3.3, sway, tb[1] - 4.4)];
  // A black cat is one silhouette: body, legs, tail, head and ears are all inked as a single shape.
  // Every paper rim goes down first, then every outline, then every fill on top, so no seam shows anywhere inside it
  let bp;
  if (la > .5) bp = ellipsoid(0, 0, -2, 3.6, 2.4, 2);
  else {
    bp = ellipsoid(-1.5 + .6 * sa, wig, rumpY, 2.3 - .5 * sa, 1.6 + .2 * sa, 1.8).concat(ellipsoid(1.4 - .3 * sa, 0, chestY, 2.1 - .3 * sa, 1.7, 1.9));
    if (arch > .1) bp = bp.concat(ellipsoid(0, 0, (rumpY + chestY) / 2 - arch, 1.9, 1.4, 1.6));
  }
  const HR = 2.45, back = pf * .9; // a big round head: cuter
  const ear = sd => path(jit([P3(hF - .8 - back, sd * .35, hy - HR * .6), P3(hF - .4 - back * 1.6, sd * 1.65, hy - HR * 1.75 + back * 1.5), P3(hF + .5, sd * 2.2, hy - HR * .35)], .02), true); // tall and pointed
  const pieces = [path(jit(hull(bp), .03), true), path(jit(limbPts(...T3, ...tw), .03), true), ...legs,
    path(jit(ellipsoid(hF, 0, hy, HR * .95, HR, HR * .9), .03), true), ear(-1), ear(1)];
  const ps = Math.floor(R() * 1e9); // the rim and the outline get the same wobble, so the rim shows as an even hairline
  if (c.rim > .03) { pen(ps); INK_ = PAPER; for (const P of pieces) stroke(P, .9 + EDGE * c.rim, true); INK_ = INK; } // a paper rim, only when it needs one: see edges()
  pen(ps); for (const P of pieces) stroke(P, .9, true);
  for (const P of pieces) fill(P, 'k');
  // the face, in paper: two round eyes that look where it's going, or shut
  INK_ = PAPER;
  for (const sd of [-1, 1]) {
    const nF = Math.cos(.55), nL = sd * Math.sin(.55);
    if (nF * S + nL * C < .25) continue;
    const e = P3(hF + HR * .72, sd * HR * .4, hy - .1);
    if (la > .5 || washing) line([[e[0] - .6, e[1] - .1], [e[0], e[1] + .3], [e[0] + .6, e[1] - .1]], .45, .02); // eyes shut
    else {
      dot(e[0], e[1], pf > .5 ? .85 : .7);
      INK_ = INK; const g = P3(hF + HR * .72 + .35, sd * HR * .4, hy - .1); dot(e[0] + (g[0] - e[0]), e[1] + (g[1] - e[1]), pf > .5 ? .25 : .36); INK_ = PAPER; // a pupil, looking ahead
    }
  }
  INK_ = INK;
  ctx.restore();
}

// ---------- a bird, now and then ----------
let birds = [], bird = null; // a little flock; `bird` is the one a dog would notice
// They come in as one flock or two (three here, four over there), each little group landing on its own patch.
// Landing: a flapping approach, a glide down, then the flare: nose up, wings beating hard to brake, feet out,
// a drop onto the ground and a moment to fold the wings. Taking off: a crouch, a jump straight up on fast wings,
// and only then away, picking up speed as it climbs.
function spawnBird(near) {
  if (!O.birds) return;
  const from = Math.random() < .5 ? 1 : -1, x0 = from > 0 ? Wu + 30 : -30;
  const sizes = pickM([[2], [3], [3], [4], [3, 4], [2, 3], [4, 3], [3, 2], [2, 2]]);
  birds = [];
  // A touch of depth: the page is a ground seen from a little above, so a bird that lands further back than the
  // line (higher up the page) is drawn a little smaller, one that lands in front a little bigger. Set once, as it comes in.
  const seen = members.filter(m => !m.ghost), refY = seen.length ? seen.reduce((t, m) => t + m.y, 0) / seen.length : near.y;
  const depth = y => clamp(1 + (y - refY) * .004, .78, 1.12);
  let spot = { x: clamp(near.x + rnd(55, 120) * (Math.random() < .5 ? -1 : 1), 40, Wu - 40), y: clamp(near.y + rnd(5, 50), Hu * .3, Hu - 25) };
  sizes.forEach((n, g) => {
    if (g) spot = { x: clamp(spot.x + rnd(70, 150) * (Math.random() < .5 ? -1 : 1), 40, Wu - 40), y: clamp(spot.y + rnd(-40, 40), Hu * .3, Hu - 25) };
    const delay = g ? rnd(.8, 2.2) : 0, life = 12 + rnd(0, 6);
    for (let i = 0; i < n; i++) {
      const lx = spot.x + (i ? rnd(-15, 15) : 0), ly = spot.y + (i ? rnd(-7, 7) : 0), bx0 = x0 + from * rnd(0, 25), face = lx > bx0 ? 1 : -1;
      const ax = lx - face * rnd(9, 13); // where the approach ends and the flare begins, just short of the spot
      birds.push({ kind: 'bird', k: depth(ly), g, x: bx0, y: ly, z: 0, state: 'in', x0: bx0, y0: ly - rnd(10, 40), z0: rnd(70, 110), ax, x1: lx, y1: ly, z1: 0,
        face, t: rnd(.3, 1.4), life: life + rnd(0, 1), hop: 0, ph: R() * 4, pitch: 0, fast: false, legs: false, settle: 0,
        dur: Math.max(1.3, Math.abs(ax - bx0) / 130), s: -(delay + i * rnd(.15, .35)) / Math.max(1.3, Math.abs(ax - bx0) / 130) });
    }
  });
  bird = birds[0];
}
function flyOff(b, dir) { // crouch first; birdStep sends it up
  const x1 = dir > 0 ? Wu + 40 : -40;
  Object.assign(b, { state: 'crouch', ct: .13, s: 0, x0: b.x, y0: b.y, x1, y1: b.y - rnd(10, 40), z1: rnd(90, 140), face: dir, hop: 0, settle: 0,
    dur: Math.max(1.1, Math.abs(x1 - b.x) / rnd(135, 165)) });
}
const FLARE = .5; // seconds from the end of the glide to feet on the ground
function birdStep(dt) {
  for (const b of birds) {
    if (b.state === 'in') { // flapping in, then gliding down to just above the spot
      b.s += dt / b.dur; const s = clamp(b.s, 0, 1);
      b.x = b.x0 + (b.ax - b.x0) * s; b.y = b.y0 + (b.y1 - b.y0) * (1 - (1 - s) ** 2);
      b.z = 9 + (b.z0 - 9) * (1 - s) ** 1.2;
      b.glide = s > .55; b.fast = false; b.legs = false; b.pitch = b.glide ? .08 : 0;
      if (s >= 1) { b.state = 'flare'; b.s = 0; b.fx = b.x; }
      continue;
    }
    if (b.state === 'flare') { // nose up, wings beating hard to brake, feet out; it hangs a moment then drops
      b.s += dt / FLARE; const v = clamp(b.s, 0, 1);
      b.x = b.fx + (b.x1 - b.fx) * (1 - (1 - v) ** 3);
      b.z = 9 * (1 - v * v) + 2 * Math.sin(Math.PI * v);
      b.glide = false; b.fast = true; b.legs = v > .25; b.pitch = -.55 * Math.sin(Math.PI * Math.min(1, v * 1.3));
      if (v >= 1) { b.state = 'ground'; b.z = 0; b.pitch = 0; b.fast = false; b.settle = .35; }
      continue;
    }
    if (b.state === 'crouch') { b.ct -= dt; if (b.ct <= 0) { b.state = 'out'; b.s = 0; } continue; }
    if (b.state === 'out') { // straight up on fast wings, then away, faster and higher
      b.s += dt / b.dur; const s = clamp(b.s, 0, 1), up = 1 - (1 - Math.min(1, s / .22)) ** 2, e = s * s;
      b.x = b.x0 + (b.x1 - b.x0) * e; b.y = b.y0 + (b.y1 - b.y0) * e; b.z = 16 * up + b.z1 * s ** 1.6;
      b.fast = s < .3; b.glide = false; b.legs = s < .12; b.pitch = -.45 * (1 - Math.min(1, s / .3));
      if (s >= 1) b.gone = true;
      continue;
    }
    if (b.state === 'wait') continue;
    b.settle = Math.max(0, b.settle - dt);
    b.life -= dt; b.t -= dt;
    if (b.hop > 0) { b.hop = Math.max(0, b.hop - dt); b.x += b.face * 14 * dt; b.z = Math.sin(b.hop / .22 * Math.PI) * 2.2; }
    if (b.t <= 0 && !b.settle) { b.t = rnd(.5, 1.6); if (Math.random() < .35) b.face *= -1; else b.hop = .22; }
    const scarer = all().find(e => (e.walking || e.mode === 'chase') && Math.abs(e.x - b.x) < 24 && Math.abs(e.y - b.y) < 14);
    if (scarer || b.life <= 0) { // one goes, its little group goes, a beat apart, the same way. The other group stays put
      const dir = scarer ? (b.x >= scarer.x ? 1 : -1) : b.x < Wu / 2 ? -1 : 1;
      flyOff(b, dir);
      for (const o of birds) if (o.g === b.g && o.state === 'ground') { o.state = 'wait'; later(rnd(.08, .35), () => { if (o.state === 'wait') flyOff(o, dir); }); }
    }
  }
  birds = birds.filter(b => !b.gone);
  bird = birds.find(b => b.state === 'ground') || birds[0] || null;
}
function birdShadow(b, i) { // a little hatched shadow on the ground under each bird. High up it's faint and spread;
  // as the bird comes down it gathers and darkens under it, and meets its feet as it lands, so the eye sees where it will touch down
  const h = Math.max(0, b.z), a = Math.max(0, 1 - h / 110) ** 1.6;
  if (a < .04) return;
  pen(311 + i); // the same hatching every frame, so it doesn't shimmer
  ctx.save(); ctx.translate(b.x + b.face * .3, b.y); ctx.scale(1.3 * (b.k || 1), 1.3 * (b.k || 1)); ctx.globalAlpha = .8 * a;
  shadow(2.6 + h * .035);
  ctx.restore();
}
function drawBird(b) { // a plump little bird: white body, black cap and tail, a wing that flaps
  const flying = b.state === 'in' || b.state === 'flare' || b.state === 'out', glide = flying && b.glide;
  const f = Math.floor(time * (b.fast ? 30 : 18) + b.ph) % 4, flap = glide ? 1.1 : b.fast ? [-1.15, -.3, .7, -.3][f] : [-1, 0, 1, 0][f]; // braking beats are big and high
  const peck = !flying && !b.hop && !b.settle && b.state !== 'crouch' && Math.sin(time * 6 + b.x) > .6;
  pen(77 + (flying ? f : peck ? 1 : 0));
  ctx.save(); ctx.translate(b.x, b.y); ctx.scale(1.3 * (b.k || 1), 1.3 * (b.k || 1));
  if (!flying) { const sq = b.state === 'crouch' ? .7 : b.settle > .2 ? .5 : 0; // crouching to jump, or knees giving as it lands
    line([[-.3, -1.3 + sq], [-.5, 0]], .55, 0); line([[.8, -1.3 + sq], [1, 0]], .55, 0); ctx.translate(0, -.4 + sq); }
  ctx.translate(0, -b.z); ctx.scale(b.face, 1);
  if (flying && b.legs) { line([[-.2, -2], [.6, -.2]], .5, 0); line([[.8, -2], [1.6, -.3]], .5, 0); } // feet out, reaching for the ground
  if (peck) { ctx.translate(.4, -1.2); ctx.rotate(.45); ctx.translate(-.4, 1.2); }
  if (flying) { ctx.translate(0, -2.6); ctx.rotate(-.12 + (b.pitch || 0)); ctx.translate(0, 2.6); } // nose up to brake, or to climb
  const wing = (tipY, far) => { // shoulder to tip and back
    const k = far ? .7 : 1, tx = -.8 - (1 - Math.abs(tipY)) * 2.4 * k, ty = -3.4 + tipY * (tipY > 0 ? 3.6 : 6.2) * k;
    shape([[.9, -3.5], [tx + 1.1, (ty - 3.5) / 2 - .3 * Math.sign(tipY)], [tx, ty], [-.5, (ty - 3.3) / 2 + .2 * Math.sign(tipY)], [-1, -3.2]], 'k', .6, .02, true);
  };
  if (flying) wing(-flap * .8, true);
  shape([[-2.2, -3.4], [-5.2, -4.6], [-5.4, -3.6], [-2.4, -2.4]], 'k', .7, .02); // tail
  shape(hull(ring(-.2, -2.7, 2.7, 1.75, 12).concat(ring(2.3, -4.4, 1.55, 1.5, 10))), 'w', .85, .02); // body and head as one
  const cap = []; for (let i = 0; i <= 6; i++) { const t = Math.PI * (1.02 + .8 * i / 6); cap.push([2.2 + Math.cos(t) * 1.6, -4.75 + Math.sin(t) * 1.2]); }
  shape(cap, 'k', .6, .02);
  dot(3.1, -4.3, .36); // eye
  shape([[3.6, -4.6], [4.9, -4.1], [3.6, -3.8]], 'k', .5, .02); // beak
  if (flying) wing(flap, false);
  else if (b.settle > .12) wing(-.5 + Math.sin(time * 40) * .3, false); // still folding them away
  else shape([[1.2, -3.4], [-2.4, -3.4], [-1, -2.2], [.8, -2.4]], 'k', .6, .02, true); // folded wing
  ctx.restore();
}
// ---------- wind ----------
// Now and then a gust crosses the street: a band of moving air. Hair and coats stream, the balloon tugs,
// people lean into it, and sometimes a hat goes. Its owner runs after it.
let gust = null, hats = [];
function gustLines(wd) { // one group of wind lines, each group laid out its own way
  const n = pickM([2, 2, 3]), gap = 9.5, lag = rnd(5, 16) * (Math.random() < .25 ? -.5 : 1); // one roomy gap for every group
  const lines = Array.from({ length: n }, (_, j) => ({
    dy: j * gap, dx: j * lag + rnd(-4, 4), len: rnd(.6, 1.2) * (1 - j * .1), // the lengths are what vary
    curl: Math.random() < .6 ? 1 : 0, // curls up and over the top, or runs out flat
    r: rnd(1.2, 2.1), tight: Math.random() < .5 }));
  if (!lines.some(l => l.curl)) pickM(lines).curl = 1; // every group gets at least one curl
  return { off: rnd(.2, .8) * wd, y: rnd(Hu * .15, Hu * .95), len: rnd(55, 95), n, ph: rnd(0, 6), lines };
}
function startGust() {
  if (!O.wind) return;
  const dir = Math.random() < .5 ? 1 : -1, wd = rnd(150, 210);
  gust = { dir, wd, x: dir > 0 ? -30 : Wu + 30, sp: rnd(150, 185), took: false,
    streaks: Array.from({ length: 4 }, () => gustLines(wd)),
    leaves: Array.from({ length: pickM([3, 4, 5]) }, () => ({ off: rnd(.1, .9) * wd, y: rnd(Hu * .3, Hu * .95), ph: rnd(0, 6), spin: rnd(4, 9) * (Math.random() < .5 ? -1 : 1), k: Math.random() < .3 ? 'k' : 'w', s: rnd(.8, 1.2) })) };
  gust.victim = null; // hats stay on: the wind only ruffles things
  gust.pop = Math.random() < .15; // and now and then the balloon goes with it
}
const hatOn = m => m.hat && !m.hatOff;
function wind(x) { // how hard it's blowing here, signed by its direction
  if (!gust) return 0;
  const u = (gust.x - x) * gust.dir / gust.wd;
  if (u <= 0 || u >= 1) return 0;
  return gust.dir * Math.sin(Math.PI * u) ** 1.5 * (.8 + .2 * Math.sin(time * 13 + x * .2));
}
function windStep(dt) {
  if (gust) {
    gust.x += gust.dir * gust.sp * dt;
    const v = gust.victim;
    if (v && !gust.took && hatOn(v) && Math.abs(wind(v.x)) > .6) { gust.took = true; blowHat(v); }
    const kid = gust.pop && members.find(m => m.balloon && Math.abs(wind(m.x)) > .6); // one balloon goes, not all of them
    if (kid) { gust.pop = false; letGo(kid); }
    if ((gust.x - (gust.dir > 0 ? Wu : 0)) * gust.dir > gust.wd + 40) gust = null;
  }
  for (const h of hats) { // tumbles while the wind has it, rolls, skids to a stop and settles the right way up
    const w = wind(h.x);
    h.vx += (w * 150 - h.vx) * dt * (h.z > 0 ? 2 : Math.abs(w) > .2 ? 1.4 : 3);
    h.vz *= 1 - Math.min(1, dt * 2);
    h.jv += (Math.abs(w) * 260 - 240) * dt; h.z += h.jv * dt;
    if (h.z <= 0) { h.z = 0; h.jv = Math.abs(h.jv) > 25 ? -h.jv * .35 : 0; }
    h.x += h.vx * dt; h.y += h.vz * VY * dt;
    if (h.x < 15 || h.x > Wu - 15) { h.x = clamp(h.x, 15, Wu - 15); h.vx *= -.3; }
    h.y = clamp(h.y, TOP, Hu - 10);
    const sp = Math.abs(h.vx);
    if (h.z > 0 || sp > 18) h.rot += (h.z > 0 ? h.spin : h.vx / 5) * dt;
    else h.rot += wrap(-h.rot) * Math.min(1, dt * 6);
    h.yaw += h.vx * .01 * dt;
  }
}
function blowHat(m) {
  const Rh = m.kid ? 5.1 : 5.4;
  m.hatOff = true;
  const h = { m, kind: m.hat, fill: m.hatFill, Rh, x: m.x, y: m.y + 1, z: -m.top - 4, vx: gust.dir * 60, vz: rnd(-12, 12), jv: 50, rot: 0, spin: gust.dir * rnd(6, 10), yaw: m.psiH, kind_: 'hat' };
  hats.push(h);
  m.act = { kind: 'startle', t: 0, dur: .7 }; m.gaze = null;
  if (Math.random() < .5) m.say = { text: pickM(['MY HAT!', 'OH!']), t: 1.2 };
  later(.6, () => { if (hats.includes(h)) m.chase = h; });
  later(.9, () => lookAt(h.x, h.y, 2.6, m));
}
let loose = []; // balloons on their way up and away
function letGo(kid) {
  if (!kid.balloon || !kid.bxy) return;
  kid.balloon = false;
  const b = { x: kid.bxy[0], y: kid.bxy[1], vx: 0, vy: -8, ph: rnd(0, 6), kid };
  loose.push(b);
  kid.act = { kind: 'startle', t: 0, dur: .8 }; kid.say = { text: pickM(['MY BALLOON!', 'NOOO']), t: 1.5 };
  later(1.2, () => { kid.owe = kid; }); // a spare in their pocket: they'll blow up a new one themselves
}
function looseStep(dt) {
  for (const b of loose) {
    b.vy = Math.max(-26, b.vy - 14 * dt); b.vx += (wind(b.x) * 70 + Math.sin(time * .9 + b.ph) * 7 - b.vx) * Math.min(1, dt * 1.5);
    b.x += b.vx * dt; b.y += b.vy * dt;
    for (const m of [b.kid].concat(members.filter(o => o.owe === b.kid))) if (!m.walking && !m.act && b.y > -20) m.gaze = { x: b.x, y: b.y, t: .3 }; // they watch it go
  }
  loose = loose.filter(b => b.y > -40);
}
function drawLoose(b) {
  pen(b.kid.id * 17 + Math.floor(time * 7));
  const sw = Math.sin(time * 2 + b.ph) * 1.5;
  line([[b.x, b.y + 5.6], [b.x + 1.2 + sw, b.y + 9], [b.x - .6 - sw, b.y + 13], [b.x + .5, b.y + 17]], .45);
  balloonShape(b.x, b.y, 1, Math.sin(time * 1.3 + b.ph) * .12);
}
function drawHat(h) {
  pen(h.m.id * 31 + Math.floor(time * 7));
  ctx.save(); ctx.translate(h.x, h.y); shadow(4.2 * (1 - Math.min(.6, h.z / 40)));
  ctx.translate(0, -h.z - .5 * h.Rh); ctx.rotate(h.rot);
  hatShape(h.kind, h.fill, 0, .8 * h.Rh, h.Rh, Math.cos(h.yaw), Math.sin(h.yaw));
  ctx.restore();
}
function brush(pts, w) { // a tapered stroke: a fine point at each end, fullest a little way in
  const n = pts.length, A = [], B = [];
  pts.forEach((q, i) => {
    const u = unit(pts[Math.max(0, i - 1)], pts[Math.min(n - 1, i + 1)]), t = i / (n - 1), ww = w * Math.sin(Math.PI * t ** .75) ** .8 / 2;
    A.push([q[0] - u[1] * ww, q[1] + u[0] * ww]); B.unshift([q[0] + u[1] * ww, q[1] - u[0] * ww]);
  });
  const P = A.concat(B); ctx.beginPath(); ctx.moveTo(...P[0]); P.forEach(q => ctx.lineTo(...q)); ctx.closePath(); ctx.fillStyle = INK_; ctx.fill();
}
// The curl at the front of a gust line: a squared-off spiral, up and back over the top, drawn in short straight goes
const CURL = [[1.4, -.75], [.9, -2.7], [-.8, -3], [-1.45, -2], [-.4, -1.2], [0, -1.9]],
  CURL_OPEN = [[1.5, -.9], [.6, -2.8], [-1.1, -2.4], [-.9, -1.1]]; // a looser one that stops after one turn
function drawGust(front) { // behind everyone: zigzag pen lines in twos and threes, some ending in a curl. In front: a few leaves
  if (!gust) return;
  if (front) return drawLeaves();
  const dir = gust.dir;
  gust.streaks.forEach((st, k) => {
    const x0 = gust.x - dir * st.off, f = Math.sin(Math.PI * st.off / gust.wd);
    if (f < .15) return;
    st.lines.forEach((ln, j) => {
      pen(k * 31 + j * 7 + Math.floor(time * 7));
      const seed = k * 17 + j * 5 + Math.round(st.ph * 10), L = st.len * .5 * (.55 + .45 * f) * ln.len;
      const y0 = st.y + ln.dy, hx = x0 - dir * ln.dx, pts = [];
      // the tail: short straight runs that kink up and down a little, mostly level, like a quick hand
      for (let d = 0, i = 0; d < L; i++) {
        d = Math.min(L, d + 4 + nth(seed + i) * 4.5);
        pts.push([hx - dir * (L - d), y0 + (i % 2 ? -1 : 1) * (.55 + nth(seed + i + 40) * .8) * (d < L ? 1 : 0)]);
      }
      pts.unshift([hx - dir * L, y0 + .3]);
      if (ln.curl) { const r = ln.r * (.8 + .25 * f); for (const [u, v] of ln.tight ? CURL : CURL_OPEN) pts.push([hx + dir * u * r, y0 + ln.curl * v * r]); }
      if (hx + 6 > -60 && hx - dir * L < Wu + 60) { // straight runs between the corners, not a smoothed curve: it should look angular
        const q = jit(pts, .025), P = [q[0]];
        for (let i = 1; i < q.length; i++) { const n = Math.max(1, Math.ceil(dist(q[i - 1], q[i]) / .9)); for (let t = 1; t <= n; t++) P.push([q[i - 1][0] + (q[i][0] - q[i - 1][0]) * t / n, q[i - 1][1] + (q[i][1] - q[i - 1][1]) * t / n]); }
        stroke(P, .85 * (.6 + .4 * f), false, false, u => .35 + .65 * Math.sin(Math.PI * u) ** .8); // fullest in the middle, tapering to fine ends
      }
    });
  });
}
function drawLeaves() {
  const dir = gust.dir;
  for (const lf of gust.leaves) { // a little almond with a vein down it, turning over as it goes
    const x = gust.x - dir * lf.off + Math.sin(time * 3 + lf.ph) * 6, y = lf.y + Math.sin(time * 2.3 + lf.ph) * 7 - Math.sin(Math.PI * lf.off / gust.wd) * 8;
    if (x < -10 || x > Wu + 10) continue;
    pen(Math.floor(lf.ph * 100) + Math.floor(time * 7));
    const a = time * lf.spin + lf.ph, fl = Math.cos(time * lf.spin * .7 + lf.ph), L = 3.4 * lf.s, Wd = 1.5 * lf.s * (.25 + .75 * Math.abs(fl));
    const R2 = (u, v) => [x + Math.cos(a) * u - Math.sin(a) * v, y + Math.sin(a) * u + Math.cos(a) * v], pts = [];
    for (let i = 0; i <= 6; i++) { const t = i / 6; pts.push(R2(-L + 2 * L * t, Math.sin(Math.PI * t) * Wd)); }
    for (let i = 5; i >= 1; i--) { const t = i / 6; pts.push(R2(-L + 2 * L * t, -Math.sin(Math.PI * t) * Wd)); }
    shape(pts, lf.k, .6, .03);
    if (lf.k === 'w') line([R2(-L * 1.3, 0), R2(L * .8, 0)], .45, .02);
  }
}
function leash(m) {
  if (!m.hand || !m.dog.collar) return;
  const H = m.hands || {}, R = H[1] || m.hand, L = H[-1] || R, u = m.swap ? Math.sin(Math.PI * clamp(m.swap.t / SWAP, 0, 1)) : 0;
  const held = (m.lh || 1) > 0 ? R : L, mid = [(R[0] + L[0]) / 2, (R[1] + L[1]) / 2];
  const a = [held[0] + (mid[0] - held[0]) * u, held[1] + (mid[1] - held[1]) * u], b = m.dog.collar, sag = Math.max(0, 22 - dist(a, b)) * .45 + .6;
  pen(m.id * 7 + Math.floor(time * 7));
  line([a, [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2 + sag], b], .8, .05);
  dot(b[0], b[1], .7);
}
function shadow(rx) { // a hatched patch of ground
  ctx.save(); ctx.beginPath(); ctx.ellipse(0, 0, rx, 2.1, 0, 0, 7); ctx.clip();
  if (RIM) ctx.globalAlpha = 0; // no edge round a shadow: it's still drawn (unseen), so the pen stays in step
  for (let x = -rx - 4; x < rx; x += 1.9) line([[x, 2.3], [x + 3.6, -2.3]], .42, .05);
  ctx.restore();
}
function speak(x, y, text, away = 0, light = false) { // a tick straight up from the head, the words on top; beside a balloon, they sit off to the other side
  pen(text.length * 13 + Math.floor(x));
  const size = Math.max(6, 9.5 / U); ctx.font = `600 ${size}px ${FONT}`;
  const tx = x + away * Math.max(0, ctx.measureText(text).width / 2 - 2.5); // the tick stays under the first (or last) letter
  if (light) INK_ = PAPER;
  line([[x, y - 2], [x + .15, y - 13]], .6, .05);
  INK_ = INK;
  handText(text, tx, y - 16.5, size, light);
}

// ---------- the queue ----------
let focusAt = null; // the person being dressed in the settings, by place in the line (0 = the front), or null
let holds = {}, roam = null, N, members, lead, trail, auto, time = 0, idleAll = 0, calm = 0, lastTgt = null; // calm: seconds since the leader was last sent somewhere new
const gd = (a, b) => Math.hypot(a[0] - b[0], (a[1] - b[1]) * .7); // spacing as the eye reads it, so a line coming towards you doesn't stack up

function trailPoint(d) {
  let prev = [lead.x, lead.y];
  for (let i = trail.length - 1; i >= 0; i--) {
    const q = trail[i], seg = gd(prev, q);
    if (seg >= d) { const f = d / (seg || 1); return [prev[0] + (q[0] - prev[0]) * f, prev[1] + (q[1] - prev[1]) * f]; }
    d -= seg; prev = q;
  }
  return prev;
}
const CAST = 12, KIDS = [3, 5]; // twelve people to choose from; two of them kids
function specOf(id) { const m = makePerson(id, KIDS.includes(id)), s = { id }; for (const k of SPEC) s[k] = m[k] == null ? '' : m[k]; s.with = ''; return s; } // a person, as settings
function build(at) { // at: {x, y, psi} to rebuild a line where it stands; otherwise it walks in from the left
  time = 0; idleAll = 0; calm = 0; jobs = []; beat = { small: 4, big: 18 }; lastTgt = null; bird = null; birds = []; gust = null; hats = []; loose = [];
  // No people at all, but a dog or a cat? Then each animal walks with someone you can't see: a little parade of them
  const nobody = Math.round(O.people) < 1;
  N = nobody ? clamp(Math.round(+O.dog || 0) + Math.round(+O.cat || 0), 1, 6) : clamp(Math.round(O.people), 1, CAST);
  let specs;
  if (Array.isArray(O.line) && O.line.length) { // people someone designed; anyone missing is made up as usual
    specs = O.line.slice(0, CAST).map((s, i) => Object.assign(specOf(s.id == null ? i : s.id), s));
    const used = new Set(specs.map(s => s.id));
    specs = specs.concat([...Array(CAST).keys()].filter(i => !used.has(i)).map(specOf));
  } else {
    const f = clamp(Math.round(O.first) || 0, 0, CAST - 1);
    specs = [f].concat([...Array(CAST).keys()].filter(i => i !== f)).map(specOf);
  }
  members = nobody ? Array.from({ length: N }, (_, i) => Object.assign(makePerson(i, false), { ghost: true, with: '' })) : specs.slice(0, N).map(s => makePerson(s.id, s.kid, s));
  lead = members[0];
  let acc = 0;
  members.forEach((m, i) => { if (i) acc += GAP; m.tdist = acc; });
  const psi = at ? at.psi : 0, c = Math.cos(psi), sn = Math.sin(psi);
  lead.x = at ? at.x : 12; lead.y = at ? at.y : Hu * .72;
  trail = [];
  const g1 = Math.hypot(c, sn * VY * .7) || 1; // laid out by the same measure people keep their spacing in (gd), so a line running up or down the page is long enough for everyone
  for (let D = acc + 3 * GAP; D >= 0; D -= 2) trail.push([lead.x - D / g1 * c, lead.y - D / g1 * sn * VY]);
  members.forEach(m => { [m.x, m.y] = trailPoint(m.tdist); m.psi = m.tpsi = m.psiH = psi; });
  // Up to three each of dogs, cats and balloons, one thing per person. Whoever was handed something gets it first;
  // the rest go to the usual people: balloons to the kids, dogs near the front, cats near the back. 'none' means hands off.
  const count = v => clamp(Math.round(+v || 0), 0, 3), want = { balloon: nobody ? 0 : count(O.balloon), dog: count(O.dog), cat: count(O.cat) }, got = { balloon: [], dog: [], cat: [] }, busy = new Set();
  // a balloon or a dog takes a hand; a cat just tags along, so a cat's person can be holding something too
  for (const k in got) for (const m of members) if (m.with === k && got[k].length < want[k] && !busy.has(m) && !got.cat.includes(m)) { got[k].push(m); if (k !== 'cat') busy.add(m); }
  const back = members.slice().reverse(), order = {
    balloon: back.filter(m => m.kid).concat(back.filter(m => !m.kid)),
    dog: members.filter((m, i) => i && !m.kid).concat([lead], members.filter(m => m.kid)),
    cat: back.filter(m => !m.kid).concat(back.filter(m => m.kid)) };
  for (const k in got) for (const m of order[k]) if (got[k].length < want[k] && !(k === 'cat' ? got.cat.includes(m) || m.with === 'none' : busy.has(m) || m.with)) { got[k].push(m); if (k !== 'cat') busy.add(m); }
  for (const k of ['cat']) if (got[k].length < want[k]) for (const m of order[k]) if (got[k].length < want[k] && !got[k].includes(m) && m.with !== 'none') got[k].push(m); // still short: anyone will do
  if (nobody) { // no people: each animal walks the line on its own, dogs first, the front one right on the cursor
    got.dog = members.slice(0, want.dog); got.cat = members.slice(want.dog, want.dog + want.cat);
  }
  members.forEach(m => { m.balloon = got.balloon.includes(m); });
  got.dog.forEach((o, k) => { o.dog = makeDog(101 + k * 13, o); o.dog.psi = o.dog.tpsi = psi; });
  got.cat.forEach((o, k) => { o.cat = makeCat(o, k); [o.cat.x, o.cat.y] = trailPoint(o.tdist + 9); o.cat.psi = o.cat.tpsi = psi; });
  holds = { dog: got.dog.map(m => m.id), cat: got.cat.map(m => m.id), balloon: got.balloon.map(m => m.id) };
  roam = null;
  auto = at ? { on: !ptrPx, wait: 3, go: null } : { on: true, wait: 0, go: [Wu * rnd(.25, .4), Hu * .72] };
}
// ---------- wandering off ----------
// Leave the cursor still long enough and the line comes apart. People go for a stroll: some on their own, some in twos
// or threes; some with their hands in their pockets. They walk side by side, never through each other, and when they
// stop they stand together a little while, turned to one another, as if chatting. A loner sometimes wanders over to
// join a group. Move the cursor again and everyone heads back to their place in the line.
const ROOM = 21, DEEP = 32; // personal space on screen: this far apart side to side, unless this far apart front to back
function startRoam() {
  roam = { groups: [] };
  for (let i = 0; i < N;) { // walk down the line pairing up neighbours, now and then three together, or not
    const r = Math.random(), k = i + 2 < N && r < .15 ? 3 : i + 1 < N && r < .6 ? 2 : 1, who = members.slice(i, i + k);
    roam.groups.push({ who, goal: null, wait: rnd(.3, 2) + i * .3, pace: pickM([.45, .55, .65]), side: Math.random() < .5 ? 1 : -1 });
    i += k;
  }
  for (const m of members) { m.pockets = Math.random() < .4; m.hold = -1; if (m.act && m.act.kind !== 'blow') m.act = null; }
}
function endRoam() { roam = null; calm = 0; for (const m of members) { m.pockets = false; m.hold = -1; } }
const seenP = () => members.filter(m => !m.ghost);
// Somewhere to go: a spot with room around it, away from the other groups. Sometimes (on your own) over to join a group
// that's stood chatting, at its open end.
function roamGoal(g) {
  const a = g.who[0], others = roam.groups.filter(o => o !== g && !o.who[0].ghost);
  if (g.who.length === 1 && !a.ghost && Math.random() < .35) {
    const host = others.find(o => !o.goal && o.who.length < 3 && !o.joining);
    if (host) { const xs = host.who.map(m => m.x), y = host.who[0].y, sd = Math.random() < .5 ? -1 : 1; host.joining = g; g.join = host; return [clamp((sd < 0 ? Math.min(...xs) : Math.max(...xs)) + sd * ROOM * 1.1, 20, Wu - 20), clamp(y, Math.max(TOP, Hu * .3), Hu - 12)]; }
  }
  let best = null, bestD = -1;
  for (let k = 0; k < 8; k++) { // try a few, keep the one with the most room
    const c = [clamp(a.x + rnd(-180, 180), 24, Wu - 24), clamp(a.y + rnd(-70, 70), Math.max(TOP, Hu * .3), Hu - 12)];
    let dmin = 1e9; for (const o of others) for (const m of o.who) { const t = o.goal || [m.x, m.y]; dmin = Math.min(dmin, Math.abs(t[0] - c[0]) + Math.abs(t[1] - c[1]) * 1.5); }
    if (dmin > bestD) { bestD = dmin; best = c; }
  }
  return best;
}
function roamStep(dt) {
  const B = colliders(), face = (m, x, y) => { m.tpsi = Math.atan2((y - m.y) / VY, x - m.x); };
  for (const g of roam.groups) {
    const [a] = g.who;
    let vx = 0, vz = 0;
    if (!g.goal) { // stood about
      g.wait -= dt;
      if (g.join && g.join.goal) g.join = null;
      if (g.wait <= 0 && !g.joining) { if (g.join) { g.join.joining = null; g.join = null; } g.goal = roamGoal(g); }
    } else { // off somewhere, unhurried
      const dx = g.goal[0] - a.x, dz = (g.goal[1] - a.y) / VY, d = Math.hypot(dx, dz);
      if (d < 2) { g.goal = null; g.wait = g.join ? rnd(7, 12) : g.who.length > 1 ? rnd(5, 10) : rnd(1.5, 5); if (g.join) g.join.wait = Math.max(g.join.wait, g.wait); }
      else { const sp = SPEED * g.pace * Math.min(1, d / 12); vx = dx / d * sp; vz = dz / d * sp; [vx, vz] = avoid(a, vx, vz, B); }
    }
    move(a, vx, vz, dt);
    // the others keep alongside: side by side across the screen, a good step apart, so nobody walks through anybody
    g.who.slice(1).forEach((b, k) => {
      const off = (k === 0 ? g.side : -g.side) * ROOM, tx = a.x + off, ty = a.y;
      const dx = tx - b.x, dz = (ty - b.y) / VY, d = Math.hypot(dx, dz);
      let wx = 0, wz = 0;
      if (d > .8 && (a.walking || d > 3)) { const sp = Math.min(SPEED * 1.2, d * 2.6); wx = dx / d * sp; wz = dz / d * sp; [wx, wz] = avoid(b, wx, wz, B); }
      move(b, wx, wz, dt);
    });
    // stood together: everyone turns in to the middle of the group, the way people do when they're talking
    const near = g.join && !g.goal ? g.who.concat(g.join.who) : g.joining && !g.joining.goal ? g.who.concat(g.joining.who) : g.who;
    if (!g.goal && near.length > 1 && near.every(m => !m.walking)) {
      const cx = near.reduce((s, m) => s + m.x, 0) / near.length, cy = near.reduce((s, m) => s + m.y, 0) / near.length;
      for (const m of g.who) if (!m.act) face(m, cx, cy + 6);
    }
    for (const m of g.who) { m.x = clamp(m.x, 10, Wu - 10); m.y = clamp(m.y, TOP, Hu - 8); }
  }
  spaceOut(dt);
}
// Nobody stands in anyone else's drawing: if two people are closer than ROOM side to side and DEEP front to back, they
// ease apart sideways (front to back a little too), so on screen there's always a clear gap between them.
function spaceOut(dt) {
  const P = seenP();
  for (let it = 0; it < 2; it++) for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) {
    const a = P[i], b = P[j], dx = b.x - a.x, dy = b.y - a.y, ox = ROOM - Math.abs(dx), oy = DEEP - Math.abs(dy);
    if (ox <= 0 || oy <= 0) continue;
    const sx = Math.sign(dx) || (i % 2 ? 1 : -1), k = Math.min(ox, 70 * dt) * .5;
    a.x -= sx * k; b.x += sx * k;
    if (oy < 8) { const sy = Math.sign(dy) || 1, ky = Math.min(oy, 20 * dt) * .25; a.y -= sy * ky; b.y += sy * ky; }
  }
}
// ---------- bodies ----------
// Everyone has a footprint. Walkers steer round what's ahead of them; anyone who still overlaps gets nudged apart,
// the leader hardest to budge. A real shove gets a word.
const RY = 1.7; // footprints are measured on the ground, so depth counts for more
const all = () => members.filter(m => !m.ghost).concat(members.filter(m => m.dog).map(m => m.dog), cats()); // everyone you can see
function colliders() {
  const out = [];
  for (const m of members) {
    const w = m === lead ? .15 : 1;
    if (!m.ghost) out.push({ e: m, ox: 0, oy: 0, r: m.kid ? 3.6 : 4.4, w, own: m });
    // the animals are long and drawn side-on, so each gets two circles along its body, rump and chest, not one in the middle
    const body = (e, fs, r, w) => { for (const f of fs) out.push({ e, ox: f * Math.cos(e.psi), oy: f * Math.sin(e.psi) * VY, r, w, own: m }); };
    if (m.dog) body(m.dog, [-3.5, 4.5], 4.6, .8);
    if (m.cat && !m.cat.perch && m.cat.mode !== 'curl') body(m.cat, [-3, 4], 3.4, .6);
  }
  return out;
}
function avoid(m, vx, vz, B) {
  const sp = Math.hypot(vx, vz); if (sp < 1) return [vx, vz];
  const i = members.indexOf(m), dx = vx / sp, dy = vz / sp; // direction on the ground (x, depth)
  let sx = 0, sy = 0;
  for (const b of B) {
    if (b.own === m || b.e === m) continue;
    const j = members.indexOf(b.own); if (!roam && i >= 0 && Math.abs(j - i) === 1) continue; // the ones either side of you in the line don't count (out for a stroll, everyone does)
    const rx = b.e.x + b.ox - m.x, ry = (b.e.y + b.oy - m.y) * RY, along = rx * dx + ry * dy, lat = -rx * dy + ry * dx;
    if (along <= 0 || along > 30) continue;
    const need = 4.4 + b.r + 3;
    if (Math.abs(lat) >= need) continue;
    const k = (1 - along / 30) * (need - Math.abs(lat)) / need * sp * 1.4, sgn = lat > 0 ? -1 : 1;
    sx += -dy * sgn * k; sy += dx * sgn * k;
  }
  return [vx + sx, vz + sy / RY * 1.6];
}
function collide(dt) {
  const B = colliders();
  for (let it = 0; it < 3; it++) for (let i = 0; i < B.length; i++) for (let j = i + 1; j < B.length; j++) {
    const a = B[i], b = B[j]; if (a.e === b.e) continue;
    if (a.own === b.own && (a.e.kind === 'dog' || b.e.kind === 'dog') && (a.e.kind === 'person' || b.e.kind === 'person')) continue; // a dog on its lead may brush its owner; nothing else walks through anyone
    const weaving = (x, y) => x.e.kind === 'cat' && x.e.mode === 'weave' && y.e === x.e.owner;
    if (weaving(a, b) || weaving(b, a)) continue; // a cat circling its person's ankles brushes past them; shoving it off every frame made it judder and slide
    const dx = b.e.x + b.ox - a.e.x - a.ox, dy = (b.e.y + b.oy - a.e.y - a.oy) * RY, d = Math.hypot(dx, dy), o = a.r + b.r - d;
    if (o <= 0) continue;
    // w is how readily each gives way. Person against person, as set. A cat or a dog against a person: the animal does nearly
    // all the moving (people are heavy); the person gives only a touch, and if they do, they step it (see below), never slide
    let wa = a.w, wb = b.w; const pa = a.e.kind === 'person', pb = b.e.kind === 'person';
    if (pa !== pb) { if (pa) { wa = .06; wb = 1; } else { wa = 1; wb = .06; } }
    const nx = d > .01 ? dx / d : 1, ny = d > .01 ? dy / d : 0, t = wa + wb, ka = o * wa / t * .5, kb = o * wb / t * .5;
    a.e.x -= nx * ka; a.e.y -= ny * ka / RY; b.e.x += nx * kb; b.e.y += ny * kb / RY;
    a.e.shove += ka; b.e.shove += kb;
    if (a.e.walking && kb > .25) b.e.by = a.e; if (b.e.walking && ka > .25) a.e.by = b.e;
  }
  for (const e of all()) {
    e.cool = Math.max(0, e.cool - dt);
    if (e.shove > .02) { e.ph = (e.ph + e.shove / 20) % 1; e.wk = Math.max(e.wk, Math.min(.6, e.shove * 5)); }
    if (e.by && e.shove > .6 && !e.say && !e.cool) { // a bump: they turn and look; only a hard one, when it's quiet, gets a word
      if (e.shove > 1 && !talking()) e.say = { text: e.kind === 'dog' ? 'YIP' : e.kind === 'cat' ? 'MRRP' : pickM(['OOF', 'SORRY', 'OI', 'MIND OUT', 'EXCUSE ME']), t: 1.3 };
      e.cool = 8; e.jv = e.kind === 'dog' || e.kind === 'cat' ? 20 : 0;
      if (e.kind === 'person') { e.act = { kind: 'look', t: 0, dur: 1.4, dir: 0 }; e.tpsi = Math.atan2((e.by.y - e.y) / VY, e.by.x - e.x); }
    }
    e.shove = 0; e.by = null;
  }
}
function dogStep(d, dt) {
  const o = d.owner, B = colliders();
  d.cool2 = Math.max(0, d.cool2 - dt);
  // the line has stood still a while: off the lead. It moves again: a whistle, and back it comes
  if (O.offLead && d.state === 'lead' && calm > 6 + (1 - d.pe.energy) * 6 && !d.cool2 && !o.walking && !d.stay) { // it sits a bit first
    d.state = 'free'; d.mode = 'run'; d.goal = null; if (Math.random() < .1 + .5 * d.pe.energy) zoomies(d); if (Math.random() < .2 && !talking()) o.say = { text: pickM(['GO ON THEN', 'OFF YOU GO']), t: 1.4 };
    if (!bird && Math.random() < .6) spawnBird(d);
  }
  if (d.state === 'free' && calm === 0) { d.state = 'return'; if (Math.random() < .5) o.say = { text: 'FWEET!', t: 1.3 }; o.act = { kind: 'whistle', t: 0, dur: 1.1 }; }
  if (d.state === 'return' && Math.hypot(d.x - o.x, (d.y - o.y) / VY) < 15) { d.state = 'lead'; d.cool2 = 7; d.jv = 16; if (Math.random() < .55) d.shk = SHK; } // back from a run: a good shake

  const c = Math.cos(o.psi), s = Math.sin(o.psi), near = Math.abs(c) > .25 ? Math.sign(c) : (d.near || 1); // the side of the owner nearer to you
  d.near = near;
  let tx, ty, sp, stride = 13;
  if (d.state === 'free') [tx, ty, sp] = play(d, dt);
  else {
    d.t -= dt;
    if (d.ownerWas && !o.walking) { d.t = Math.min(d.t, rnd(.5, 1)); d.stay = Math.random() < .2 + .5 * d.pe.settle; } // the owner's stopped: time to decide whether to sit; some waits it stays on the lead and settles
    d.ownerWas = o.walking;
    if (d.t <= 0) {
      // waiting with its owner it mostly settles: sits, or sniffs where it stands; only now and then wanders to a new spot
      d.t = rnd(3, 6); d.sniff = 0; const r = Math.random();
      if ((d.sitFor > 0 || d.lieFor > 0) && roomAt(d, d.x, d.y) < 1) restSpot(d); // crowded where it lies: gets up and finds more room
      const sitR = .3 + .4 * d.pe.settle, sniffR = sitR + .12 + .3 * d.pe.nose;
      if (o.still > 5 && d.stay && (r < .4 + .5 * d.pe.settle || d.lieA > .5 && r < .9)) { d.lieFor = d.t = rnd(8, 15); d.sitFor = 0; if (d.lieA < .5) restSpot(d); } // a long wait: it lies down, somewhere with room
      else if (r < sitR) { d.sitFor = d.t = rnd(4, 8); d.lieFor = 0; if (d.lieA < .5) restSpot(d); }
      else if (r < sniffR) d.sniff = d.t = rnd(1.5, 3);
      else if (r < .9) { d.shk = SHK; d.t = SHK + .5; }
      else d.off = [rnd(0, 10), rnd(7, 11)];
    }
    if (o.walking || d.state !== 'lead') d.bed = null;
    if (o.walking || d.state !== 'lead' || d.shk) d.sitFor = d.lieFor = 0; else { d.sitFor = Math.max(0, d.sitFor - dt); d.lieFor = Math.max(0, d.lieFor - dt); }
    const off = o.ghost && (o.walking || d.state === 'return') ? [0, 0] : o.walking || d.state === 'return' ? [8, 9 * near] : [d.off[0], d.off[1] * near]; // with no people, it's the one on the cursor's trail
    tx = o.x + off[0] * c - off[1] * s; ty = o.y + (off[0] * s + off[1] * c) * VY;
    sp = d.state === 'return' ? 125 : SPEED * 1.7;
  }
  if (d.shk > 0) { d.shk = Math.max(0, d.shk - dt); if (!(d.state === 'lead' && o.walking)) { tx = d.x; ty = d.y; } else d.shk = 0; } // shaking: stands still for it
  if (d.state === 'free' && sp > 0) sp *= .8 + .45 * d.pe.energy; // a bouncy dog runs faster
  if (sp > 60) stride = sp > 140 ? 30 : 24;
  d.str = stride;
  const dx = tx - d.x, dz = (ty - d.y) / VY, dd = Math.hypot(dx, dz);
  let vx = 0, vz = 0;
  if (dd > 1.2) { const v = Math.min(sp, dd * 3.5); vx = dx / dd * v; vz = dz / dd * v; if (d.state !== 'lead') [vx, vz] = avoid(d, vx, vz, B); }
  { // a running dog curves round to a new heading rather than snapping to it
    const cur = Math.hypot(d.vx, d.vz), want = Math.hypot(vx, vz);
    if (cur > 15 && want > 15 && d.state !== 'lead') { // on the lead it just keeps at its owner's side
      // it slows into a sharp turn, and near its goal it slows enough that its turning circle fits (no orbiting the spot)
      const zm = d.mode === 'zoom' && d.state === 'free', tr = zm ? 9 : 5, a0 = Math.atan2(d.vz, d.vx), off = wrap(Math.atan2(vz, vx) - a0), turn = clamp(off, -tr * dt, tr * dt), a1 = a0 + turn;
      const v = Math.min(want * Math.max(zm ? .6 : .2, Math.cos(off)), zm ? 999 : 2 * dd + 3); // turning circle never wider than the distance left
      vx = Math.cos(a1) * v; vz = Math.sin(a1) * v;
    }
  }
  move(d, vx, vz, dt, stride);
  d.x = clamp(d.x, 12, Wu - 12); d.y = clamp(d.y, TOP - 6, Hu - 8);
  if (d.state === 'lead') {
    const lx = d.x - o.x, lz = (d.y - o.y) / VY, ll = Math.hypot(lx, lz); // the lead: never more than 18 away
    if (ll > 18) { d.x = o.x + lx / ll * 18; d.y = o.y + lz / ll * 18 * VY; } // pulled along: gaitSync() counts the extra steps
    if (o.walking) d.sniff = 0; else d.sniff = Math.max(0, d.sniff - dt);
    if (!d.walking && (o.walking || d.sitA > .3 || d.lieA > .3)) d.tpsi = o.tpsi;
  }
  if (d.state === 'free' && d.mode === 'stare' && bird) d.tpsi = Math.atan2((bird.y - d.y) / VY, bird.x - d.x);
  ease(d, 'psi', d.tpsi, 40, dt); d.psiV = clamp(d.psiV, -6, 6); pivot(d, dt, 5 * DOGS); // turns round smoothly, never faster than a small dog can
  if (d.state !== 'lead') d.sitFor = d.lieFor = 0;
  d.sitA += ((d.sitFor > 0 && !d.walking ? 1 : 0) - d.sitA) * Math.min(1, dt * (d.sitFor > 0 ? 4 : 9));
  d.lieA += ((d.lieFor > 0 && !d.walking ? 1 : 0) - d.lieA) * Math.min(1, dt * (d.lieFor > 0 ? 2.2 : 8));
  d.lieT = d.lieA > .9 ? d.lieT + dt : 0;
  if (d.say) { d.say.t -= dt; if (d.say.t <= 0) d.say = null; }
  if (d.jv || d.z > 0) { d.jv -= 280 * dt; d.z += d.jv * dt; if (d.z <= 0) { d.z = 0; d.jv = 0; } }
}
// Animals settling down (sitting, lying, washing) pick a spot with room round it, so two dogs never end up lying
// nose to tail in a heap. 1 or more: a clear gap from every other dog and cat on screen; less: crowded.
function roomAt(e, x, y) {
  let r = 9;
  for (const o of members.filter(m => m.dog).map(m => m.dog).concat(cats())) if (o !== e) { const [ox, oy] = o.bed || [o.x, o.y]; r = Math.min(r, Math.max(Math.abs(ox - x) / 24, Math.abs(oy - y) / 11)); } // where the others are settling, if they are
  return r;
}
const REST_SPOTS = [[8, 7], [2, 9], [10, 3], [-4, 9], [13, 9], [-2, 13], [6, 14], [15, 3], [-7, -7], [7, -9], [-9, 3], [0, -11], [0, 17], [8, 15], [-8, 15], [4, -15], [-6, -14], [14, 11], [-14, 8]]; // all within the lead
function restSpot(d) { // on the lead: the spot near its owner with the most room
  const o = d.owner, c = Math.cos(o.psi), s = Math.sin(o.psi), near = d.near || 1;
  let best = d.off, bs = -1;
  for (const [f, l] of [d.off].concat(REST_SPOTS)) { const x = o.x + f * c - l * near * s, y = o.y + (f * s + l * near * c) * VY, r = Math.min(1.5, roomAt(d, x, y)) - Math.hypot(f - 8, l - 7) * .004; if (r > bs) { bs = r; best = [f, l]; } }
  d.off = best; d.bed = [o.x + best[0] * c - best[1] * near * s, o.y + (best[0] * s + best[1] * near * c) * VY];
}
function zoomies(d) { // a burst of mad figure-eights round one spot
  d.mode = 'zoom'; d.mt = rnd(2.6, 3.8); d.zt = 0; d.zd = Math.random() < .5 ? 1 : -1;
  d.zc = [clamp(d.x + rnd(-20, 20), 70, Wu - 70), clamp(d.y + rnd(10, 30), Hu * .35, Hu - 40)];
}
function play(d, dt) { // running about: dash somewhere, sniff, spot a bird, freeze, charge
  d.mt -= dt;
  const groundBird = bird && bird.state === 'ground';
  if (d.mode === 'zoom') {
    d.zt += dt; if (d.mt <= 0) { d.mode = 'sniff'; d.mt = rnd(.8, 1.4); d.goal = null; if (Math.random() < .5) d.shk = SHK; }
    const t = d.zt + .4, w = 2.9;
    return [d.zc[0] + 46 * Math.sin(w * t) * d.zd, d.zc[1] + 20 * Math.sin(2 * w * t) * VY, 160];
  }
  if ((d.mode === 'run' || d.mode === 'sniff') && groundBird && Math.random() < dt * 1.2 && Math.hypot(bird.x - d.x, (bird.y - d.y) / VY) > 110) { // spots one far off: freezes, then sprints
    d.mode = 'stare'; d.mt = rnd(.6, 1.1); d.goal = null;
  }
  if (d.mode === 'run') {
    if (!d.goal) { d.goal = [clamp(d.owner.x + rnd(-140, 140), 25, Wu - 25), clamp(d.owner.y + rnd(18, 85), Hu * .3, Hu - 15)]; d.spd = rnd(65, 100); }
    if (Math.hypot(d.goal[0] - d.x, (d.goal[1] - d.y) / VY) < 5) {
      d.goal = null;
      if (groundBird && Math.random() < .75) { d.mode = 'stare'; d.mt = rnd(1.5, 2.5); }
      else if (Math.random() < .2) { d.shk = SHK; d.mode = 'sniff'; d.mt = SHK + .2; }
      else if (Math.random() < .1) zoomies(d);
      else if (cats().some(c => c.mode !== 'perch') && time > (d.catT || 0) && Math.random() < .3) { d.mode = 'chaseCat'; d.prey = cats().filter(c => c.mode !== 'perch').sort((a, b) => gdist(a, d) - gdist(b, d))[0]; d.catT = time + rnd(25, 40); } // not every time: the cat needs a rest
      else { if (!bird && Math.random() < .15) spawnBird(d); d.mode = Math.random() < .6 ? 'sniff' : 'run'; d.mt = rnd(.8, 2); }
    }
    return d.goal ? [d.goal[0], d.goal[1], d.spd] : [d.x, d.y, 0];
  }
  if (d.mode === 'chaseCat') { // after the cat, until it's up somewhere out of reach; then a bark at it
    const c = cats().includes(d.prey) ? d.prey : null;
    if (!c) { d.mode = 'run'; return [d.x, d.y, 0]; }
    if (c.mode !== 'flee' && c.mode !== 'perch' && !catFlee(c)) { d.mode = 'run'; return [d.x, d.y, 0]; }
    if (c.mode === 'perch') { d.mode = 'bark'; d.mt = 1.6; d.say = { text: 'WOOF', t: 1 }; d.jv = 22; d.tpsi = Math.atan2((c.y - d.y) / VY, c.x - d.x); return [d.x, d.y, 0]; }
    return [c.x, c.y, 150];
  }
  if (d.mode === 'sniff') { if (d.mt <= 0) { d.mode = groundBird ? 'stare' : 'run'; d.mt = rnd(1.5, 2.5); } return [d.x, d.y, 0]; }
  if (d.mode === 'stare') { if (!groundBird) d.mode = 'run'; else if (d.mt <= 0) d.mode = 'chase'; return [d.x, d.y, 0]; }
  if (d.mode === 'chase') {
    if (!groundBird) { d.mode = 'bark'; d.mt = 1.1; d.say = { text: 'WOOF', t: 1 }; d.jv = 22; lookAt(d.x, d.y, 1.6); return [d.x, d.y, 0]; }
    return [bird.x, bird.y, Math.hypot(bird.x - d.x, (bird.y - d.y) / VY) > 80 ? 175 : 125]; // flat out while it's far, then the last dash
  }
  if (d.mt <= 0) d.mode = 'run';
  return [d.x, d.y, 0];
}
function move(m, dvx, dvz, dt, stride = m.gt ? m.gt.stride : STRIDE) {
  const k = Math.min(1, dt * 9); // the wish to move eases in first, then the body follows it: speed builds and fades on an S-curve
  const four = m.kind === 'dog' || m.kind === 'cat', want = Math.hypot(dvx, dvz);
  if (four && want > 4) { // four legs go where the body points: facing well off the way it wants to go, it turns first (on its feet), then sets off
    const off = wrap(Math.atan2(dvz, dvx) - m.psi), f = clamp((Math.cos(off) + .3) / 1.3, .1, 1);
    m.tpsi = Math.atan2(dvz, dvx); dvx *= f; dvz *= f;
  }
  m.ax = (m.ax || 0) + (dvx - (m.ax || 0)) * k; m.az = (m.az || 0) + (dvz - (m.az || 0)) * k;
  m.vx += (m.ax - m.vx) * k; m.vz += (m.az - m.vz) * k;
  m.x += m.vx * dt; m.y += m.vz * VY * dt;
  const s = Math.hypot(m.vx, m.vz);
  if (!four) { // four-legged steps are counted from where the animal actually got to: see gaitSync()
    m.wk += (clamp(s / 18, 0, 1) - m.wk) * Math.min(1, dt * 7);
    m.ph = (m.ph + s * dt / (stride * Math.max(.45, m.wk))) % 1;
  }
  m.walking = s > 4;
  if (s > 7 && !(four && want > 4)) m.tpsi = Math.atan2(m.vz, m.vx); // a near-stop's direction is mostly noise: don't turn on it
}
function pivot(m, dt, r) { // turning round on the spot is done with the feet: the paws step it round, never a swivel on the ground
  const tv = Math.abs(m.psiV || 0) * r; // how fast the ends of the body are swinging round
  if (tv < 1.5 || m.sitA > .5 || m.lieA > .5) return;
  m.ph = (m.ph + tv * dt / (m.str * .55)) % 1;
  m.wk = Math.max(m.wk, Math.min(.6, tv / 18));
}
function ready(m, wants, dt) { // stood a while? wait your turn, then a short gathering dip before the first step
  if (m.walking) { m.hold = 0; return true; }
  if (m.hold === -1) { if (m.still > 2) m.hold = 0; return true; } // released: off you go
  if (m.still < .4) return true; // only just stopped: free to shuffle up
  if (m.hold > 0) { m.hold -= dt; if (m.hold <= 0) { m.hold = -1; m.dipV -= 3; return true; } return false; }
  if (wants) m.hold = m === lead ? .12 : rnd(.04, .07);
  return false;
}
function spring(m, dt) { // the dip follows a little spring, so a stop overshoots and settles
  const was = m.wasWalking; m.wasWalking = m.walking;
  m.still = m.walking ? 0 : m.still + dt; m.walkT = m.walking ? (m.walkT || 0) + dt : 0;
  if (was && !m.walking) m.dipV += 4.5;
  const target = m.hold > 0 ? 1 : 0;
  m.dipV += ((target - m.dip) * 210 - m.dipV * 15) * dt; m.dip += m.dipV * dt;
}
let lastSay = -99;
function hush() { // runs after everyone's had their chance to speak this frame; at most one new line every so often
  const quiet = [0, 22, 11, 5][clamp(Math.round(O.chatter), 0, 3)];
  for (const e of all()) if (e.say && !e.say.seen) {
    e.say.seen = true;
    if (!quiet || !e.say.must && time - lastSay < quiet) e.say = null; else lastSay = time;
  }
}
function ease(o, k, to, K, dt) { // an angle that follows its target on a critically damped spring: no snap at the start, no overshoot
  const v = k + 'V', D = 2 * Math.sqrt(K);
  const w = o[v] || 0;
  o[v] = w + (wrap(to - o[k]) * K - w * D) * Math.min(dt, .03);
  o[k] = wrap(o[k] + o[v] * dt);
}
function finish(m, a) { // what happens when an act ends, or gets cut short
  if (a.kind === 'stoop') { if (a.hat) { hats = hats.filter(o => o !== a.hat); m.hatInHand = true; } if (m.walking) { m.hatInHand = false; m.hatOff = false; } else m.act = { kind: 'donhat', t: 0, dur: .8 }; }
  else if (a.kind === 'donhat') { m.hatInHand = false; m.hatOff = false; if (!talking() && Math.random() < .3) m.say = { text: 'PHEW', t: 1 }; }
  else if (a.kind === 'blow' && a.kid) { a.kid.balloon = true; m.owe = null; if (!talking() && Math.random() < .5) m.say = { text: pickM(['YAY', 'TA-DA']), t: 1.2 }; }
}
const SWAP = .6; // seconds to pass the lead from one hand to the other
function behave(m, dt) {
  // The lead goes in the hand on the dog's side. When the dog ends up on the other side (they've turned round), it's
  // passed across: both hands meet in front, it changes hands halfway, and the arms go back.
  const d = m.dog;
  if (d && d.state === 'lead' && !m.ghost && !m.swap && (d.near || 1) !== (m.lh || 1)) m.swap = { t: 0, to: d.near || 1 };
  if (m.swap) { m.swap.t += dt; if (m.swap.t > SWAP / 2) m.lh = m.swap.to; if (m.swap.t >= SWAP) m.swap = null; }
  spring(m, dt);
  if (m.gaze) { m.gaze.t -= dt; if (m.gaze.t <= 0) m.gaze = null; }
  if (m.say) { m.say.t -= dt; if (m.say.t <= 0) m.say = null; }
  if (m.jv || m.z > 0) { m.jv -= 280 * dt; m.z += m.jv * dt; if (m.z <= 0) { m.z = 0; m.jv = 0; } }
  if (m.act) {
    const a = m.act; a.t += dt;
    if (a.kind === 'stoop' && a.hat && a.t > a.dur * .52) { hats = hats.filter(o => o !== a.hat); a.hat = null; m.hatInHand = true; } // got it
    if (a.kind === 'blow' && a.t > 3.9 && a.kid && a.kid !== m) { const k = a.kid; if (!k.walking) { k.tpsi = Math.atan2((m.y - k.y) / VY, m.x - k.x); if (!k.act) k.act = { kind: 'reach', t: 0, dur: 1.2 }; } m.tpsi = Math.atan2((k.y - m.y) / VY, k.x - m.x); }
    if (a.t > a.dur) { m.act = null; m.next = rnd(5, 12); finish(m, a); }
  }
  if (m.walking && m.act && !['startle', 'whistle', 'stoop', 'donhat', 'blow'].includes(m.act.kind)) { const a = m.act; m.act = null; finish(m, a); }
  if (m.walking) m.gaze = null;
  if (m.owe && !m.walking && !m.act && m.still > 1.2 && !m.owe.walking) { m.act = { kind: 'blow', t: 0, dur: 3.95, kid: m }; m.gaze = null; } // three puffs, a knot, and it's theirs
  if (!m.walking && !m.act) { m.next -= dt; if (m.next <= 0) { const a = ['look', 'look', 'tap', 'watch']; if (m.phone) a.push('phone', 'phone', 'phone'); m.act = { kind: pickM(a), t: 0, dur: rnd(2, 4.5), dir: Math.random() < .5 ? -1 : 1 }; } }
  m.look = m.act && m.act.kind === 'look' ? m.act.dir * 1.5 : 0;
  ease(m, 'psi', m.tpsi, 55, dt);
  let head = m.act && m.act.kind === 'startle' ? Math.PI / 2 : m.tpsi + m.look;
  if (m.gaze && !m.walking && (!m.act || m.act.kind === 'look')) head = m.tpsi + clamp(wrap(Math.atan2((m.gaze.y - m.y) / VY, m.gaze.x - m.x) - m.tpsi), -1.7, 1.7);
  ease(m, 'psiH', head, 110, dt);
}
function step(dt) {
  time += dt;
  const still = O.wander > 0 && ptrPx && !auto.on && performance.now() - ptrT > O.wander * 1000;
  if (!paused) { if (still && !roam) startRoam(); else if (!still && roam) endRoam(); } // paused: whatever they're doing, they stay put
  if (paused && roam) { for (const m of members) { move(m, 0, 0, dt); behave(m, dt); } return animals(dt); }
  if (roam) { roamStep(dt); for (const m of members) behave(m, dt); return animals(dt); }
  let tgt = ptrPx && [ptrPx[0] / U, ptrPx[1] / U];
  if (auto.on) {
    auto.wait -= dt;
    if (auto.wait <= 0 && !auto.go) auto.go = [rnd(Wu * .2, Wu * .8), rnd(Hu * .35, Hu * .85)];
    tgt = auto.go;
  }
  if (paused) tgt = null;
  if (tgt && (!lastTgt || Math.hypot(tgt[0] - lastTgt[0], tgt[1] - lastTgt[1]) > 6)) { lastTgt = tgt.slice(); calm = 0; } else calm += dt;
  const L = lead;
  let dvx = 0, dvz = 0;
  if (tgt) {
    const dx = tgt[0] - L.x, dz = (tgt[1] - L.y) / VY, d = Math.hypot(dx, dz);
    if (d > 1.5) { const s = SPEED * Math.min(1, d / 16); dvx = dx / d * s; dvz = dz / d * s; }
    else if (auto.on && auto.go) { auto.go = null; auto.wait = Math.random() < .45 ? rnd(8, 12) : rnd(2.5, 4.5); }
  }
  if (dvx || dvz) [dvx, dvz] = avoid(L, dvx, dvz, colliders());
  if (!ready(L, !!(dvx || dvz), dt)) dvx = dvz = 0;
  move(L, dvx, dvz, dt);
  L.x = clamp(L.x, 10, Wu - 10); L.y = clamp(L.y, TOP, Hu - 8);
  const last = trail[trail.length - 1];
  if (dist(last, [L.x, L.y]) > 1.5) { odo += gd(last, [L.x, L.y]); trail.push([L.x, L.y]); }
  while (trail.length > (N + 6) * GAP + 60) trail.shift();

  const B = colliders();
  for (let i = 1; i < N; i++) {
    const m = members[i];
    if (m.chase) { // after the hat: over to it, scoop it up, back into line
      const h = m.chase, hx = h.x - m.x, hz = (h.y - m.y) / VY, hd = Math.hypot(hx, hz);
      if (!hats.includes(h)) m.chase = null;
      else if (hd < 10 && hd > 5 && !h.z && Math.abs(h.vx) < 12) { // a step away: stop, crouch, pick it up
        m.chase = null; m.act = { kind: 'stoop', t: 0, dur: 1.8, reach: clamp(hd + 1, 6, 10), hat: h, at: [h.x, h.y] }; move(m, 0, 0, dt); m.tpsi = Math.atan2(hz, hx); continue;
      }
      else { const sd = hd - 7.5, k = Math.sign(sd) * Math.min(SPEED * 1.6, Math.abs(sd) * 4 + 6); let vx = hx / hd * k, vz = hz / hd * k; [vx, vz] = avoid(m, vx, vz, B); m.hold = -1; move(m, vx, vz, dt); continue; } // heads for a spot just short of it
    }
    if (m.act && (m.act.kind === 'stoop' || m.act.kind === 'donhat' || m.act.kind === 'blow')) { const tp = m.tpsi; move(m, 0, 0, dt); m.tpsi = tp; continue; } // busy: the line can wait
    const t = trailPoint(m.tdist), dx = t[0] - m.x, dz = (t[1] - m.y) / VY, d = Math.hypot(dx, dz);
    let vx = 0, vz = 0;
    if (d > .8) { const s = Math.min(SPEED * 1.35, d * 3.2); vx = dx / d * s; vz = dz / d * s; [vx, vz] = avoid(m, vx, vz, B); }
    if (!ready(m, d > 3 && (members[i - 1].walkT > .03 || d > 26 + 6 * i), dt)) vx = vz = 0; // each waits for a gap to open before moving up: the line ripples
    move(m, vx, vz, dt);
    if (!m.walking) { const a = members[i - 1], ex = a.x - m.x, ez = (a.y - m.y) / VY; if (Math.hypot(ex, ez) > 3) m.tpsi = Math.atan2(ez, ex); }
  }
  for (const m of members) behave(m, dt);
  animals(dt);
}
// ---------- paper edges ----------
const EDGE = .25; // how much wider the paper pass is than the ink: about a hairline each side
// A black cat or a black dog is a solid silhouette. On plain paper that's all it needs, like the people. But up on
// a shoulder, in front of someone, next to another black animal, or over a dark part of the page (or a photo), it
// would sink into what's behind it, so then, and only then, it gets a thin even edge of paper. It comes and goes softly.
// People get the same edge over a dark part of the page, so a black coat or dark hair doesn't vanish into it.
const lum = c => { const [r, g, b] = c.map(v => v / 255).map(v => v <= .04 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4); return .2126 * r + .7152 * g + .0722 * b; };
function behind(px, py) { // what the page shows at this point, under the canvas: a colour, or 'busy' for a picture
  if (O.layer === 'behind' || !document.elementsFromPoint) return null;
  for (const el of document.elementsFromPoint(px, py)) {
    if (el === cv || el === sw) continue;
    if (/^(IMG|VIDEO|CANVAS|PICTURE|IFRAME|svg)$/.test(el.tagName)) return 'busy';
    const st = getComputedStyle(el);
    if (st.backgroundImage && st.backgroundImage !== 'none') return 'busy';
    const m = st.backgroundColor.match(/[\d.]+/g);
    if (m && (m[3] == null || +m[3] > .5)) return m.slice(0, 3).map(Number);
  }
  return null; // nothing painted: the page's own white
}
function edges(dt) {
  const ink = INKL, seen = members.filter(m => !m.ghost), dark = all().filter(e => (e.kind === 'cat' || (e.kind === 'dog' && e.fill === 'k')));
  for (const e of dark) {
    e.bgT = (e.bgT || 0) - dt;
    if (e.bgT <= 0) { // the page doesn't change much: a look every quarter second is plenty
      e.bgT = .25;
      const b = behind(e.x * U, (e.y - e.z - 6) * U);
      e.onDark = b === 'busy' || (Array.isArray(b) && Math.abs(lum(b) - ink) < .3);
    }
    const near = seen.some(m => Math.abs(m.x - e.x) < 11 && Math.abs(m.y - e.y) < 12) || dark.some(o => o !== e && Math.abs(o.x - e.x) < 14 && Math.abs(o.y - e.y) < 10);
    const want = e.perch || near || e.onDark ? 1 : 0;
    e.rim = (e.rim || 0) + (want - (e.rim || 0)) * Math.min(1, dt * 6);
  }
  for (const d of all()) if (d.kind === 'dog' && d.fill !== 'k') { // a white dog needs no edge, but its words need to know the page
    d.bgT = (d.bgT || 0) - dt;
    if (d.bgT <= 0) { d.bgT = .3; const b = behind(d.x * U, (d.y - d.z - 6) * U); d.onDark = b === 'busy' || (Array.isArray(b) && Math.abs(lum(b) - ink) < .3); }
  }
  for (const m of seen) { // people: just the page behind them, looked at about where their coat is
    m.bgT = (m.bgT || 0) - dt;
    if (m.bgT <= 0) { m.bgT = .25 + Math.random() * .05; const b = behind(m.x * U, (m.y - m.z - 14) * U); m.onDark = b === 'busy' || (Array.isArray(b) && Math.abs(lum(b) - ink) < .3); }
    m.rim = (m.rim || 0) + ((m.onDark ? 1 : 0) - (m.rim || 0)) * Math.min(1, dt * 6);
  }
}
function gaitSync(dt) { // a dog's or a cat's steps follow the ground it really covered this frame: its own walking, a tug on the lead,
  // a nudge out of someone's way, all of it. So a paw on the ground and the ground always agree
  for (const a of all()) if (a.kind === 'dog' || a.kind === 'cat') {
    if (a.gx == null || dt <= 0) { a.gx = a.x; a.gz = a.y; continue; }
    const g = Math.hypot(a.x - a.gx, (a.y - a.gz) / VY); a.gx = a.x; a.gz = a.y;
    if (a.perch || a.z > 0) continue;
    a.wk += (clamp(g / dt / 18, 0, 1) - a.wk) * Math.min(1, dt * 7);
    a.ph = (a.ph + g / ((a.str || 12) * Math.max(.45, a.wk))) % 1;
  }
}
function animals(dt) { // and everything else that goes on round the people
  zzz(dt); // who's asleep, for the z's
  edges(dt);
  for (const m of members) if (m.dog) dogStep(m.dog, dt);
  for (const c of cats()) catStep(c, dt);
  birdStep(dt);
  windStep(dt);
  looseStep(dt);
  footprints(dt);
  director(dt);
  collide(dt);
  gaitSync(dt);

  idleAll = lead.walking || roam ? 0 : idleAll + dt;
  if (N > 2 && idleAll > 22 && Math.random() < dt * .05 && !talking()) {
    const m = members[2 + Math.floor(Math.random() * (N - 2))];
    if (!m.say && !m.ghost) { m.say = { text: pickM(['AHEM', 'TSK', 'ANY DAY NOW']), t: 1.8 }; m.act = { kind: 'tap', t: 0, dur: 2 }; idleAll = 4; }
  }
  hush(); // last: whatever anyone decided to say this frame
}

function draw() {
  const f = Math.floor(time * 7); dryAt = [(f * 37) % 61, (f * 23) % 53]; // the dry patches shift with the lines' boil
  ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.clearRect(0, 0, cv.width, cv.height);
  ctx.setTransform(dpr * U, 0, 0, dpr * U, 0, 0);
  if ('letterSpacing' in ctx) ctx.letterSpacing = '0px';
  ctx.lineCap = ctx.lineJoin = 'round';
  drawGust(false);
  drawSteps();
  birds.forEach(birdShadow);
  all().concat(birds.filter(b => !b.z || b.state === 'ground' || b.state === 'wait' || b.state === 'crouch'), hats).sort((a, b) => a.y - b.y).forEach(e => e.kind === 'dog' ? drawDog(e) : e.kind === 'cat' ? drawCat(e) : e.kind === 'bird' ? drawBird(e) : e.kind_ === 'hat' ? drawHat(e) : drawPerson(e));
  for (const m of members) if (m.dog && m.dog.state === 'lead' && !m.ghost) leash(m); // nobody to hold a lead: the dog just trots along
  // the person being dressed in the settings (see focus): a small ink dot floats over their head, bobbing gently
  const fm = focusAt != null && members[focusAt] && !members[focusAt].ghost ? members[focusAt] : null;
  if (fm) { const by = fm.y - fm.z + fm.top - 7 - (fm.balloon ? 0 : 0) + Math.sin(time * 3) * .8, bx = fm.balloon && fm.bxy ? fm.x - 3 : fm.x; ctx.beginPath(); ctx.arc(bx, by, 1.5, 0, 7); ctx.fillStyle = INK; ctx.fill(); } // nobody to hold a lead: the dog just trots along
  birds.filter(b => b.z && b.state !== 'ground' && b.state !== 'wait' && b.state !== 'crouch').forEach(drawBird);
  loose.forEach(drawLoose);
  drawGust(true);
  drawZzz();
  for (const e of all()) if (e.say) {
    const y = e.kind === 'dog' ? e.y - e.z * DOGS + e.top + 3 : e.y - e.z + e.top; // a dog barks from down where it is
    speak(e.kind === 'person' ? e.x : e.x + 2, y, e.say.text, !e.bxy ? 0 : e.bxy[0] > e.x ? -1 : 1, !!e.onDark); // over a dark page the words go white
  }
}
// Now and then a sleeping dog or cat lets out a few small z's: they rise from its head, drifting, and fade.
// Only every so often, and never while anyone's talking over it.
function zzz(dt) {
  for (const e of members.filter(m => m.dog).map(m => m.dog).concat(cats())) {
    const asleep = e.kind === 'dog' ? e.lieT > 5 : (e.mode === 'lie' || e.mode === 'curl') && e.lieA > .9 && !e.walking;
    e.sleptFor = asleep ? (e.sleptFor || 0) + dt : 0;
    if (!asleep) { e.zz = null; continue; }
    if (e.zz == null) e.zz = -rnd(3, 6); // the first few after it's properly asleep
    e.zz += dt;
    if (e.zz > 3.2) e.zz = -rnd(8, 14); // then quiet for a good while
  }
}
function drawZzz() {
  ctx.save(); ctx.font = '600 4.2px ' + FONT; ctx.textAlign = 'center'; ctx.fillStyle = INK;
  for (const e of members.filter(m => m.dog).map(m => m.dog).concat(cats())) {
    if (!(e.zz > 0) || e.say) continue;
    const hx = e.x + Math.cos(e.psi) * (e.kind === 'dog' ? 6 : 3), hy = e.kind === 'dog' ? e.y - e.z * DOGS + e.top + 9 : e.y - e.z + e.top + 3;
    for (let i = 0; i < 3; i++) {
      const u = (e.zz - i * .55) / 1.9; if (u <= 0 || u >= 1) continue;
      ctx.globalAlpha = Math.sin(Math.PI * u) * .9;
      const sz = .75 + i * .2; ctx.save(); ctx.translate(hx + 2 + u * 4 + Math.sin(u * 6 + i) * .6, hy - u * 9); ctx.scale(sz, sz); ctx.fillText('z', 0, 0); ctx.restore();
    }
  }
  ctx.restore();
}
function rgb(c) { // any CSS colour to [r, g, b]
  const g = document.createElement('canvas').getContext('2d'); g.fillStyle = '#000'; g.fillStyle = c; g.fillRect(0, 0, 1, 1);
  return Array.from(g.getImageData(0, 0, 1, 1).data.slice(0, 3));
}
function makeDry() { // dry ink: a tile of ink with the paper's tooth showing through in specks and little clumps.
  // Only the pen's strokes use it, never the solid fills, so it shows along the outer edge of a shape (the inner half sits on its own fill)
  const t = clamp(+O.texture || 0, 0, 1) / .6; dry = null;
  if (!t) return;
  const n = 128, c = document.createElement('canvas'); c.width = c.height = n;
  const g = c.getContext('2d'), d = g.createImageData(n, n), r = seeded(11), ink = rgb(INK);
  const holes = new Float32Array(n * n);
  for (let i = 0; i < n * n; i++) { const v = r(); holes[i] = v < .14 * t ? 1 : v < .3 * t ? .5 : 0; }
  for (let k = 0; k < n * n * .025 * t; k++) { const x = Math.floor(r() * n), y = Math.floor(r() * n); for (const [dx, dy] of [[0, 0], [1, 0], [0, 1], [1, 1]]) holes[((y + dy) % n) * n + (x + dx) % n] = .9; } // clumps
  for (let i = 0; i < n * n; i++) { d.data[i * 4] = ink[0]; d.data[i * 4 + 1] = ink[1]; d.data[i * 4 + 2] = ink[2]; d.data[i * 4 + 3] = Math.round(255 * (1 - holes[i])); }
  g.putImageData(d, 0, 0);
  dry = ctx.createPattern(c, 'repeat');
}

// ---------- little moments ----------
// While the line waits, something small happens every 4–6 s and something bigger every 20–30 s,
// so it never goes dead and never gets busy. Heads turn to look, one after another.
let jobs = [], beat = { small: 4, big: 18 };
const later = (t, f) => jobs.push({ t, f });
const idle = m => m && !m.ghost && !m.walking && !m.act && !m.say;
function lookAt(x, y, dur, src) {
  members.forEach(m => { if (m === src || m.walking) return; later(.06 + Math.abs(m.x - x) * .004 + Math.random() * .1, () => { if (!m.walking) m.gaze = { x, y, t: dur }; }); });
}
const talking = () => all().some(e => e.say); // one voice at a time, mostly
function director(dt) {
  for (const j of jobs) { j.t -= dt; if (j.t <= 0) j.f(); }
  jobs = jobs.filter(j => j.t > 0);
  if (calm < 1.5 || roam) return; // only while the line is waiting (out for a stroll, they make their own fun)
  beat.small -= dt; beat.big -= dt;
  const free = members.filter(idle), m = free.length ? pickM(free) : null, i = members.indexOf(m), nb = members[i + 1];
  if (!m) return;
  if (beat.small <= 0) {
    beat.small = rnd(7, 11);
    const moment = talking() ? pickM(['watch', 'glance']) : pickM(['watch', 'watch', 'glance', 'glance', 'glance', 'yawn', 'yawn', 'chat']); // mostly quiet things; words now and then
    if (moment === 'watch') { // checks the time; so does the next one
      m.act = { kind: 'watch', t: 0, dur: 1.8 };
      if (idle(nb)) later(.9, () => { if (idle(nb)) nb.act = { kind: 'watch', t: 0, dur: 1.6 }; });
    } else if (moment === 'yawn') { // yawns are catching
      m.act = { kind: 'yawn', t: 0, dur: 1.5 }; if (Math.random() < .2) m.say = { text: 'YAWN', t: 1.2 };
      const nx = members[i - 1] && idle(members[i - 1]) ? members[i - 1] : nb;
      if (idle(nx)) later(1.4, () => { if (idle(nx)) nx.act = { kind: 'yawn', t: 0, dur: 1.4 }; });
    } else if (moment === 'chat' && idle(nb)) { // a word and a reply, each looking at the other
      const [a, b] = pickM([['NICE DAY', 'MM'], ['BEEN LONG?', 'AGES'], ['COLD, ISN\'T IT', 'QUITE'], ['WHAT\'S THIS FOR?', 'NO IDEA'], ['LOVELY DOG', 'ISN\'T IT']]);
      m.say = { text: a, t: 1.6 }; m.gaze = { x: nb.x, y: nb.y, t: 3 };
      later(.3, () => { if (!nb.walking) nb.gaze = { x: m.x, y: m.y, t: 2.8 }; });
      later(1.7, () => { if (!nb.walking && !nb.say && m.say) nb.say = { text: b, t: 1.3, must: true }; }); // replies only if the question got asked
    } else if (N > 1) { // someone looks back down the line; the one behind looks too, and it travels on to the end
      const tail = members[N - 1], pre = members[N - 2], ux = tail.x - pre.x, uz = (tail.y - pre.y) / VY, ul = Math.hypot(ux, uz) || 1;
      const gx = tail.x + ux / ul * 50 + rnd(-15, 15), gy = tail.y + uz / ul * 50 * VY + rnd(0, 20);
      for (let k = i; k < N; k++) { const p = members[k], d = (k - i) * .45 + Math.random() * .12;
        later(d, () => { if (!p.walking && !p.act && !p.chase) p.gaze = { x: gx, y: gy, t: rnd(1.6, 2.2) }; }); }
      if (N - i > 3 && !talking() && Math.random() < .3) later((N - i) * .45 + .5, () => { if (!tail.walking && !talking()) tail.say = { text: pickM(['WHAT?', '?']), t: 1.2 }; });
    }
  }
  if (beat.big <= 0 && beat.small > 1.5) {
    beat.big = rnd(30, 45);
    const r = Math.random();
    if (r < .45) { if (!bird) spawnBird(m); later(1.5, () => bird && lookAt(bird.x, bird.y, 2.5)); }
    else if (r < .65 || talking()) { if (!gust) startGust(); }
    else if (r < .85) { const kid = members.find(k => k.balloon && !k.walking); if (kid && !loose.length) later(.1, () => letGo(kid)); else if (!gust) startGust(); } // the kid lets go
    else { // a sneeze, building up; everyone turns round
      m.say = { text: 'AH...', t: .7 };
      later(.8, () => { m.say = { text: 'AH...', t: .6, must: true }; });
      later(1.5, () => { m.say = { text: 'ACHOO!', t: 1.2, must: true }; m.act = { kind: 'startle', t: 0, dur: .6 }; m.jv = 30; lookAt(m.x, m.y, 1.8, m); });
      later(3.4, () => { const k = members[i + 1] || members[i - 1]; if (k && !k.walking && !k.say && Math.random() < .5) k.say = { text: 'BLESS YOU', t: 1.4, must: true }; });
    }
  }
}

// ---------- footprints ----------
// A faint trail that fades. Not everyone leaves one, or the ground would fill up: the line walks in its own footsteps,
// so the one at the front lays the trail for all of them, and it stays until the back of the line has walked over it.
// Then it fades. Wandering off, whoever leads each group leaves one. A dog or a cat leaves paw prints only when it's
// off on its own; with nobody out, the animal at the front of the parade lays the trail.
const STEPS = 3.2; // seconds a footprint lasts
let steps = [], odo = 0; // odo: how far the front of the line has come, along its own trail
function makers() {
  const out = [];
  if (roam) { for (const g of roam.groups) if (!g.who[0].ghost) out.push(g.who[0]); }
  else out.push(lead.ghost ? lead.dog || lead.cat : lead);
  for (const m of members) {
    if (m.dog && m.dog.state !== 'lead') out.push(m.dog);
    if (m.cat && !m.cat.perch && gdist(m.cat, m.cat.owner) > 30) out.push(m.cat);
  }
  return [...new Set(out.filter(Boolean))];
}
function footprints(dt) {
  const back = odo - members[N - 1].tdist - 6; // the back of the line has walked over everything laid before this
  // Prints at the front wait until the back of the line has walked over them. With no people there's no line behind to
  // do that (the walkers you can't see leave no feet), so every print just fades with time
  const alone = !!lead.ghost;
  for (const s of steps) if (s.at == null || roam || alone || s.at <= back) s.t += dt;
  steps = steps.filter(s => s.t < STEPS);
  let at = null;
  const put = (e, F, Lt, r) => { const C = Math.cos(e.psi), S = Math.sin(e.psi); steps.push({ x: e.x + F * C - Lt * S, y: e.y + (F * S + Lt * C) * VY, psi: e.psi, r, t: 0, at }); };
  const front = !roam && (lead.ghost ? lead.dog || lead.cat : lead);
  for (const e of makers()) {
    at = e === front && !alone ? odo : null;
    const go = e.walking && !e.z;
    if (e.kind === 'person') { // a print where each foot comes down: just as the phase wraps for one leg, or passes half for the other
      const p = e.ph, q = e.pph == null ? p : e.pph; e.pph = p;
      const side = !go ? 0 : q > p ? 1 : q < .5 && p >= .5 ? -1 : 0;
      if (!side) continue;
      const sc = e.kid ? .76 * e.h : e.h, [th, kn] = gait(0, e.wk, e.gt);
      put(e, Math.sin(th) * 8.4 * sc + Math.sin(th - kn) * 8.2 * sc + 1.3 * sc, side * 2.2 * sc * Math.min(1.1, e.w), -sc); // r < 0: a shoe
    } else { // paws: a diagonal pair every half stride, the way a trot falls
      e.pd = go ? (e.pd || 0) + Math.hypot(e.vx, e.vz) * dt : 0;
      if (e.pd < e.str * .5) continue;
      e.pd = 0; e.pside = -(e.pside || 1);
      const k = e.kind === 'dog' ? DOGS : CATS * .8;
      put(e, 2.6 * k, e.pside * 1.3 * k, .5 * k); put(e, -1.8 * k, -e.pside * 1.3 * k, .5 * k);
    }
  }
  if (steps.length > 400) steps.splice(0, steps.length - 400);
}
function drawSteps() { // pressed into the ground, so drawn flat: along the way they were going, squashed by the view
  ctx.fillStyle = INK;
  for (const s of steps) {
    const u = s.t / STEPS, C = Math.cos(s.psi), S = Math.sin(s.psi), k = Math.abs(s.r);
    ctx.save(); ctx.globalAlpha = .42 * (1 - u) * (1 - u * .4); ctx.translate(s.x, s.y); ctx.transform(C, S * VY, -S, C * VY, 0, 0);
    ctx.beginPath();
    if (s.r < 0) { ctx.ellipse(1.1 * k, 0, 1.5 * k, 1 * k, 0, 0, 7); ctx.ellipse(-1.4 * k, 0, .85 * k, .8 * k, 0, 0, 7); } // a sole and a heel
    else ctx.ellipse(0, 0, k, k * .9, 0, 0, 7);
    ctx.fill(); ctx.restore();
  }
}
// ---------- input ----------
function hit(x, y) {
  const c = all().filter(m => Math.abs(x - m.x) < (m.kind === 'person' ? 7 : 9) && y > m.y - m.z + m.top && y < m.y + 3);
  return c.sort((a, b) => b.y - a.y)[0];
}
function poke(m) {
  if (m.kind === 'dog') { m.jv = 24; m.say = { text: 'WOOF', t: 1.2, must: true }; return; }
  if (m.kind === 'cat') { if (!m.perch) m.jv = 26; m.say = { text: pickM(['MEOW', 'MRRP', 'MRROW?']), t: 1.2, must: true }; return; }
  m.jv = 38; m.say = { text: pickM(['!', 'OI!', 'HEY', '?!', 'EXCUSE ME']), t: 1.4, must: true };
  m.act = { kind: 'startle', t: 0, dur: 1 };
  lookAt(m.x, m.y, 1.4, m);
}
// The canvas never takes a click: it only listens to the page, so links, buttons and scrolling work as before
const ignored = el => el && el.closest && el.closest('[data-cursor-ignore]'); // the cursor over these doesn't lead them
let paused = false;
let away = false, gatherT = null;
function gather(at) { // at: [x, y] on the page for the middle of the line, if not the middle of the page. Everyone back to the middle of the page, in a line on the slant, facing down and to the left. A quick
  // fade out and in, so it reads as a cut, not a jump. They wait there until the cursor moves them on
  if (!lead || !cv) return;
  clearTimeout(gatherT); away = true; look();
  gatherT = setTimeout(() => {
    const psi = Math.atan2(1 / VY, -1), c = Math.cos(psi), sn = Math.sin(psi), g1 = Math.hypot(c, sn * VY * .7) || 1, half = GAP * (N - 1) / 2;
    const mx = at ? at[0] / U : Wu / 2, my = at ? at[1] / U : Hu / 2;
    build({ x: clamp(mx + half / g1 * c, 20, Wu - 20), y: clamp(my + half / g1 * sn * VY, TOP, Hu - 10), psi });
    if (ptrPx) { ptrPx = [lead.x * U, lead.y * U]; ptrT = performance.now(); }
    away = false; look();
  }, 360);
}
function pause(on) { // the site's menu is open, say: they stop where they are, and set off again at the next move of the cursor
  paused = !!on;
  if (!paused && ptrPx && lead) { ptrPx = [lead.x * U, lead.y * U]; ptrT = performance.now(); }
}
function follow(x, y) { ptrPx = [x, y]; ptrT = performance.now(); if (auto) auto.on = false; }
function fade(el) { // over a text field (or anything the site picks), the line fades back
  const sel = [O.fadeOverFields ? FIELDS : '', O.fadeOver].filter(Boolean).join(', ');
  let f = false;
  try { const h = sel && el && el.closest && el.closest(sel); f = !!h && h !== document.body && h !== document.documentElement; } catch (e) {} // a bad selector just never matches; nor does the whole page
  if (f !== faded) { faded = f; look(); }
}
const on = {
  pointermove: e => { if ((e.pointerType === 'mouse' || e.buttons) && !ignored(e.target)) follow(e.clientX, e.clientY); fade(e.target); },
  pointerdown: e => {
    fade(e.target);
    const m = O.poke && running && hit(e.clientX / U, e.clientY / U);
    if (m) poke(m); else if (e.pointerType !== 'mouse' && !ignored(e.target)) follow(e.clientX, e.clientY);
  },
  touchmove: e => { const t = e.touches[0]; if (t && !ignored(e.target)) follow(t.clientX, t.clientY); }, // a finger dragging the page still leads them
  resize: () => resize(),
};
function look() { // the canvas's own style: how see-through, and which layer
  if (!cv) return;
  cv.style.cssText = 'position:fixed;inset:0;width:100%;height:100%;pointer-events:none;display:' + (hidden ? 'none' : 'block') + ';transition:opacity .35s;'
    + 'z-index:' + (O.layer === 'behind' ? -1 : 2147483000) + ';opacity:' + clamp(+O.opacity, 0, 1) * (faded ? .12 : 1) * (away ? 0 : 1);
}

// ---------- an off switch ----------
// A small button in a corner, so anyone who'd rather not have company can send them home, and call them back.
// It remembers, on that site. Hidden, nothing is drawn and nothing runs.
let sw = null, hidden = false;
const SWKEY = 'cursor-and-co-off';
function switchOn() {
  if (sw) { sw.remove(); sw = null; }
  const at = O.preview ? 'none' : String(O.toggle || 'none'); // only on someone's own site: never on the playground
  if (at === 'none' || at === 'false') { if (hidden) hide(false); return; }
  const [v, h] = at.split('-');
  sw = document.createElement('button'); sw.type = 'button'; sw.className = 'cursor-and-co-switch'; sw.setAttribute('data-cursor-ignore', '');
  sw.style.cssText = `position:fixed;${v === 'top' ? 'top' : 'bottom'}:14px;${h === 'left' ? 'left' : 'right'}:14px;z-index:2147483001;width:30px;height:30px;`
    + 'padding:0;margin:0;border:0;background:none;box-shadow:none;cursor:pointer;opacity:.45;transition:opacity .2s;-webkit-tap-highlight-color:transparent;';
  sw.onpointerenter = () => { sw.style.opacity = 1; }; sw.onpointerleave = () => { sw.style.opacity = .45; };
  sw.onclick = () => hide(!hidden, true);
  document.body.appendChild(sw); paintSwitch();
}
function paintSwitch() { // a little bald face in one fine line, like the playground's own icons; crossed out while they're away
  if (!sw) return;
  const slash = hidden ? `<path d="M8.6 8.6l12.8 12.8" stroke="${PAPER}" stroke-width="3.4"/><path d="M8.6 8.6l12.8 12.8"/>` : '';
  sw.innerHTML = `<svg viewBox="0 0 30 30" width="30" height="30" fill="none" stroke="${INK}" stroke-width="1.3" stroke-linecap="round" style="display:block"><circle cx="15" cy="15" r="8"/><circle cx="12.2" cy="15" r=".7" fill="${INK}" stroke="none"/><circle cx="17.8" cy="15" r=".7" fill="${INK}" stroke="none"/><path d="M13.2 18.3q1.8 1.2 3.6 0"/>${slash}</svg>`;
  const label = hidden ? 'Bring the little people back' : 'Send the little people home';
  sw.setAttribute('aria-label', label); sw.title = label; sw.setAttribute('aria-pressed', String(hidden));
}
function hide(on, remember) {
  hidden = !!on;
  if (remember) try { localStorage.setItem(SWKEY, hidden ? '1' : ''); } catch (e) {}
  look(); paintSwitch();
}

// ---------- loop ----------
function resize() { // the line stays where it is on screen: a phone's address bar coming and going mustn't restart it
  W = innerWidth; H = innerHeight; dpr = Math.min(2, devicePixelRatio || 1);
  cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr);
  const was = U; U = clamp(+O.size || 1, .3, 4); Wu = W / U; Hu = H / U;
  return was;
}
let then = 0;
function frame(now) {
  const dt = clamp((now - then) / 1000, 0, .05); then = now;
  if (!hidden) { step(dt); draw(); }
  raf = requestAnimationFrame(frame);
}
let INKL = 0; // how light the ink is
function colours() { INK = INK_ = O.ink || DEFAULTS.ink; PAPER = O.paper || DEFAULTS.paper; INKL = lum(rgb(INK)); makeDry(); }
function allowed() {
  const mm = q => matchMedia(q).matches;
  if (O.reducedMotion && mm('(prefers-reduced-motion: reduce)')) return false;
  if (O.devices === 'mouse' && !mm('(hover: hover) and (pointer: fine)')) return false;
  if (O.devices === 'touch' && mm('(hover: hover) and (pointer: fine)')) return false;
  return true;
}
function start(opts) {
  if (running) return set(opts);
  if (!document.body) { addEventListener('DOMContentLoaded', () => start(opts), { once: true }); return api; }
  O = Object.assign({}, DEFAULTS, O, opts);
  if (!O.preview && !allowed()) return api;
  GAP = +O.gap; SPEED = 44 * O.speed;
  cv = document.createElement('canvas'); cv.setAttribute('aria-hidden', 'true'); cv.className = 'cursor-and-co';
  ctx = cv.getContext('2d');
  document.querySelectorAll('canvas.cursor-and-co, .cursor-and-co-switch').forEach(e => e.remove()); // anything left by an older copy
  document.body.appendChild(cv); look();
  for (const k in on) addEventListener(k, on[k], { passive: true });
  try { hidden = !!localStorage.getItem(SWKEY); } catch (e) {}
  resize(); colours(); build(); switchOn(); look();
  running = true; then = performance.now(); raf = requestAnimationFrame(frame);
  return api;
}
function set(opts) { // change settings while it runs; the line only re-forms for the ones that need it
  const old = O; O = Object.assign({}, O, opts);
  if (!running) return api;
  GAP = +O.gap; SPEED = 44 * O.speed;
  const ch = k => JSON.stringify(old[k]) !== JSON.stringify(O[k]);
  if (ch('ink') || ch('paper') || ch('texture')) { colours(); paintSwitch(); }
  if (ch('toggle')) switchOn();
  look();
  const was = ch('size') ? resize() : U, k = was / U;
  if (k !== 1 || ['people', 'first', 'line', 'gap', 'dog', 'cat', 'balloon'].some(ch)) build({ x: lead.x * k, y: lead.y * k, psi: lead.psi });
  return api;
}
function stop() {
  if (!running) return api;
  running = false; cancelAnimationFrame(raf);
  for (const k in on) removeEventListener(k, on[k]);
  cv.remove(); cv = ctx = null;
  if (sw) { sw.remove(); sw = null; }
  return api;
}
function portrait(c, id) { // id: one of the cast, or a whole spec // one of the cast, standing still, drawn into a small canvas of its own
  const keep = [ctx, dry, gust, INK_];
  ctx = c.getContext('2d'); dry = null; gust = null; INK_ = INK;
  const k = c.height / 58;
  ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.clearRect(0, 0, c.width, c.height);
  ctx.setTransform(k, 0, 0, k, c.width / 2, c.height - 6 * k); ctx.lineCap = ctx.lineJoin = 'round';
  const s = typeof id === 'object' ? id : specOf(id), m = makePerson(s.id, s.kid, s); m.psi = m.tpsi = m.psiH = 1.15; m.balloon = false;
  drawPerson(m);
  [ctx, dry, gust, INK_] = keep;
}
// ---------- a stage ----------
// One person on their own, standing still, with the pen boiling like it does in the line. Call it every frame.
function stage(c, spec) {
  const keep = [ctx, gust, INK_], T = time;
  ctx = c.getContext('2d'); gust = null; INK_ = INK;
  if (!running) time = performance.now() / 1000; // the pen boils even when the line isn't out
  const m = makePerson(spec.id, spec.kid, spec); m.psi = m.tpsi = m.psiH = 1.15; m.balloon = false; m.wide = 1.5; // a wider patch of ground, for balance
  // Fit them in: measure how tall this person is (hat and all) once, then centre them between the hat and the shadow,
  // shrinking only someone who wouldn't fit at the usual size
  const key = JSON.stringify(spec);
  if (stage.key !== key) { // draw them once off to one side and find the highest drop of ink
    const real = ctx, sc = document.createElement('canvas'); sc.width = 120; sc.height = 160; ctx = sc.getContext('2d');
    ctx.setTransform(2, 0, 0, 2, 60, 150); ctx.lineCap = ctx.lineJoin = 'round'; drawPerson(m); ctx = real;
    const d = sc.getContext('2d').getImageData(0, 0, 120, 160).data; let row = 0;
    find: for (; row < 160; row++) for (let x = 0; x < 120; x++) if (d[(row * 120 + x) * 4 + 3] > 40) break find;
    stage.top = (row - 150) / 2 - 1.5; stage.key = key; // a little extra for the boil
  }
  const span = 3.5 - stage.top, k = Math.min(c.height / 58, c.height * .84 / span), base = c.height / 2 + (span / 2 - 3.5) * k;
  ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.clearRect(0, 0, c.width, c.height);
  ctx.setTransform(k, 0, 0, k, c.width / 2, base); ctx.lineCap = ctx.lineJoin = 'round';
  drawPerson(m);
  [ctx, gust, INK_] = keep; time = T;
}

const focus = i => { focusAt = i == null ? null : +i; }; // dim everyone but this person (null: nobody dimmed)
const api = { pause, gather, start, set, stop, portrait, stage, focus, holders: () => Object.assign({}, holds), // who has the dog, the cat and the balloon
  spec: specOf, walks: Object.keys(WALKS), cast: CAST, defaults: Object.assign({}, DEFAULTS), get options() { return Object.assign({}, O); } };
window.CursorAndCo = api;
api.source = '(' + cursorAndCo + ')();\n';
})();
