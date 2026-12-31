// Машины: сырьё (седан Archer, универсал SHC) → assets/cars/*.glb. Запуск из D:/al-farabi-work/opt: node pack-cars.mjs [куда] [sedan|wagon]
// На выходе у каждой модели меши b0…b3 (кузов, уровни детализации) и rim (диск колеса, лицом к +z). Нос к +x, y=0 — земля, x=0 — середина базы, метры.
// _DATA (u8×4): номер материала (таблица PAL в src/cars.js), затенение углов 0…255. Шины, плоские диски дальних уровней, таблички номеров строит src/cars.js.
import { Document, NodeIO } from '@gltf-transform/core'; import { ALL_EXTENSIONS, EXTMeshoptCompression } from '@gltf-transform/extensions';
import { quantize, reorder } from '@gltf-transform/functions'; import { MeshoptDecoder, MeshoptEncoder, MeshoptSimplifier as MS } from 'meshoptimizer'; import fs from 'fs';
await Promise.all([MeshoptDecoder.ready, MeshoptEncoder.ready, MS.ready]);
const OUT = process.argv[2] || 'D:/al-farabi-work/tmp/cars/out', ONLY = process.argv[3], RAW = 'D:/al-farabi-work/raw/';
const io = new NodeIO().registerExtensions(ALL_EXTENSIONS).registerDependencies({ 'meshopt.decoder': MeshoptDecoder, 'meshopt.encoder': MeshoptEncoder });
const T = { paint: 0, glass: 1, gloss: 2, plastic: 3, chrome: 4, rim: 5, dark: 6, tyre: 7, inside: 8, lens: 9, refl: 10, tail: 11, tailCase: 12, plate: 13, cover: 14, amber: 15, clear: 16 };

/* ---------- сетка: P, N — координаты и нормали, G — материал вершины, I — индексы ---------- */
const soup = () => ({ P: [], N: [], G: [], I: [], m: new Map() });
function put(s, p, n, g) { const k = p.map(v => Math.round(v * 2e4)) + '|' + n.map(v => Math.round(v * 40)) + '|' + g; let i = s.m.get(k); if (i === undefined) { s.m.set(k, i = s.G.length); s.P.push(...p); s.N.push(...n); s.G.push(g); } return i; }
const tri = (s, a, b, c) => { if (a !== b && b !== c && a !== c) s.I.push(a, b, c); };
const pos = (s, i) => [s.P[i * 3], s.P[i * 3 + 1], s.P[i * 3 + 2]], nrm = (s, i) => [s.N[i * 3], s.N[i * 3 + 1], s.N[i * 3 + 2]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], norm = a => { const l = Math.hypot(...a) || 1; return a.map(v => v / l); };
function pickTris(s, f) { const o = soup(); for (let t = 0; t < s.I.length; t += 3) if (f(t / 3)) tri(o, ...[0, 1, 2].map(k => { const i = s.I[t + k]; return put(o, pos(s, i), nrm(s, i), s.G[i]); })); return o; }
function join(...L) { const o = soup(); for (const s of L) for (let t = 0; t < s.I.length; t += 3) tri(o, ...[0, 1, 2].map(k => { const i = s.I[t + k]; return put(o, pos(s, i), nrm(s, i), s.G[i]); })); return o; }
const map = (s, f, fn = n => n) => { const o = soup(); for (let t = 0; t < s.I.length; t += 3) tri(o, ...[0, 1, 2].map(k => { const i = s.I[t + k]; return put(o, f(pos(s, i)), norm(fn(nrm(s, i))), s.G[i]); })); return o; };
const retag = (s, f) => { const o = soup(); for (let t = 0; t < s.I.length; t += 3) { const g = f(s.G[s.I[t]], t / 3); if (g >= 0) tri(o, ...[0, 1, 2].map(k => { const i = s.I[t + k]; return put(o, pos(s, i), nrm(s, i), g); })); } return o; };
const cen = (s, t) => { const c = [0, 0, 0]; for (let k = 0; k < 3; k++) { const p = pos(s, s.I[t * 3 + k]); for (let e = 0; e < 3; e++) c[e] += p[e] / 3; } return c; };
const tag = (s, t) => s.G[s.I[t * 3]], n3 = s => s.I.length / 3;

/* ---------- лучи: дерево коробок, «есть ли преграда» ---------- */
class Rays {
  constructor(...L) {
    const T = []; for (const s of L) for (let i = 0; i < s.I.length; i += 3) T.push([...pos(s, s.I[i]), ...pos(s, s.I[i + 1]), ...pos(s, s.I[i + 2])]);
    const n = T.length, id = Uint32Array.from({ length: n }, (_, i) => i), C = new Float64Array(n * 3), LO = new Float64Array(n * 3), HI = new Float64Array(n * 3); T.forEach((t, i) => { for (let e = 0; e < 3; e++) { LO[i * 3 + e] = Math.min(t[e], t[e + 3], t[e + 6]); HI[i * 3 + e] = Math.max(t[e], t[e + 3], t[e + 6]); C[i * 3 + e] = (LO[i * 3 + e] + HI[i * 3 + e]) / 2; } });
    this.B = []; this.K = []; const go = (a, b) => { const q = this.K.length, lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9]; for (let i = a; i < b; i++) for (let e = 0; e < 3; e++) { lo[e] = Math.min(lo[e], LO[id[i] * 3 + e]); hi[e] = Math.max(hi[e], HI[id[i] * 3 + e]); } this.B.push(...lo, ...hi); this.K.push(null); if (b - a <= 4) { this.K[q] = [-1, a, b]; return q; } const ax = [0, 1, 2].sort((u, v) => hi[v] - lo[v] - hi[u] + lo[u])[0], s = id.subarray(a, b).sort((u, v) => C[u * 3 + ax] - C[v * 3 + ax]); const m = (a + b) >> 1; const l = go(a, m), r = go(m, b); this.K[q] = [l, r]; return q; }; go(0, n);
    this.B = Float64Array.from(this.B); this.k0 = Int32Array.from(this.K, k => k[0]); this.k1 = Int32Array.from(this.K, k => k[1]); this.k2 = Int32Array.from(this.K, k => k[2] || 0); this.V = new Float64Array(n * 9); for (let i = 0; i < n; i++) this.V.set(T[id[i]], i * 9); this.st = new Int32Array(128);
  }
  // hit — первая попавшаяся преграда (быстро), near — ближайшая
  near(...a) { let t = 0, h; a[6] ??= 1e9; while ((h = this.hit(...a))) a[6] = t = h; return t; }
  hit(ox, oy, oz, dx, dy, dz, far = 1e9) {
    const { B, k0, k1, k2, V, st } = this, ix = 1 / dx, iy = 1 / dy, iz = 1 / dz; let n = 0; st[n++] = 0;
    while (n) { const q = st[--n], b = q * 6; let a = (B[b] - ox) * ix, c = (B[b + 3] - ox) * ix, t0 = Math.min(a, c), t1 = Math.max(a, c); a = (B[b + 1] - oy) * iy; c = (B[b + 4] - oy) * iy; t0 = Math.max(t0, Math.min(a, c)); t1 = Math.min(t1, Math.max(a, c)); a = (B[b + 2] - oz) * iz; c = (B[b + 5] - oz) * iz; t0 = Math.max(t0, Math.min(a, c)); t1 = Math.min(t1, Math.max(a, c)); if (t1 < Math.max(t0, 0) || t0 > far) continue;
      if (k0[q] >= 0) { st[n++] = k0[q]; st[n++] = k1[q]; continue; }
      for (let i = k1[q]; i < k2[q]; i++) { const v = i * 9, e1x = V[v + 3] - V[v], e1y = V[v + 4] - V[v + 1], e1z = V[v + 5] - V[v + 2], e2x = V[v + 6] - V[v], e2y = V[v + 7] - V[v + 1], e2z = V[v + 8] - V[v + 2], px = dy * e2z - dz * e2y, py = dz * e2x - dx * e2z, pz = dx * e2y - dy * e2x, D = e1x * px + e1y * py + e1z * pz; if (Math.abs(D) < 1e-14) continue; const f = 1 / D, tx = ox - V[v], ty = oy - V[v + 1], tz = oz - V[v + 2], u = (tx * px + ty * py + tz * pz) * f; if (u < 0 || u > 1) continue; const qx = ty * e1z - tz * e1y, qy = tz * e1x - tx * e1z, qz = tx * e1y - ty * e1x, w = (dx * qx + dy * qy + dz * qz) * f; if (w < 0 || u + w > 1) continue; const t = (e2x * qx + e2y * qy + e2z * qz) * f; if (t > 1e-5 && t < far - 1e-6) return t; } }
    return 0;
  }
}
const fib = (n, y0) => Array.from({ length: n }, (_, i) => { const y = y0 + (1 - y0) * (i + .5) / n, r = Math.sqrt(1 - y * y), a = i * 2.399963; return [r * Math.cos(a) + 1e-7, y + 1e-7, r * Math.sin(a) + 1e-7]; });
// оставить то, что видно снаружи лицевой стороной (глаз не ниже земли)
function seen(s, rays, n = 72, y0 = -.04) {
  const D = fib(n, y0), W = [[.34, .33, .33], [.86, .07, .07], [.07, .86, .07], [.07, .07, .86]];
  return pickTris(s, t => { const [a, b, c] = [0, 1, 2].map(k => pos(s, s.I[t * 3 + k])), N = norm(cross(sub(b, a), sub(c, a))); for (const w of W) { const o = [0, 1, 2].map(e => a[e] * w[0] + b[e] * w[1] + c[e] * w[2] + N[e] * 4e-4); for (const d of D) if (dot(d, N) > .02 && !rays.hit(o[0], o[1], o[2], d[0], d[1], d[2])) return true; } return false; });
}
// упрощение: нормали весят, границы материалов защищены
function simp(s, count, err, { nw = .35, flags = ['Permissive', 'Prune'], tagSafe = true } = {}) {
  const P = Float32Array.from(s.P), n = s.G.length, A = Float32Array.from(s.N), lock = new Uint8Array(n);
  if (tagSafe) { const k = new Map(); for (let i = 0; i < n; i++) { const q = pos(s, i).map(v => Math.round(v * 2e4)).join(), g = k.get(q); if (g === undefined) k.set(q, s.G[i]); else if (g !== s.G[i]) k.set(q, -1); } for (let i = 0; i < n; i++) if (k.get(pos(s, i).map(v => Math.round(v * 2e4)).join()) === -1) lock[i] = 2; }
  const [I, e] = MS.simplifyWithAttributes(Uint32Array.from(s.I), P, 3, A, 3, [nw, nw, nw], lock, Math.min(count * 3, s.I.length), err, [...flags, 'ErrorAbsolute']);
  const o = soup(); for (let t = 0; t < I.length; t += 3) tri(o, ...[0, 1, 2].map(k => put(o, pos(s, I[t + k]), nrm(s, I[t + k]), s.G[I[t + k]]))); o.err = e; return o;
}
// сгладить нормали крупных панелей краски: убирает мелкие вмятины в отражениях, кромки (перелом нормали) не трогает
function calm(s, g, it = 8) {
  { const m = new Map(); for (let i = 0; i < s.G.length; i++) if (s.G[i] === g) { const k = pos(s, i).map(v => Math.round(v * 5e3)).join(); m.has(k) ? m.get(k).push(i) : m.set(k, [i]); }   // шов с почти одинаковыми нормалями — это одна гладкая поверхность
    for (const l of m.values()) if (l.length > 1) { const N = l.map(i => nrm(s, i)); l.forEach((i, a) => { let q = [0, 0, 0]; for (const n of N) if (dot(n, N[a]) > .95) q = q.map((v, e) => v + n[e]); q = norm(q); for (let e = 0; e < 3; e++) s.N[i * 3 + e] = q[e]; }); } s = map(s, p => p); }
  const E = new Map(), N = s.N; for (let t = 0; t < s.I.length; t += 3) if (s.G[s.I[t]] === g) for (let k = 0; k < 3; k++) { const a = s.I[t + k], b = s.I[t + (k + 1) % 3]; for (const [u, v] of [[a, b], [b, a]]) { let q = E.get(u); if (!q) E.set(u, q = new Set()); q.add(v); } }
  for (let i = 0; i < it; i++) { const M = N.slice(); for (const [u, q] of E) { const n = nrm(s, u); let x = n[0] * 2, y = n[1] * 2, z = n[2] * 2; for (const v of q) { const m = nrm(s, v); if (dot(m, n) > .985) { x += m[0]; y += m[1]; z += m[2]; } } const l = Math.hypot(x, y, z) || 1; M[u * 3] = x / l; M[u * 3 + 1] = y / l; M[u * 3 + 2] = z / l; } for (let k = 0; k < N.length; k++) N[k] = M[k]; }
  return s;
}
// у оси симметрии половины кузова не сшиты: вершины одной лежат на ребре другой, и нормали там чуть расходятся. Берём среднее по соседям в радиусе r — залом исчезает
function even(s, f, r = .07, it = 3) {
  const id = []; for (let i = 0; i < s.G.length; i++) if (s.G[i] === T.paint && f(pos(s, i))) id.push(i);
  for (let k = 0; k < it; k++) { const M = id.map(i => { const p = pos(s, i), n = nrm(s, i); let q = [0, 0, 0]; for (const j of id) { const m = nrm(s, j), d = Math.hypot(...sub(pos(s, j), p)); if (d < r && dot(m, n) > .96) { const w = 1 - d / r; q = q.map((v, e) => v + m[e] * w); } } return norm(q); }); id.forEach((i, a) => { for (let e = 0; e < 3; e++) s.N[i * 3 + e] = M[a][e]; }); }
  return s;
}
// нормали заново по самой сетке (кромки круче c остаются острыми): после сильного упрощения старые нормали смотрят не туда и дают тёмные заломы
function renorm(s, c = .55) {
  const F = [], at = new Map(), key = i => pos(s, i).map(v => Math.round(v * 2e3)).join(); for (let t = 0; t < s.I.length; t += 3) { const [a, b, d] = [0, 1, 2].map(k => pos(s, s.I[t + k])); F.push(cross(sub(b, a), sub(d, a))); for (let k = 0; k < 3; k++) { const q = key(s.I[t + k]); at.has(q) ? at.get(q).push(t / 3) : at.set(q, [t / 3]); } }
  const o = soup(), U = F.map(norm); for (let t = 0; t < F.length; t++) if (Math.hypot(...F[t]) > 1e-9) tri(o, ...[0, 1, 2].map(k => { const i = s.I[t * 3 + k]; let q = [0, 0, 0]; for (const j of at.get(key(i))) if (dot(U[j], U[t]) > c) q = q.map((v, e) => v + F[j][e]); return put(o, pos(s, i), norm(q), s.G[i]); })); o.err = s.err; return o;
}
// затенение углов: косинусные лучи, земля отражает половину света. У краски и глянца — только близкие преграды (щели, кромки), землю учитывает шейдер.
// Считаем по точкам внутри треугольников и подбираем значения в вершинах так, чтобы поверхность между ними совпала с точками: иначе одна вершина, попавшая в щель, тянет тёмный клин через всю дверь
function shade(s, rays, n = 96, far0 = 1.1, step = .035) {
  const L = Array.from({ length: n }, (_, i) => { const u = (i + .5) / n, r = Math.sqrt(u), a = i * 2.399963; return [r * Math.cos(a), r * Math.sin(a), Math.sqrt(1 - u)]; });
  const light = (p, N, g) => { const h = Math.abs(N[1]) < .9 ? [0, 1, 0] : [1, 0, 0], X = norm(cross(h, N)), Y = cross(N, X), own = far0 > .5 && (g === T.paint || g === T.gloss || g === T.chrome || g === T.tailCase), far = own ? .16 : far0, e0 = own ? .011 : .004; let k = 0; for (const l of L) { const d = [0, 1, 2].map(e => X[e] * l[0] + Y[e] * l[1] + N[e] * l[2] + 1e-7), t = rays.near(p[0] + N[0] * e0, p[1] + N[1] * e0, p[2] + N[2] * e0, d[0], d[1], d[2], far); if (t) k += .25 * (t / far) ** .7; else if (d[1] < 0 && !own) { const g = -p[1] / d[1]; k += .35 + .4 * Math.min(1, g / 1.5); } else k += 1; } return k / n; };
  const V = s.G.map(() => []), A = new Float64Array(s.G.length);   // V[вершина]: [вес, доля этой вершины, значение, две другие вершины и их доли]
  for (let t = 0; t < s.I.length; t += 3) { const q = [0, 1, 2].map(k => s.I[t + k]), P = q.map(i => pos(s, i)), N = q.map(i => nrm(s, i)), ar = Math.hypot(...cross(sub(P[1], P[0]), sub(P[2], P[0]))) / 2, m = Math.min(8, Math.max(1, Math.ceil(Math.sqrt(2 * ar) / step)));
    for (let i = 0; i < m; i++) for (let j = 0; j < m - i; j++) for (const up of i + j < m - 1 ? [1 / 3, 2 / 3] : [1 / 3]) { const u = (i + up) / m, v = (j + up) / m, b = [1 - u - v, u, v], mix = X => [0, 1, 2].map(e => X[0][e] * b[0] + X[1][e] * b[1] + X[2][e] * b[2]), a = light(mix(P), norm(mix(N)), s.G[q[0]]), w = (ar + 1e-7) / (m * m) * (.03 + a * a); for (let k = 0; k < 3; k++) { const k1 = (k + 1) % 3, k2 = (k + 2) % 3; V[q[k]].push([w, b[k], a, q[k1], b[k1], q[k2], b[k2]]); } } }
  for (let i = 0; i < A.length; i++) { let x = 0, y = 1e-12; for (const [w, b, a] of V[i]) { x += w * b * a; y += w * b; } A[i] = x / y; }
  const A0 = A.slice(); for (let it = 0; it < 30; it++) for (let i = 0; i < A.length; i++) { let x = 0, y = 1e-12, z = 0; for (const [w, b, a, i1, b1, i2, b2] of V[i]) { x += w * b * (a - b1 * A[i1] - b2 * A[i2]); y += w * b * b; z += w * b * b * .35; } A[i] = Math.min(1, Math.max(0, (x + z * A0[i]) / (y + z))); }
  return Array.from(A, v => Math.round(255 * v));
}
const stat = (n, s) => { const c = {}; for (let t = 0; t < n3(s); t++) { const g = Object.keys(T)[tag(s, t)]; c[g] = (c[g] || 0) + 1; } console.log(n.padEnd(12), n3(s), 'треуг.', s.G.length, 'верш.', s.err !== undefined ? 'откл. ' + (s.err * 1e3).toFixed(1) + ' мм' : '', JSON.stringify(c)); };

/* ---------- чтение ---------- */
async function load(file, conv, classify) {
  const d = await io.read(RAW + file), out = {}; d.getRoot().listScenes()[0].traverse(n => { const m = n.getMesh(); if (!m) return; const M = n.getWorldMatrix(); for (const p of m.listPrimitives()) { const A = p.getAttribute('POSITION'), B = p.getAttribute('NORMAL'), ix = p.getIndices(), cnt = ix ? ix.getCount() : A.getCount(), v = [0, 0, 0], w = [0, 0, 0], mat = p.getMaterial().getName();
    const V = i => { A.getElement(i, v); B.getElement(i, w); return [conv([0, 1, 2].map(k => M[k] * v[0] + M[k + 4] * v[1] + M[k + 8] * v[2] + M[k + 12]), 1), norm(conv([0, 1, 2].map(k => M[k] * w[0] + M[k + 4] * w[1] + M[k + 8] * w[2]), 0))]; };
    for (let i = 0; i < cnt; i += 3) { const q = [0, 1, 2].map(k => V(ix ? ix.getScalar(i + k) : i + k)), c = [0, 1, 2].map(e => (q[0][0][e] + q[1][0][e] + q[2][0][e]) / 3), r = classify(n.getName(), mat, c); if (!r) continue; const s = out[r[0]] ||= soup(); tri(s, ...q.map(([a, b]) => put(s, a, b, r[1]))); } } });
  return out;
}
const bounds = s => { const lo = [1e9, 1e9, 1e9], hi = [-1e9, -1e9, -1e9]; for (let i = 0; i < s.P.length; i++) { lo[i % 3] = Math.min(lo[i % 3], s.P[i]); hi[i % 3] = Math.max(hi[i % 3], s.P[i]); } return { lo, hi }; };

const CARS = {
  sedan: { file: 'archer/aisim_archer.gltf', conv: p => p, cls(n, m, c) {
      if (/^Rim_0_0/.test(n)) return ['rim', T.rim]; if (/^Tire_/.test(n)) return ['tyre' + n.slice(4), T.tyre]; if (/^(Rim|Brake)_|Rearview/.test(n)) return null;
      if (/^Seat_|^Steering_Wheel/.test(n)) return ['seat', T.inside]; if (/^Interior_Cabin/.test(n)) return c[0] < 1.3 && c[0] > -1.75 && c[1] > .5 ? ['cabin', T.inside] : null; if (/^Steering_/.test(n)) return null;
      if (m === 'CarPaint') return ['body', T.paint]; if (/^Light_Covers/.test(n)) return ['cover', T.cover]; if (m === 'Glass') return ['glass', T.glass]; if (m === 'Mirror') return ['body', T.chrome]; if (m === 'ReflectiveChrome') return /Indicator_Reflector_(Front_Left|Right)_1/.test(n) ? null : ['body', c[0] > 0 ? T.refl : T.plastic];
      if (/Lens/.test(n)) return ['body', /Low_Beam|High_Beam|Light_Day_/.test(n) ? T.lens : /Corner/.test(n) ? T.refl : /Reverse/.test(n) ? T.clear : /Indicator/.test(n) ? T.amber : T.tail];
      return ['body', /Door_Rim/.test(n) ? T.gloss : T.plastic]; },
    lod: [18500, 5600, 1900, 640], lamps: 500, rim: 1300, seats: 1400, cabin: 900, plate: [.475, .615] },
  wagon: { file: 'shc/shc/scene.gltf', conv: (p, t) => t ? [-p[0] / 100, p[1] / 100, -p[2] / 100] : [-p[0], p[1], -p[2]], cls(n, m, c) {
      if (/Car\.005_(Alloy|Chrome)/.test(n)) return null; if (/Car\.00[4567]_/.test(n)) return /Car\.006_(Alloy|Chrome)/.test(n) ? ['rim', T.rim] : /Tires/.test(n) ? ['tyre' + n.match(/00(\d)/)[1], T.tyre] : null; if (/Brakedisk/.test(m)) return null;
      return m === 'grey_car_paint' ? ['body', T.paint] : m === 'Main_Glass' ? (c[0] > 1.6 && c[1] < .75 || c[0] < -1.95 && c[1] < .9 ? ['cover', T.cover] : ['glass', T.glass]) : ['body', { Glass_Black_Edge: T.gloss, Matte_plastic: T.plastic, Chrome_Trim: T.chrome, Mirror_Material: T.chrome, FrontColor: T.plastic, Glossy_Lens: T.plastic, Light_Casing: T.refl, Headlight: T.lens, Led_light: T.lens, Rear_light_casing: T.tailCase, Rear_light_led: T.tail }[m]]; },
    lod: [18500, 5600, 1900, 900], lamps: 900, rim: 1300, seats: 1200, cabin: 0, plate: [.275, .665],
    even: ([x, y, z]) => x < -2.1 && y > .5 && y < .82 && Math.abs(z) < .3,
    fix: ([x, y, z]) => { if (y < .905 || x > -1.93) return [x, y, z]; const b = -2.275 + .17 * z * z, k = Math.min(1, (-1.95 - x) / .15); return [x < b ? b + (x - b) * .3 : x, .905 + (y - .905) * (1 - .65 * Math.max(0, k)), z]; } }   // спойлер под стеклом пятой двери — короче и ниже
 ,
};

let SEATS = null;   // сиденья и руль у обеих моделей одни
async function pack(name) {
  const C = CARS[name], src = await load(C.file, C.conv, C.cls), ty = Object.keys(src).filter(k => /^tyre/.test(k)).map(k => bounds(src[k])), mid = b => [0, 1, 2].map(e => (b.lo[e] + b.hi[e]) / 2), F = ty.filter(b => mid(b)[0] > 0), R = ty.filter(b => mid(b)[0] < 0);
  const xf = mid(F[0])[0], xr = mid(R[0])[0], x0 = (xf + xr) / 2, r = (F[0].hi[1] - F[0].lo[1]) / 2, zt = Math.abs(mid(F[0])[2]), tw = F[0].hi[2] - F[0].lo[2], sh = p => [p[0] - x0, p[1], p[2]];
  console.log(name, 'оси', (xf - x0).toFixed(3), (xr - x0).toFixed(3), 'радиус', r.toFixed(3), 'ось колеса z', zt.toFixed(3), 'ширина шины', tw.toFixed(3));
  const wheels = Object.keys(src).filter(k => /^tyre/.test(k)).map(k => map(src[k], sh)), fix = C.fix ? p => C.fix(sh(p)) : sh, body = (C.even ? s => even(s, C.even) : s => s)(calm(map(src.body, fix), T.paint)), glass = map(src.glass, sh), cover = map(src.cover, sh);
  // салон
  if (name === 'sedan') { SEATS = map(src.seat, sh); } let inside = SEATS || soup(); if (name === 'wagon') { if (!SEATS) { const a = await load(CARS.sedan.file, CARS.sedan.conv, CARS.sedan.cls); SEATS = map(a.seat, p => [p[0] + .04, p[1], p[2]]); } inside = map(SEATS, p => [p[0] * .96 - .16, p[1] * .88 + .02, p[2] * .98]); }
  const cab = src.cabin ? map(src.cabin, sh) : soup(); stat('сырьё', join(body, glass, cover)); console.log('кузов', JSON.stringify(bounds(body)));
  // снаружи видно сквозь стекло: преграды — всё непрозрачное
  let t0 = Date.now(); const solid = new Rays(body, inside, cab, ...wheels), B = seen(body, solid), I = seen(inside, solid), Q = cab.I.length ? seen(cab, solid) : soup(), all = new Rays(B, glass, cover, ...wheels), GL = seen(glass, all, 40), CV = seen(cover, all, 40); console.log('видимое', ((Date.now() - t0) / 1000).toFixed(1) + ' с', n3(B), n3(I), n3(Q), n3(GL), n3(CV));
  // место под номер: самая выступающая точка бампера под табличкой и наклон
  const br = new Rays(B), plates = [0, 1].map(k => { const y = C.plate[k], d = k ? 1 : -1, at = v => Math.min(...[-.24, -.12, .001, .12, .24].map(z => br.near(-d * 4, v, z, d, 1e-7, 1e-7) || 9)), a = at(y - .05), b = at(y + .05), m = Math.min(a, b, at(y)); return { x: +(-d * (4 - m)).toFixed(4), y, a: +Math.atan2(b - a, .1).toFixed(3) }; }); console.log('номера', JSON.stringify(plates));
  // ближний уровень
  const g0 = simp(GL, Math.min(n3(GL), 700), .0012), c0 = simp(CV, 420, .0015), i0 = simp(I, C.seats, .02), q0 = C.cabin ? simp(Q, C.cabin, .03) : soup(), b0 = simp(B, C.lod[0] - n3(g0) - n3(c0) - n3(i0) - n3(q0), .006, { nw: .22 }); const L0 = join(b0, i0, q0, g0, c0); L0.err = b0.err;
  // дальше стекло непрозрачное, салон не нужен. Второй уровень хранит сами лампы (крышку фары не рисуем), дальним хватает её контура: линзу рисует шейдер
  const lamp = c => c[0] > 0 ? T.lens : T.tail, opq = retag(join(B, GL, CV), (g, t) => g), opq2 = retag(opq, (g, t) => g === T.cover ? lamp(cen(opq, t)) : g), S1 = seen(opq2, new Rays(opq2, ...wheels), 64), L = [L0];
  const OP = join(B, GL), near2 = simp(seen(OP, new Rays(OP, ...wheels), 64), C.lod[1] + C.lamps, .02, { nw: .12 });
  L.push(simp(S1, C.lod[1], .02, { nw: .12 })); const S2 = seen(L[1], new Rays(L[1], ...wheels), 48); L.push(simp(S2, C.lod[2], .05, { nw: .05 })); const L3 = retag(L[2], g => g === T.chrome || g === T.amber || g === T.clear ? T.paint : g); L.push(renorm(simp(L3, C.lod[3], .2, { nw: .03 }))); L[1] = near2;
  const ao = new Rays(B, GL, ...wheels); L.forEach((s, i) => { stat('b' + i, s); s.A = shade(s, ao, i ? 48 : 96); for (let k = 0; k < s.G.length; k++) if (s.G[k] === T.inside) s.A[k] = Math.round(s.A[k] * .5 + 60); else if (s.G[k] === T.cover || s.G[k] === T.glass) s.A[k] = Math.max(s.A[k], 200); });
  // диск: центр в нуле, лицо к +z
  const fb = F.find(b => mid(b)[2] > 0), rc = mid(fb); let rim = map(src.rim, p => [p[0] - rc[0], p[1] - rc[1], p[2] - rc[2]]); rim = seen(map(rim, p => [p[0], p[2], -p[1]], n => [n[0], n[2], -n[1]]), new Rays(map(rim, p => [p[0], p[2], -p[1]])), 60, .12); rim = map(rim, p => [p[0], -p[2], p[1]], n => [n[0], -n[2], n[1]]);
  const rm = simp(rim, C.rim, .004, { nw: .12 }); rm.A = shade(rm, new Rays(rim), 48, .12); stat('rim', rm); console.log('диск', JSON.stringify(bounds(rm)));
  return { L, rim: rm, info: { xf: xf - x0, r, zt, tw, plates } };
}
async function write(file, parts, info) {
  const d = new Document(), buf = d.createBuffer(), sc = d.createScene(); d.getRoot().getAsset().copyright = info.copyright; d.getRoot().setExtras(info.extras);
  for (const [n, s] of Object.entries(parts)) { const D = new Uint8Array(s.G.length * 4); s.G.forEach((g, i) => { D[i * 4] = g; D[i * 4 + 1] = s.A[i]; }); const acc = (t, a) => d.createAccessor().setType(t).setArray(a).setBuffer(buf); sc.addChild(d.createNode(n).setMesh(d.createMesh(n).addPrimitive(d.createPrimitive().setIndices(acc('SCALAR', s.G.length < 65536 ? Uint16Array.from(s.I) : Uint32Array.from(s.I))).setAttribute('POSITION', acc('VEC3', Float32Array.from(s.P))).setAttribute('NORMAL', acc('VEC3', Float32Array.from(s.N))).setAttribute('_DATA', acc('VEC4', D))))); }
  await d.transform(reorder({ encoder: MeshoptEncoder }), quantize({ quantizePosition: 14, quantizeNormal: 12, pattern: /^(POSITION|NORMAL)$/ })); d.createExtension(EXTMeshoptCompression).setRequired(true).setEncoderOptions({ method: EXTMeshoptCompression.EncoderMethod.QUANTIZE });
  fs.mkdirSync(OUT, { recursive: true }); await io.write(OUT + '/' + file, d); console.log('→', file, (fs.statSync(OUT + '/' + file).size / 1024).toFixed(0) + ' КБ');
}
const LIC = { sedan: 'aiSim Archer, MPL-2.0; geometry simplified', wagon: 'SHC MC Free Promotion Car by denniswoo1993, CC BY 4.0; geometry simplified; seats from aiSim Archer, MPL-2.0' };
for (const n of ['sedan', 'wagon']) { if (ONLY && ONLY !== n) continue; const { L, rim, info } = await pack(n), ex = { copyright: LIC[n], extras: info }; await write(n + '.glb', { b0: L[0], b1: L[1], b2: L[2], b3: L[3], rim }, ex); await write(n + '-lite.glb', { b1: L[1], b2: L[2], b3: L[3] }, ex); }
