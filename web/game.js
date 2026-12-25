/* ============================================================
 * 霓虹卡丁 NEON KART — 前端主程序
 * 1) three.js 赛博朋克场景 / 分段随机拼装赛道
 * 2) 街机卡丁车物理（漂移蓄力、小喷、氮气、加速带、跳台）
 * 3) 房间制 P2P 状态同步（WebSocket 中继 + 房主权威流程）
 * 4) HUD / 小地图 / 音频 / 大厅 / 结算
 * ============================================================ */
'use strict';

/* ------------------------------ 工具函数 ------------------------------ */
const $ = (id) => document.getElementById(id);
const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
const lerp = (a, b, t) => a + (b - a) * t;
function wrapPI(a) { a = (a + Math.PI) % (Math.PI * 2); if (a < 0) a += Math.PI * 2; return a - Math.PI; }
function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
function esc(s) {
  return String(s == null ? '' : s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
}
function fmtTime(ms) {
  if (!ms || ms <= 0) return '--';
  const s = ms / 1000;
  if (s >= 60) {
    const m = Math.floor(s / 60);
    return m + ':' + (s - m * 60).toFixed(2).padStart(5, '0');
  }
  return s.toFixed(2);
}
async function api(path, body) {
  const res = await fetch(path, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(body || {}),
  });
  let data = {};
  try { data = await res.json(); } catch (e) { /* ignore */ }
  if (!res.ok) {
    const err = new Error(data.error || ('HTTP ' + res.status));
    err.status = res.status;
    throw err;
  }
  return data;
}
async function fetchJSON(path) {
  const res = await fetch(path);
  if (!res.ok) throw new Error('HTTP ' + res.status);
  return res.json();
}

/* ------------------------------ 常量 ------------------------------ */
const PLAYER_COLORS = [0x00ffd5, 0xff2fd6, 0xffe14a, 0x8cff3d];
const PLAYER_CSS = ['#00ffd5', '#ff2fd6', '#ffe14a', '#8cff3d'];
const PLAYER_RGB = [[0, 1, 0.84], [1, 0.18, 0.84], [1, 0.88, 0.29], [0.55, 1, 0.24]];
const PLAYER_CODENAME = ['青色疾风', '品红幻影', '黄色闪电', '绿色毒蛇'];
const NEON_PALETTE = [0x00ffd5, 0xff2fd6, 0x7a5cff, 0xffe14a, 0x00a8ff];
const PHYS = {
  maxSpeed: 30, accel: 17, brake: 34, drag: 8.5, reverseMax: 7,
  turn: 2.25, driftMul: 1.6, driftRadius: 0.9,
  boostMul: 1.4, boostAccelMul: 1.9,
};

const QS = new URLSearchParams(location.search);
const FORCE_AUTO = QS.get('auto') === '1';
const FORCE_AUTOTHR = QS.get('autothr') === '1';
const MUTE_BOOT = QS.get('mute') === '1';

/* ------------------------------ 全局状态 ------------------------------ */
const app = {
  phase: 'menu',          // menu | lobby | countdown | racing | result
  solo: false,
  rid: '',
  cdLabel: null,
  startAtLocal: 0,
  raceStartPerf: 0,
  goTimer: 0,
  soloTimer: 0,
  lastPlace: 0,
  autoPilot: FORCE_AUTO,
  autoThrottle: false,     // 自动油门：开启后等同一直按住油门（刹车优先）
  busy: false,
  ping: 0,
};

// 当前赛道运行时数据
const W = {
  ready: false, track: null, samples: [], pieces: [], totalLen: 0,
  boostZones: [], jumpPoints: [], startS: 0, finishS: 0,
  map: null, mapCanvas: null,
};

const cars = [];
const carsById = {};
let localCar = null;

// 网络
const net = {
  ws: null, code: '', id: '', name: '', color: 0, isHost: false, hostId: '',
  players: [], connected: false, serverOffset: 0,
  pingTimer: 0, lastSend: 0, wantClose: false,
};

const touchState = { left: false, right: false, throttle: false, brake: false, drift: false, nitro: false };
const pressed = new Set();
const input = { throttle: false, brake: false, steer: 0, drift: false, nitro: false };
let isTouch = false;

/* ============================================================
 * 音效（WebAudio 合成，无外部资源）
 * ============================================================ */
const Sfx = {
  ac: null, master: null, eng: null, drift: null, ready: false, muted: false, noiseBuf: null,
  init() {
    if (this.ac) { if (this.ac.state === 'suspended') this.ac.resume(); return; }
    try {
      const AC = window.AudioContext || window.webkitAudioContext;
      const ac = this.ac = new AC();
      this.master = ac.createGain();
      this.master.gain.value = this.muted ? 0 : 0.5;
      this.master.connect(ac.destination);

      const g = ac.createGain(); g.gain.value = 0;
      const lp = ac.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 520; lp.Q.value = 2.2;
      const o1 = ac.createOscillator(); o1.type = 'sawtooth'; o1.frequency.value = 58;
      const o2 = ac.createOscillator(); o2.type = 'square'; o2.frequency.value = 29;
      const g2 = ac.createGain(); g2.gain.value = 0.45;
      o1.connect(lp); o2.connect(g2); g2.connect(lp); lp.connect(g); g.connect(this.master);
      o1.start(); o2.start();
      this.eng = { g, lp, o1, o2 };

      const len = Math.floor(ac.sampleRate * 1.2);
      const buf = ac.createBuffer(1, len, ac.sampleRate);
      const d = buf.getChannelData(0);
      for (let i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
      this.noiseBuf = buf;

      const ns = ac.createBufferSource(); ns.buffer = buf; ns.loop = true;
      const bp = ac.createBiquadFilter(); bp.type = 'bandpass'; bp.frequency.value = 1500; bp.Q.value = 1.1;
      const dg = ac.createGain(); dg.gain.value = 0;
      ns.connect(bp); bp.connect(dg); dg.connect(this.master); ns.start();
      this.drift = { g: dg, f: bp };
      this.ready = true;
    } catch (e) { console.warn('[audio]', e); }
  },
  setMuted(m) {
    this.muted = m;
    if (this.master) this.master.gain.value = m ? 0 : 0.5;
    try { localStorage.setItem('nk_mute', m ? '1' : '0'); } catch (e) { /* ignore */ }
  },
  engine(speed, boost, active) {
    if (!this.ready) return;
    const t = this.ac.currentTime;
    const f = 52 + clamp(speed, 0, 46) * 4.7 + (boost ? 30 : 0);
    this.eng.o1.frequency.setTargetAtTime(f, t, 0.06);
    this.eng.o2.frequency.setTargetAtTime(f * 0.5, t, 0.06);
    this.eng.lp.frequency.setTargetAtTime(360 + speed * 22 + (boost ? 500 : 0), t, 0.08);
    this.eng.g.gain.setTargetAtTime(active ? 0.048 + (boost ? 0.03 : 0) : 0, t, 0.12);
  },
  driftSet(on) {
    if (!this.ready) return;
    this.drift.g.gain.setTargetAtTime(on ? 0.05 : 0, this.ac.currentTime, on ? 0.04 : 0.09);
    if (on) this.drift.f.frequency.setTargetAtTime(1300 + Math.random() * 700, this.ac.currentTime, 0.05);
  },
  blip(freq, dur, type, vol, slide) {
    if (!this.ready || this.muted) return;
    dur = dur || 0.12; type = type || 'sine'; vol = vol || 0.16;
    const ac = this.ac, o = ac.createOscillator(), g = ac.createGain();
    o.type = type;
    o.frequency.setValueAtTime(freq, ac.currentTime);
    if (slide) o.frequency.exponentialRampToValueAtTime(Math.max(30, freq * slide), ac.currentTime + dur);
    g.gain.setValueAtTime(vol, ac.currentTime);
    g.gain.exponentialRampToValueAtTime(0.0001, ac.currentTime + dur);
    o.connect(g); g.connect(this.master);
    o.start(); o.stop(ac.currentTime + dur + 0.03);
  },
  noiseBurst(dur, freq, vol) {
    if (!this.ready || this.muted) return;
    dur = dur || 0.25; freq = freq || 900; vol = vol || 0.12;
    const ac = this.ac, s = ac.createBufferSource(); s.buffer = this.noiseBuf;
    const f = ac.createBiquadFilter(); f.type = 'bandpass'; f.frequency.value = freq; f.Q.value = 0.9;
    const g = ac.createGain();
    g.gain.setValueAtTime(vol, ac.currentTime);
    g.gain.exponentialRampToValueAtTime(0.0001, ac.currentTime + dur);
    s.connect(f); f.connect(g); g.connect(this.master);
    s.start(); s.stop(ac.currentTime + dur + 0.03);
  },
  boost() { this.blip(200, 0.36, 'sawtooth', 0.1, 3.4); this.noiseBurst(0.4, 2300, 0.1); },
  countBeep() { this.blip(880, 0.11, 'square', 0.11); },
  goBeep() { this.blip(1320, 0.5, 'square', 0.15); },
  finish() { [523, 659, 784, 1046].forEach((f, i) => setTimeout(() => this.blip(f, 0.24, 'triangle', 0.15), i * 95)); },
  hit() { this.noiseBurst(0.13, 300, 0.16); },
  driftStart() { this.blip(520, 0.16, 'triangle', 0.09, 1.8); },
  click() { this.blip(660, 0.05, 'square', 0.06); },
};

/* ============================================================
 * three.js 初始化
 * ============================================================ */
let renderer, scene, camera, composer, bloomPass;
let skyGroup, worldGroup = null, fxGroup = null;
const cam = { pos: new THREE.Vector3(0, 8, -14), look: new THREE.Vector3(0, 1, 0), fov: 64, shake: 0 };
let attractS = 0;
const TEX = {};
const UNIT_BOX = new THREE.BoxGeometry(1, 1, 1);

function initGL() {
  const canvas = $('gl');
  renderer = new THREE.WebGLRenderer({ canvas, antialias: true, powerPreference: 'high-performance', alpha: false });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, isTouch ? 1.6 : 2));
  renderer.setSize(window.innerWidth, window.innerHeight);
  renderer.outputEncoding = THREE.sRGBEncoding;
  renderer.toneMapping = THREE.ACESFilmicToneMapping;
  renderer.toneMappingExposure = 1.12;

  scene = new THREE.Scene();
  scene.background = new THREE.Color(0x05020e);
  scene.fog = new THREE.FogExp2(0x08031c, 0.0038);

  camera = new THREE.PerspectiveCamera(64, window.innerWidth / window.innerHeight, 0.3, 1500);

  composer = new THREE.EffectComposer(renderer);
  composer.addPass(new THREE.RenderPass(scene, camera));
  if (QS.get('nobloom') !== '1') { // 低配设备 / 调试可用 ?nobloom=1 关闭泛光
    bloomPass = new THREE.UnrealBloomPass(new THREE.Vector2(window.innerWidth, window.innerHeight), isTouch ? 0.7 : 0.9, 0.62, 0.42);
    composer.addPass(bloomPass);
  }

  // 光照
  scene.add(new THREE.HemisphereLight(0x6f5cff, 0x160a2e, 0.95));
  const d1 = new THREE.DirectionalLight(0xc0a8ff, 1.0);
  d1.position.set(-90, 130, 70);
  scene.add(d1);
  const d2 = new THREE.DirectionalLight(0xff3fd0, 0.45);
  d2.position.set(100, 50, -90);
  scene.add(d2);

  buildBackdrop();
  initFX();

  window.addEventListener('resize', onResize);
}

function onResize() {
  const w = window.innerWidth, h = window.innerHeight;
  camera.aspect = w / h;
  camera.updateProjectionMatrix();
  renderer.setSize(w, h);
  composer.setSize(w, h);
}

/* ---------- 天空 / 星星 / 月亮 / 网格地面（常驻，跟随相机） ---------- */
function buildBackdrop() {
  skyGroup = new THREE.Group();
  scene.add(skyGroup);

  const skyMat = new THREE.ShaderMaterial({
    side: THREE.BackSide, depthWrite: false, fog: false,
    uniforms: {
      cTop: { value: new THREE.Color(0x02010a) },
      cMid: { value: new THREE.Color(0x170636) },
      cBot: { value: new THREE.Color(0x070216) },
    },
    vertexShader: 'varying vec3 vP; void main(){ vP = position; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }',
    fragmentShader: [
      'varying vec3 vP; uniform vec3 cTop; uniform vec3 cMid; uniform vec3 cBot;',
      'void main(){',
      '  float h = normalize(vP).y;',
      '  vec3 c = mix(cMid, cBot, smoothstep(0.02, -0.35, h));',
      '  c = mix(c, cTop, smoothstep(0.08, 0.8, h));',
      '  float glow = exp(-abs(h - 0.015) * 16.0);',
      '  c += vec3(0.62, 0.1, 0.52) * glow * 0.42;',
      '  c += vec3(0.05, 0.32, 0.42) * exp(-abs(h + 0.03) * 30.0) * 0.35;',
      '  gl_FragColor = vec4(c, 1.0);',
      '}',
    ].join('\n'),
  });
  const sky = new THREE.Mesh(new THREE.SphereGeometry(1000, 32, 20), skyMat);
  sky.frustumCulled = false;
  sky.renderOrder = -10;
  skyGroup.add(sky);

  // 星星
  const starCount = 900;
  const sp = new Float32Array(starCount * 3);
  const sc = new Float32Array(starCount * 3);
  const rnd = mulberry32(20261222);
  for (let i = 0; i < starCount; i++) {
    const th = rnd() * Math.PI * 2;
    const ph = Math.acos(rnd() * 0.92 + 0.02);
    const r = 900;
    sp[i * 3] = Math.sin(ph) * Math.cos(th) * r;
    sp[i * 3 + 1] = Math.cos(ph) * r * 0.9 + 40;
    sp[i * 3 + 2] = Math.sin(ph) * Math.sin(th) * r;
    const tint = rnd();
    const b = 0.55 + rnd() * 0.45;
    sc[i * 3] = tint < 0.3 ? b : b * 0.7;
    sc[i * 3 + 1] = b * 0.85;
    sc[i * 3 + 2] = tint > 0.7 ? b : b;
  }
  const sg = new THREE.BufferGeometry();
  sg.setAttribute('position', new THREE.BufferAttribute(sp, 3));
  sg.setAttribute('color', new THREE.BufferAttribute(sc, 3));
  const stars = new THREE.Points(sg, new THREE.PointsMaterial({
    size: 2.4, sizeAttenuation: false, vertexColors: true, transparent: true, opacity: 0.85,
    depthWrite: false, fog: false, toneMapped: false,
  }));
  stars.frustumCulled = false;
  skyGroup.add(stars);

  // 赛博月亮（霓虹圆盘 + 光环）
  const mc = document.createElement('canvas'); mc.width = 256; mc.height = 256;
  const mg = mc.getContext('2d');
  const grad = mg.createRadialGradient(128, 128, 10, 128, 128, 128);
  grad.addColorStop(0, 'rgba(255, 140, 235, 0.95)');
  grad.addColorStop(0.42, 'rgba(255, 60, 200, 0.55)');
  grad.addColorStop(0.72, 'rgba(120, 40, 255, 0.16)');
  grad.addColorStop(1, 'rgba(0, 0, 0, 0)');
  mg.fillStyle = grad; mg.fillRect(0, 0, 256, 256);
  mg.strokeStyle = 'rgba(0, 255, 213, 0.75)'; mg.lineWidth = 3;
  mg.beginPath(); mg.arc(128, 128, 88, 0.2, Math.PI * 1.15); mg.stroke();
  const mt = new THREE.CanvasTexture(mc); mt.encoding = THREE.sRGBEncoding;
  const moonMat = new THREE.SpriteMaterial({ map: mt, transparent: true, depthWrite: false, fog: false, blending: THREE.AdditiveBlending, toneMapped: false, opacity: 0.95 });
  const moon = new THREE.Sprite(moonMat);
  moon.scale.set(520, 520, 1);
  moon.position.set(420, 380, -640);
  skyGroup.add(moon);

  // 网格地面
  const gc = document.createElement('canvas'); gc.width = 128; gc.height = 128;
  const gg = gc.getContext('2d');
  gg.fillStyle = '#060314'; gg.fillRect(0, 0, 128, 128);
  gg.strokeStyle = 'rgba(90, 70, 220, 0.42)'; gg.lineWidth = 1.5;
  gg.strokeRect(0.75, 0.75, 126.5, 126.5);
  gg.strokeStyle = 'rgba(0, 255, 213, 0.16)'; gg.lineWidth = 1;
  gg.beginPath(); gg.moveTo(64, 0); gg.lineTo(64, 128); gg.stroke();
  gg.beginPath(); gg.moveTo(0, 64); gg.lineTo(128, 64); gg.stroke();
  const gt = new THREE.CanvasTexture(gc);
  gt.wrapS = gt.wrapT = THREE.RepeatWrapping;
  gt.repeat.set(220, 220);
  gt.encoding = THREE.sRGBEncoding;
  gt.anisotropy = 4;
  const ground = new THREE.Mesh(
    new THREE.PlaneGeometry(4200, 4200),
    new THREE.MeshBasicMaterial({ map: gt, color: 0x8fa2ff })
  );
  ground.rotation.x = -Math.PI / 2;
  ground.position.y = -0.45;
  ground.renderOrder = -5;
  scene.add(ground);
}

/* ============================================================
 * 贴图资源（全局缓存）
 * ============================================================ */
function makeRoadTexture() {
  const c = document.createElement('canvas'); c.width = 256; c.height = 256;
  const g = c.getContext('2d');
  g.fillStyle = '#262b42'; g.fillRect(0, 0, 256, 256);
  // 沥青噪点
  for (let i = 0; i < 1500; i++) {
    const v = 50 + Math.floor(Math.random() * 70);
    g.fillStyle = 'rgba(' + v + ',' + (v + 6) + ',' + (v + 34) + ',' + (0.08 + Math.random() * 0.16) + ')';
    g.fillRect(Math.random() * 256, Math.random() * 256, 1 + Math.random() * 2.5, 1 + Math.random() * 2.5);
  }
  // 细网格
  g.strokeStyle = 'rgba(110, 130, 220, 0.16)'; g.lineWidth = 1;
  for (let i = 0; i <= 256; i += 32) {
    g.beginPath(); g.moveTo(i, 0); g.lineTo(i, 256); g.stroke();
    g.beginPath(); g.moveTo(0, i); g.lineTo(256, i); g.stroke();
  }
  // 路缘亮线
  g.fillStyle = 'rgba(120, 255, 245, 0.9)'; g.fillRect(0, 0, 7, 256); g.fillRect(249, 0, 7, 256);
  g.fillStyle = 'rgba(255, 120, 230, 0.6)'; g.fillRect(20, 0, 3, 256); g.fillRect(233, 0, 3, 256);
  // 中心虚线
  g.fillStyle = 'rgba(240, 248, 255, 0.9)';
  for (let i = 0; i < 256; i += 64) g.fillRect(124, i + 8, 8, 36);
  const t = new THREE.CanvasTexture(c);
  t.wrapS = THREE.ClampToEdgeWrapping;
  t.wrapT = THREE.RepeatWrapping;
  t.encoding = THREE.sRGBEncoding;
  t.anisotropy = 4;
  return t;
}

function makeBoostTexture() {
  const c = document.createElement('canvas'); c.width = 128; c.height = 128;
  const g = c.getContext('2d');
  g.clearRect(0, 0, 128, 128);
  g.fillStyle = 'rgba(0, 190, 255, 0.10)'; g.fillRect(0, 0, 128, 128);
  // 两侧能量边
  g.fillStyle = 'rgba(90, 240, 255, 0.55)'; g.fillRect(2, 0, 5, 128); g.fillRect(121, 0, 5, 128);
  // 箭头（朝 v 增大方向）
  g.strokeStyle = 'rgba(170, 255, 255, 0.98)';
  g.lineWidth = 10; g.lineJoin = 'miter'; g.lineCap = 'butt';
  for (let k = 0; k < 2; k++) {
    const y = 100 - k * 58;
    g.beginPath(); g.moveTo(18, y + 14); g.lineTo(64, y - 16); g.lineTo(110, y + 14); g.stroke();
  }
  const t = new THREE.CanvasTexture(c);
  t.wrapS = THREE.ClampToEdgeWrapping;
  t.wrapT = THREE.RepeatWrapping;
  t.encoding = THREE.sRGBEncoding;
  return t;
}

function makeCheckerTexture() {
  const c = document.createElement('canvas'); c.width = 128; c.height = 32;
  const g = c.getContext('2d');
  for (let y = 0; y < 2; y++) {
    for (let x = 0; x < 8; x++) {
      g.fillStyle = (x + y) % 2 === 0 ? 'rgba(240, 250, 255, 0.95)' : 'rgba(8, 8, 18, 0.95)';
      g.fillRect(x * 16, y * 16, 16, 16);
    }
  }
  const t = new THREE.CanvasTexture(c);
  t.magFilter = THREE.NearestFilter;
  t.encoding = THREE.sRGBEncoding;
  return t;
}

function makeTextTexture(text, color, w, h, fontScale) {
  w = w || 1024; h = h || 256; fontScale = fontScale || 0.6;
  const c = document.createElement('canvas'); c.width = w; c.height = h;
  const g = c.getContext('2d');
  g.clearRect(0, 0, w, h);
  const fpx = Math.floor(h * fontScale);
  g.font = 'italic 900 ' + fpx + 'px "Bahnschrift", "Segoe UI", "Microsoft YaHei", sans-serif';
  g.textAlign = 'center'; g.textBaseline = 'middle';
  g.shadowColor = color; g.shadowBlur = h * 0.12;
  g.fillStyle = color;
  g.fillText(text, w / 2, h / 2 + h * 0.02);
  g.fillText(text, w / 2, h / 2 + h * 0.02);
  g.shadowBlur = 0;
  g.globalAlpha = 0.9; g.fillStyle = '#ffffff';
  g.fillText(text, w / 2, h / 2 + h * 0.02);
  const t = new THREE.CanvasTexture(c);
  t.encoding = THREE.sRGBEncoding;
  t.anisotropy = 4;
  return t;
}

function makeWindowTexture(accent, accent2) {
  const c = document.createElement('canvas'); c.width = 128; c.height = 256;
  const g = c.getContext('2d');
  g.fillStyle = '#05040e'; g.fillRect(0, 0, 128, 256);
  const cols = 6, rows = 16, cw = 128 / cols, ch = 256 / rows;
  for (let r = 0; r < rows; r++) {
    for (let k = 0; k < cols; k++) {
      const lit = Math.random() < 0.4;
      if (lit) {
        g.globalAlpha = 0.3 + Math.random() * 0.7;
        const pick = Math.random();
        g.fillStyle = pick < 0.6 ? accent : pick < 0.85 ? accent2 : '#fff1cc';
        g.fillRect(k * cw + 3, r * ch + 4, cw - 6, ch - 9);
      } else {
        g.globalAlpha = 1;
        g.fillStyle = 'rgba(60, 72, 140, 0.2)';
        g.fillRect(k * cw + 3, r * ch + 4, cw - 6, ch - 9);
      }
    }
  }
  g.globalAlpha = 1;
  if (Math.random() < 0.75) {
    g.fillStyle = accent2; g.globalAlpha = 0.85;
    const x = Math.random() < 0.5 ? 3 : 117;
    g.fillRect(x, 0, 5, 256);
  }
  const t = new THREE.CanvasTexture(c);
  t.encoding = THREE.sRGBEncoding;
  return t;
}

function makeGlowTexture() {
  const c = document.createElement('canvas'); c.width = 128; c.height = 128;
  const g = c.getContext('2d');
  const gr = g.createRadialGradient(64, 64, 2, 64, 64, 64);
  gr.addColorStop(0, 'rgba(255,255,255,1)');
  gr.addColorStop(0.35, 'rgba(255,255,255,0.72)');
  gr.addColorStop(0.7, 'rgba(255,255,255,0.18)');
  gr.addColorStop(1, 'rgba(255,255,255,0)');
  g.fillStyle = gr; g.fillRect(0, 0, 128, 128);
  return new THREE.CanvasTexture(c);
}

function initTextures() {
  if (TEX.inited) return;
  TEX.inited = true;
  TEX.road = makeRoadTexture();
  TEX.boost = makeBoostTexture();
  TEX.checker = makeCheckerTexture();
  TEX.glow = makeGlowTexture();
  TEX.windows = [
    makeWindowTexture('#7ff6ff', '#ff5fd8'),
    makeWindowTexture('#ff7fe6', '#ffe27a'),
    makeWindowTexture('#ffe58a', '#6fe8ff'),
  ];
  TEX.gates = {
    START: makeTextTexture('START', '#00ffd5', 1024, 256, 0.62),
    FINISH: makeTextTexture('FINISH', '#ff2fd6', 1024, 256, 0.62),
  };
  TEX.ads = [
    { tex: makeTextTexture('NEON KART', '#00ffd5', 512, 192, 0.5), color: 0xffffff },
    { tex: makeTextTexture('DRIFT KING', '#ff2fd6', 512, 192, 0.48), color: 0xffffff },
    { tex: makeTextTexture('超频加速', '#ffe14a', 512, 192, 0.55), color: 0xffffff },
    { tex: makeTextTexture('CYBER 2088', '#7fe6ff', 512, 192, 0.46), color: 0xffffff },
  ];
}

/* ============================================================
 * 几何合批构建器
 * ============================================================ */
class GeoBuilder {
  constructor() { this.pos = []; this.uv = []; this.idx = []; }
  get empty() { return this.idx.length === 0; }
  /** 沿采样点生成一条带状面。lf/rf 返回 [x,y,z] */
  addStrip(pts, lf, rf, vScale) {
    const base = this.pos.length / 3;
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      const l = lf(p), r = rf(p);
      this.pos.push(l[0], l[1], l[2], r[0], r[1], r[2]);
      const v = p.s / (vScale || 12);
      this.uv.push(0, v, 1, v);
      if (i > 0) {
        const a = base + (i - 1) * 2, b = a + 1, c = base + i * 2, d = c + 1;
        this.idx.push(a, c, b, b, c, d);
      }
    }
  }
  addGeo(geo, matrix) {
    const pos = geo.attributes.position, uv = geo.attributes.uv, idx = geo.index;
    const base = this.pos.length / 3;
    const v = new THREE.Vector3();
    for (let i = 0; i < pos.count; i++) {
      v.fromBufferAttribute(pos, i).applyMatrix4(matrix);
      this.pos.push(v.x, v.y, v.z);
      this.uv.push(uv ? uv.getX(i) : 0, uv ? uv.getY(i) : 0);
    }
    if (idx) {
      for (let i = 0; i < idx.count; i++) this.idx.push(base + idx.getX(i));
    } else {
      for (let i = 0; i < pos.count; i++) this.idx.push(base + i);
    }
  }
  build(material) {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(this.pos, 3));
    if (this.uv.length) g.setAttribute('uv', new THREE.Float32BufferAttribute(this.uv, 2));
    g.setIndex(this.idx);
    g.computeVertexNormals();
    const m = new THREE.Mesh(g, material);
    m.matrixAutoUpdate = false;
    return m;
  }
}

const _m4 = new THREE.Matrix4();
const _q = new THREE.Quaternion();
const _v3 = new THREE.Vector3();
const _s3 = new THREE.Vector3();
const _e = new THREE.Euler();
function composeMatrix(x, y, z, rotY, sx, sy, sz) {
  _e.set(0, rotY, 0);
  _q.setFromEuler(_e);
  _v3.set(x, y, z);
  _s3.set(sx, sy, sz);
  return _m4.compose(_v3, _q, _s3).clone();
}

/* ============================================================
 * 单局赛道：采样 → 路面/霓虹/护栏/加速带/门/城市装饰
 * ============================================================ */
function sampleFrom(S, len, s) {
  s = clamp(s, 0, len);
  let lo = 0, hi = S.length - 1;
  while (lo < hi - 1) {
    const mid = (lo + hi) >> 1;
    if (S[mid].s <= s) lo = mid; else hi = mid;
  }
  const a = S[lo], b = S[hi];
  const span = b.s - a.s;
  const t = span > 1e-6 ? clamp((s - a.s) / span, 0, 1) : 0;
  const yaw = a.yaw + wrapPI(b.yaw - a.yaw) * t;
  return {
    x: lerp(a.x, b.x, t), y: lerp(a.y, b.y, t), z: lerp(a.z, b.z, t),
    yaw, half: lerp(a.half, b.half, t),
    rx: Math.cos(yaw), rz: -Math.sin(yaw),
  };
}

function buildTrackWorld(trackData) {
  initTextures();
  const segs = trackData.segments || [];
  const samples = [];
  const pieces = [];
  const boostZones = [];
  const jumpPoints = [];
  let startS = 0, finishS = 0;

  const halves = segs.map((sg) => sg.w || 9.5);
  const TRANS = 5.0;
  function halfAt(si, localS, segLen) {
    let h = halves[si];
    const hPrev = si > 0 ? halves[si - 1] : h;
    if (si > 0 && localS < TRANS && Math.abs(hPrev - h) > 1e-3) {
      h = lerp(hPrev, h, 0.5 + 0.5 * (localS / TRANS));
    }
    const hNext = si < segs.length - 1 ? halves[si + 1] : h;
    if (si < segs.length - 1 && segLen - localS < TRANS && Math.abs(hNext - h) > 1e-3) {
      h = lerp(hNext, h, 0.5 + 0.5 * ((segLen - localS) / TRANS));
    }
    return h;
  }

  function pushSeg(pts, si, sg, mod) {
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      if (p.rx === undefined) { p.rx = Math.cos(p.yaw); p.rz = -Math.sin(p.yaw); }
      p.si = si; p.type = sg.t; p.mod = mod;
    }
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      const last = samples[samples.length - 1];
      if (last && Math.abs(last.s - p.s) < 1e-6) continue;
      samples.push(p);
    }
    pieces.push({ pts, si, type: sg.t, mod, dir: sg.d || 0 });
  }

  function straightPts(x0, z0, y0, yaw, len, rise, s0, si, type, mod, fixedHalf) {
    const step = 2.5;
    const n = Math.max(1, Math.round(len / step));
    const fx = Math.sin(yaw), fz = Math.cos(yaw);
    const pts = [];
    for (let i = 0; i <= n; i++) {
      const t = i / n, ls = len * t;
      const half = fixedHalf != null ? fixedHalf : halfAt(si, ls, len);
      pts.push({ x: x0 + fx * ls, y: y0 + rise * t, z: z0 + fz * ls, yaw, half, s: s0 + ls });
    }
    return pts;
  }

  function arcPts(x0, z0, y0, yaw0, R, dir, angle, s0, si, mod, halfFn) {
    const arcLen = R * angle;
    const n = Math.max(4, Math.round(arcLen / 2.2));
    const cx = x0 + dir * R * Math.cos(yaw0);
    const cz = z0 - dir * R * Math.sin(yaw0);
    const pts = [];
    for (let i = 0; i <= n; i++) {
      const a = angle * i / n;
      const yw = yaw0 + dir * a;
      const px = cx - dir * R * Math.cos(yw);
      const pz = cz + dir * R * Math.sin(yw);
      const ls = R * a;
      pts.push({ x: px, y: y0, z: pz, yaw: yw, half: halfFn ? halfFn(ls, arcLen) : 9.5, s: s0 + ls });
    }
    return pts;
  }

  let cur = { x: 0, y: 0, z: 0, yaw: 0, s: 0 };
  const PI = Math.PI;

  for (let si = 0; si < segs.length; si++) {
    const sg = segs[si];
    const t = sg.t;
    const mod = sg.m != null ? sg.m : si;
    const half = halves[si];

    if (t === 'left' || t === 'right') {
      const dir = sg.d === 1 ? 1 : (sg.d === -1 ? -1 : (t === 'right' ? 1 : -1));
      const R = sg.r || 24;
      const pts = arcPts(cur.x, cur.z, cur.y, cur.yaw, R, dir, PI / 2, cur.s, si, mod, (ls, L) => halfAt(si, ls, L));
      const e = pts[pts.length - 1];
      cur = { x: e.x, y: cur.y, z: e.z, yaw: e.yaw, s: e.s };
      pushSeg(pts, si, sg, mod);
    } else if (t === 's') {
      const R = sg.r || 26, dir = sg.d === 1 ? 1 : -1;
      const L1 = R * PI / 4, L2 = R * PI / 2, L3 = R * PI / 4, total = L1 + L2 + L3;
      const hf = (base) => (ls, L) => halfAt(si, clamp(base + ls, 0, total), total);
      const a1 = arcPts(cur.x, cur.z, cur.y, cur.yaw, R, dir, PI / 4, cur.s, si, mod, hf(0));
      const e1 = a1[a1.length - 1];
      const a2 = arcPts(e1.x, e1.z, cur.y, e1.yaw, R, -dir, PI / 2, e1.s, si, mod, hf(L1));
      const e2 = a2[a2.length - 1];
      const a3 = arcPts(e2.x, e2.z, cur.y, e2.yaw, R, dir, PI / 4, e2.s, si, mod, hf(L1 + L2));
      const pts = a1.concat(a2.slice(1), a3.slice(1));
      const e = pts[pts.length - 1];
      cur = { x: e.x, y: cur.y, z: e.z, yaw: e.yaw, s: e.s };
      pushSeg(pts, si, sg, mod);
    } else if (t === 'chicane') {
      const R = sg.r || 20, dir = sg.d === 1 ? 1 : -1;
      const L1 = R * PI / 2, total = R * PI;
      const a1 = arcPts(cur.x, cur.z, cur.y, cur.yaw, R, dir, PI / 2, cur.s, si, mod, (ls) => halfAt(si, ls, total));
      const e1 = a1[a1.length - 1];
      const a2 = arcPts(e1.x, e1.z, cur.y, e1.yaw, R, -dir, PI / 2, e1.s, si, mod, (ls) => halfAt(si, clamp(L1 + ls, 0, total), total));
      const pts = a1.concat(a2.slice(1));
      const e = pts[pts.length - 1];
      cur = { x: e.x, y: cur.y, z: e.z, yaw: e.yaw, s: e.s };
      pushSeg(pts, si, sg, mod);
    } else if (t === 'jump') {
      const len = sg.l || 56;
      const len1 = len * 0.58, len2 = len - len1;
      const p1 = straightPts(cur.x, cur.z, cur.y, cur.yaw, len1, 2.5, cur.s, si, t, mod, half);
      const e1 = p1[p1.length - 1];
      const p2 = straightPts(e1.x, e1.z, e1.y, e1.yaw, len2, 0, e1.s, si, t, mod, half);
      const pts = p1.concat(p2.slice(1));
      jumpPoints.push({ s: e1.s, seg: si, half });
      const e = pts[pts.length - 1];
      cur = { x: e.x, y: e.y, z: e.z, yaw: e.yaw, s: e.s };
      pushSeg(pts, si, sg, mod);
    } else {
      // 直道族：start / straight / boost / narrow / hill / descend / finish
      const len = sg.l || 50;
      const rise = (t === 'hill' || t === 'descend') ? (sg.h || 0) : 0;
      const pts = straightPts(cur.x, cur.z, cur.y, cur.yaw, len, rise, cur.s, si, t, mod, undefined);
      if (t === 'boost') {
        boostZones.push({ s0: cur.s + 2.5, s1: cur.s + len - 2.5, half: Math.min(3.4, half * 0.42), offset: 0 });
      }
      if (t === 'start') startS = cur.s;
      if (t === 'finish') finishS = cur.s;
      const e = pts[pts.length - 1];
      cur = { x: e.x, y: e.y, z: e.z, yaw: e.yaw, s: e.s };
      pushSeg(pts, si, sg, mod);
    }
  }

  const totalLen = samples[samples.length - 1].s;
  const group = new THREE.Group();

  /* ---------- 1. 路面 / 霓虹边线 / 护栏 ---------- */
  const roadBuilders = [new GeoBuilder(), new GeoBuilder(), new GeoBuilder(), new GeoBuilder()];
  const roadTints = [0xc4ccff, 0xffb8ec, 0xa9e2ff, 0xd4c0ff];
  const neonBuilders = NEON_PALETTE.map(() => new GeoBuilder());
  const wallBuilder = new GeoBuilder();
  const boostBuilder = new GeoBuilder();

  for (let pi = 0; pi < pieces.length; pi++) {
    const piece = pieces[pi];
    const pts = piece.pts;
    const rb = roadBuilders[piece.mod % roadBuilders.length];
    rb.addStrip(pts,
      (p) => [p.x - p.rx * p.half, p.y, p.z - p.rz * p.half],
      (p) => [p.x + p.rx * p.half, p.y, p.z + p.rz * p.half], 13);

    const nb = neonBuilders[piece.mod % NEON_PALETTE.length];
    // 路缘霓虹
    nb.addStrip(pts,
      (p) => [p.x - p.rx * (p.half - 0.3), p.y + 0.06, p.z - p.rz * (p.half - 0.3)],
      (p) => [p.x - p.rx * (p.half + 0.05), p.y + 0.06, p.z - p.rz * (p.half + 0.05)], 9);
    nb.addStrip(pts,
      (p) => [p.x + p.rx * (p.half - 0.3), p.y + 0.06, p.z + p.rz * (p.half - 0.3)],
      (p) => [p.x + p.rx * (p.half + 0.05), p.y + 0.06, p.z + p.rz * (p.half + 0.05)], 9);

    // 护栏
    const wallH = piece.type === 'narrow' ? 1.85 : 0.72;
    wallBuilder.addStrip(pts,
      (p) => [p.x - p.rx * (p.half + 0.05), p.y + wallH, p.z - p.rz * (p.half + 0.05)],
      (p) => [p.x - p.rx * (p.half + 0.05), p.y, p.z - p.rz * (p.half + 0.05)], 9);
    wallBuilder.addStrip(pts,
      (p) => [p.x + p.rx * (p.half + 0.05), p.y + wallH, p.z + p.rz * (p.half + 0.05)],
      (p) => [p.x + p.rx * (p.half + 0.05), p.y, p.z + p.rz * (p.half + 0.05)], 9);
    // 护栏顶霓虹
    nb.addStrip(pts,
      (p) => [p.x - p.rx * (p.half + 0.2), p.y + wallH + 0.05, p.z - p.rz * (p.half + 0.2)],
      (p) => [p.x - p.rx * (p.half - 0.02), p.y + wallH + 0.05, p.z - p.rz * (p.half - 0.02)], 9);
    nb.addStrip(pts,
      (p) => [p.x + p.rx * (p.half + 0.2), p.y + wallH + 0.05, p.z + p.rz * (p.half + 0.2)],
      (p) => [p.x + p.rx * (p.half - 0.02), p.y + wallH + 0.05, p.z + p.rz * (p.half - 0.02)], 9);

    // 加速带箭头
    if (piece.type === 'boost') {
      const bw = Math.min(3.4, halves[piece.si] * 0.42);
      boostBuilder.addStrip(pts,
        (p) => [p.x - p.rx * bw, p.y + 0.07, p.z - p.rz * bw],
        (p) => [p.x + p.rx * bw, p.y + 0.07, p.z + p.rz * bw], 6.5);
    }
  }

  roadBuilders.forEach((b, i) => {
    if (b.empty) return;
    const mat = new THREE.MeshStandardMaterial({
      map: TEX.road, color: roadTints[i], roughness: 0.58, metalness: 0.35,
      emissive: 0x05030f, emissiveIntensity: 0.55,
    });
    group.add(b.build(mat));
  });

  neonBuilders.forEach((b, i) => {
    if (b.empty) return;
    const mat = new THREE.MeshBasicMaterial({ color: NEON_PALETTE[i], toneMapped: false });
    group.add(b.build(mat));
  });

  if (!wallBuilder.empty) {
    const mat = new THREE.MeshStandardMaterial({ color: 0x121226, roughness: 0.42, metalness: 0.78, emissive: 0x07071a, side: THREE.DoubleSide });
    group.add(wallBuilder.build(mat));
  }
  if (!boostBuilder.empty) {
    const mat = new THREE.MeshBasicMaterial({
      map: TEX.boost, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false,
      color: 0x99f6ff, toneMapped: false, side: THREE.DoubleSide,
    });
    const m = boostBuilder.build(mat);
    m.renderOrder = 2;
    group.add(m);
  }

  /* ---------- 2. 起终点门 + 起跑/终点棋盘线 ---------- */
  function addGate(sPos, label, colorHex, bannerW) {
    const smp = sampleFrom(samples, totalLen, sPos);
    const g = new THREE.Group();
    g.position.set(smp.x, smp.y, smp.z);
    g.rotation.y = smp.yaw;
    const hw = smp.half + 1.7;
    const H = 9.4;
    const pillarMat = new THREE.MeshStandardMaterial({ color: 0x15152c, metalness: 0.8, roughness: 0.3, emissive: 0x090920 });
    const beamMat = new THREE.MeshStandardMaterial({ color: 0x0e0e22, metalness: 0.7, roughness: 0.35, emissive: 0x080818 });
    const glowMat = new THREE.MeshBasicMaterial({ color: colorHex, toneMapped: false });

    const pillarGeo = new THREE.BoxGeometry(1.0, H, 1.0);
    for (const sx of [-1, 1]) {
      const p = new THREE.Mesh(pillarGeo, pillarMat);
      p.position.set(sx * hw, H / 2, 0);
      g.add(p);
      // 柱身灯带
      const strip = new THREE.Mesh(new THREE.BoxGeometry(0.14, H * 0.82, 0.14), glowMat);
      strip.position.set(sx * (hw - 0.58), H / 2, 0);
      g.add(strip);
      // 柱顶灯
      const top = new THREE.Mesh(new THREE.BoxGeometry(1.3, 0.3, 1.3), glowMat);
      top.position.set(sx * hw, H + 0.15, 0);
      g.add(top);
    }
    const beam = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.0, 1.5, 1.2), beamMat);
    beam.position.set(0, H, 0);
    g.add(beam);
    for (const sy of [-0.78, 0.78]) {
      const edge = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 0.4, 0.12, 1.28), glowMat);
      edge.position.set(0, H + sy, 0);
      g.add(edge);
    }
    // 文字牌（面向来车方向 -z）
    const bw = bannerW || hw * 1.12;
    const bh = bw / 4.6;
    const plane = new THREE.Mesh(
      new THREE.PlaneGeometry(bw, bh),
      new THREE.MeshBasicMaterial({ map: TEX.gates[label], transparent: true, toneMapped: false, depthWrite: false, side: THREE.DoubleSide })
    );
    plane.position.set(0, H, -0.66);
    plane.rotation.y = Math.PI;
    g.add(plane);
    group.add(g);
  }
  const startLineS = 15;
  const finishLineS = finishS + 60;
  addGate(16.5, 'START', 0x00ffd5);
  addGate(finishLineS + 1.5, 'FINISH', 0xff2fd6);

  // 棋盘起跑/终点线
  function addCheckerLine(sPos, wHalf, color) {
    const smp = sampleFrom(samples, totalLen, sPos);
    const geo = new THREE.PlaneGeometry(wHalf * 2, 2.6);
    const mat = new THREE.MeshBasicMaterial({ map: TEX.checker, transparent: true, toneMapped: false, depthWrite: false, color: color || 0xffffff });
    const m = new THREE.Mesh(geo, mat);
    m.position.set(smp.x, smp.y + 0.045, smp.z);
    m.rotation.x = -Math.PI / 2;
    m.rotation.z = -smp.yaw; // 让贴图 v 方向沿赛道
    m.renderOrder = 1;
    group.add(m);
  }
  addCheckerLine(startLineS, sampleFrom(samples, totalLen, startLineS).half - 0.2);
  addCheckerLine(finishLineS, sampleFrom(samples, totalLen, finishLineS).half - 0.2, 0xffc2f2);

  /* ---------- 3. 城市装饰：霓虹楼群 / 路灯 / 广告牌 ---------- */
  const rnd = mulberry32((trackData.seed % 2147483647) ^ 0x9e3779b9);
  const bld = [new GeoBuilder(), new GeoBuilder(), new GeoBuilder()];
  const roofC = new GeoBuilder();
  const roofM = new GeoBuilder();
  const lampPost = new GeoBuilder();
  const lampGlow = new GeoBuilder();
  const adBuilders = [];

  let lastBldS = -100, lastLampS = -100, lastAdS = -100;
  const totalSamples = samples.length;

  // 建筑占地是否压到任意赛道段：赛道会折返/交叉，仅按当前点法线偏移会把楼放进别的路段。
  // 用所有采样点做距离检测（含各自路面半宽），构建阶段一次性执行，开销可接受。
  function overlapsRoad(x, z, radius) {
    for (let j = 0; j < totalSamples; j++) {
      const q = samples[j];
      const need = radius + q.half + 1.2;
      const dx = x - q.x, dz = z - q.z;
      if (dx * dx + dz * dz < need * need) return true;
    }
    return false;
  }

  for (let i = 0; i < totalSamples; i++) {
    const p = samples[i];
    // 楼群
    if (p.s - lastBldS > 15) {
      lastBldS = p.s;
      for (const side of [-1, 1]) {
        if (rnd() < 0.66) {
          const w = 7 + rnd() * 9, d = 7 + rnd() * 10, h = 9 + rnd() * 36;
          const rad = Math.hypot(w, d) * 0.5;
          // 逐次加大横向偏移，直到不与任何赛道段冲突；仍冲突则放弃这栋楼。
          let bx = 0, bz = 0, placed = false;
          for (let attempt = 0; attempt < 5; attempt++) {
            const off = p.half + 8.5 + rad + rnd() * 14 + attempt * 7;
            bx = p.x + p.rx * side * off;
            bz = p.z + p.rz * side * off;
            if (!overlapsRoad(bx, bz, rad)) { placed = true; break; }
          }
          if (!placed) continue;
          const yawB = p.yaw + (rnd() - 0.5) * 0.25;
          const matB = composeMatrix(bx, p.y - 0.5 + h / 2, bz, yawB, w, h, d);
          bld[Math.floor(rnd() * 3)].addGeo(UNIT_BOX, matB);
          // 楼顶霓虹压条
          const qYaw = new THREE.Quaternion().setFromEuler(new THREE.Euler(0, yawB, 0));
          const posTop = new THREE.Vector3(bx, p.y - 0.5 + h + 0.14, bz);
          const cap = new THREE.Matrix4().compose(posTop, qYaw, new THREE.Vector3(w + 0.3, 0.28, d + 0.3));
          (rnd() < 0.5 ? roofC : roofM).addGeo(UNIT_BOX, cap);
        }
      }
    }
    // 路灯
    if (p.s - lastLampS > 21) {
      lastLampS = p.s;
      const side = Math.floor(p.s / 21) % 2 === 0 ? -1 : 1;
      const off = p.half + 1.15;
      const lx = p.x + p.rx * side * off, lz = p.z + p.rz * side * off;
      lampPost.addGeo(UNIT_BOX, composeMatrix(lx, p.y + 3.1, lz, p.yaw, 0.18, 6.2, 0.18));
      const ax = p.x + p.rx * side * (off - 0.55), az = p.z + p.rz * side * (off - 0.55);
      lampGlow.addGeo(UNIT_BOX, composeMatrix(ax, p.y + 6.25, az, p.yaw, 0.95, 0.18, 0.32));
    }
    // 广告牌
    if (p.s - lastAdS > 78 && samples.length > 8) {
      lastAdS = p.s;
      const side = rnd() < 0.5 ? -1 : 1;
      // 广告牌宽 11.5，占地半径约 5.8，同样避开折返路段
      const adRad = 5.8;
      let ax = 0, az = 0, adOk = false;
      for (let attempt = 0; attempt < 4; attempt++) {
        const off = p.half + 6.2 + attempt * 7;
        ax = p.x + p.rx * side * off;
        az = p.z + p.rz * side * off;
        if (!overlapsRoad(ax, az, adRad)) { adOk = true; break; }
      }
      if (!adOk) continue;
      const rot = p.yaw + (side > 0 ? -Math.PI / 2 : Math.PI / 2);
      const idx = Math.floor(rnd() * TEX.ads.length);
      if (!adBuilders[idx]) adBuilders[idx] = new GeoBuilder();
      const qAd = new THREE.Quaternion().setFromEuler(new THREE.Euler(0, rot, 0));
      const mAd = new THREE.Matrix4().compose(new THREE.Vector3(ax, p.y + 6.4, az), qAd, new THREE.Vector3(11.5, 4.3, 1));
      adBuilders[idx].addGeo(new THREE.PlaneGeometry(1, 1), mAd);
      // 广告牌立柱
      lampPost.addGeo(UNIT_BOX, composeMatrix(ax, p.y + 2.2, az, rot, 0.35, 4.4, 0.35));
    }
  }

  bld.forEach((b, i) => {
    if (b.empty) return;
    const mat = new THREE.MeshBasicMaterial({ map: TEX.windows[i], color: 0x7684d2 });
    group.add(b.build(mat));
  });
  if (!roofC.empty) group.add(roofC.build(new THREE.MeshBasicMaterial({ color: 0x00ffd5, toneMapped: false })));
  if (!roofM.empty) group.add(roofM.build(new THREE.MeshBasicMaterial({ color: 0xff2fd6, toneMapped: false })));
  if (!lampPost.empty) group.add(lampPost.build(new THREE.MeshStandardMaterial({ color: 0x1a1a30, roughness: 0.4, metalness: 0.8, emissive: 0x07071a })));
  if (!lampGlow.empty) group.add(lampGlow.build(new THREE.MeshBasicMaterial({ color: 0x9ffcff, toneMapped: false })));
  adBuilders.forEach((b, i) => {
    if (!b || b.empty) return;
    const mat = new THREE.MeshBasicMaterial({ map: TEX.ads[i].tex, transparent: true, toneMapped: false, side: THREE.DoubleSide });
    group.add(b.build(mat));
  });

  /* ---------- 4. 远景天际线（剪影 + 零散星点灯） ---------- */
  const farB = new GeoBuilder();
  const farG = new GeoBuilder();
  for (let k = 0; k < 46; k++) {
    const ang = rnd() * Math.PI * 2;
    const rad = 620 + rnd() * 320;
    const w = 30 + rnd() * 50, h = 60 + rnd() * 190;
    const fx = Math.cos(ang) * rad, fz = Math.sin(ang) * rad;
    farB.addGeo(UNIT_BOX, composeMatrix(fx, h / 2 - 2, fz, rnd() * 1.5, w, h, w * (0.6 + rnd() * 0.6)));
    farG.addGeo(UNIT_BOX, composeMatrix(fx, h + 2, fz, 0, w * 0.9, 1.4, w * 0.7));
  }
  group.add(farB.build(new THREE.MeshBasicMaterial({ color: 0x0a0620 })));
  const farGlowMesh = farG.build(new THREE.MeshBasicMaterial({ color: 0x2a1766 }));
  group.add(farGlowMesh);

  return {
    group, samples, pieces, totalLen, boostZones, jumpPoints,
    startS: startLineS, finishS: finishLineS,
  };
}

function disposeObject(obj) {
  obj.traverse((o) => {
    if (o.geometry && o.geometry !== UNIT_BOX) o.geometry.dispose();
    if (o.material) {
      const mats = Array.isArray(o.material) ? o.material : [o.material];
      for (const m of mats) { if (m && m.dispose) m.dispose(); }
    }
  });
}

function loadWorld(trackData) {
  const built = buildTrackWorld(trackData);
  if (worldGroup) { scene.remove(worldGroup); disposeObject(worldGroup); }
  worldGroup = built.group;
  scene.add(worldGroup);

  W.track = trackData;
  W.samples = built.samples;
  W.pieces = built.pieces;
  W.totalLen = built.totalLen;
  W.boostZones = built.boostZones;
  W.jumpPoints = built.jumpPoints;
  W.startS = built.startS;
  W.finishS = built.finishS;
  W.ready = true;
  buildMinimap();
  attractS = Math.max(0, built.startS + 2);
}

/* ============================================================
 * 赛道查询（最近采样点投影 → 进度 s / 横向偏移 lateral）
 * ============================================================ */
function sampleAtS(s) {
  return sampleFrom(W.samples, W.totalLen, s);
}

function queryTrack(x, z, hint, forceFull) {
  const S = W.samples;
  const n = S.length;
  let best = -1, bestD = Infinity;

  if (!forceFull && hint >= 0) {
    const lo = Math.max(0, hint - 16), hi = Math.min(n - 1, hint + 16);
    for (let i = lo; i <= hi; i++) {
      const p = S[i];
      const dx = x - p.x, dz = z - p.z;
      const d = dx * dx + dz * dz;
      if (d < bestD) { bestD = d; best = i; }
    }
    if (bestD > 28 * 28) best = -1; // 偏离过大 → 全局重搜
  }
  if (best < 0) {
    bestD = Infinity;
    for (let i = 0; i < n; i++) {
      const p = S[i];
      const dx = x - p.x, dz = z - p.z;
      const d = dx * dx + dz * dz;
      if (d < bestD) { bestD = d; best = i; }
    }
  }
  const p = S[best];
  const dx = x - p.x, dz = z - p.z;
  const fx = Math.sin(p.yaw), fz = Math.cos(p.yaw);
  const along = dx * fx + dz * fz;
  const lat = dx * p.rx + dz * p.rz;
  const s = clamp(p.s + along, 0, W.totalLen);
  return {
    idx: best, s, lateral: lat, half: p.half, y: p.y,
    rx: p.rx, rz: p.rz, yaw: p.yaw, type: p.type, si: p.si, mod: p.mod,
  };
}

function gridPos(colorIdx) {
  const row = Math.floor(colorIdx / 2);
  const side = colorIdx % 2 === 0 ? -1 : 1;
  const s = 5 + row * 4.6;
  const smp = sampleAtS(s);
  const lat = side * 2.75;
  return {
    x: smp.x + smp.rx * lat, y: smp.y, z: smp.z + smp.rz * lat, yaw: smp.yaw, s,
  };
}

/* ============================================================
 * 卡丁车模型
 * ============================================================ */
function makeNameSprite(name, colorCss) {
  const c = document.createElement('canvas'); c.width = 256; c.height = 64;
  const g = c.getContext('2d');
  g.font = 'bold 30px "Segoe UI", "PingFang SC", "Microsoft YaHei", sans-serif';
  g.textAlign = 'center'; g.textBaseline = 'middle';
  g.shadowColor = colorCss; g.shadowBlur = 14;
  g.fillStyle = '#ffffff';
  g.fillText(name, 128, 34);
  g.fillText(name, 128, 34);
  const tex = new THREE.CanvasTexture(c);
  tex.minFilter = THREE.LinearFilter;
  tex.encoding = THREE.sRGBEncoding;
  const mat = new THREE.SpriteMaterial({ map: tex, transparent: true, depthTest: false, depthWrite: false, toneMapped: false });
  const sp = new THREE.Sprite(mat);
  sp.scale.set(3.4, 0.85, 1);
  sp.position.y = 2.3;
  sp.renderOrder = 12;
  return sp;
}

function createKartModel(colorIdx, name, showName) {
  const color = PLAYER_COLORS[colorIdx % 4];
  const colorCss = PLAYER_CSS[colorIdx % 4];
  const g = new THREE.Group();
  g.scale.setScalar(1.12);

  const bodyMat = new THREE.MeshStandardMaterial({ color, metalness: 0.55, roughness: 0.3, emissive: color, emissiveIntensity: 0.3 });
  const darkMat = new THREE.MeshStandardMaterial({ color: 0x15151f, metalness: 0.78, roughness: 0.34 });
  const tireMat = new THREE.MeshStandardMaterial({ color: 0x0b0b11, roughness: 0.92, metalness: 0.05 });
  const glowMat = new THREE.MeshBasicMaterial({ color, toneMapped: false });
  const headMat = new THREE.MeshBasicMaterial({ color: 0xe4fdff, toneMapped: false });
  const tailMat = new THREE.MeshBasicMaterial({ color: 0xff2a55, toneMapped: false });
  const visorMat = new THREE.MeshBasicMaterial({ color: 0x0a0a14 });

  // 底盘
  const chassis = new THREE.Mesh(new THREE.BoxGeometry(1.32, 0.26, 2.25), darkMat);
  chassis.position.y = 0.4;
  g.add(chassis);
  // 车身
  const body = new THREE.Mesh(new THREE.BoxGeometry(1.12, 0.34, 1.42), bodyMat);
  body.position.set(0, 0.64, 0.24);
  g.add(body);
  // 前鼻
  const nose = new THREE.Mesh(new THREE.BoxGeometry(0.86, 0.22, 0.54), bodyMat);
  nose.position.set(0, 0.58, 1.22);
  g.add(nose);
  const noseTip = new THREE.Mesh(new THREE.BoxGeometry(1.5, 0.1, 0.14), glowMat);
  noseTip.position.set(0, 0.44, 1.42);
  g.add(noseTip);
  // 侧箱 + 侧灯条
  for (const sx of [-1, 1]) {
    const pod = new THREE.Mesh(new THREE.BoxGeometry(0.34, 0.3, 1.28), bodyMat);
    pod.position.set(sx * 0.77, 0.52, -0.06);
    g.add(pod);
    const strip = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.13, 1.22), glowMat);
    strip.position.set(sx * 0.96, 0.52, -0.06);
    g.add(strip);
  }
  // 座椅靠背
  const seat = new THREE.Mesh(new THREE.BoxGeometry(0.64, 0.56, 0.2), darkMat);
  seat.position.set(0, 0.94, -0.52);
  seat.rotation.x = -0.2;
  g.add(seat);
  // 车手
  const torso = new THREE.Mesh(new THREE.BoxGeometry(0.5, 0.46, 0.34), darkMat);
  torso.position.set(0, 1.0, -0.28);
  g.add(torso);
  const helmetMat = new THREE.MeshStandardMaterial({ color, metalness: 0.6, roughness: 0.18, emissive: color, emissiveIntensity: 0.5 });
  const helmet = new THREE.Mesh(new THREE.SphereGeometry(0.27, 18, 12), helmetMat);
  helmet.position.set(0, 1.4, -0.24);
  g.add(helmet);
  const visor = new THREE.Mesh(new THREE.BoxGeometry(0.38, 0.12, 0.1), visorMat);
  visor.position.set(0, 1.42, 0.0);
  g.add(visor);
  const crest = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.1, 0.44), glowMat);
  crest.position.set(0, 1.66, -0.24);
  g.add(crest);
  // 方向盘
  const steering = new THREE.Mesh(new THREE.TorusGeometry(0.16, 0.035, 6, 14), darkMat);
  steering.position.set(0, 0.98, 0.06);
  steering.rotation.x = -0.55;
  g.add(steering);
  // 尾翼
  const wing = new THREE.Mesh(new THREE.BoxGeometry(1.62, 0.08, 0.36), bodyMat);
  wing.position.set(0, 1.06, -1.1);
  g.add(wing);
  for (const sx of [-1, 1]) {
    const strut = new THREE.Mesh(new THREE.BoxGeometry(0.07, 0.44, 0.12), darkMat);
    strut.position.set(sx * 0.5, 0.86, -1.08);
    g.add(strut);
    const fin = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.28, 0.42), glowMat);
    fin.position.set(sx * 0.83, 1.14, -1.1);
    g.add(fin);
  }
  // 前灯 / 尾灯
  for (const sx of [-1, 1]) {
    const hl = new THREE.Mesh(new THREE.BoxGeometry(0.26, 0.12, 0.08), headMat);
    hl.position.set(sx * 0.34, 0.58, 1.5);
    g.add(hl);
    const tl = new THREE.Mesh(new THREE.BoxGeometry(0.32, 0.11, 0.07), tailMat);
    tl.position.set(sx * 0.42, 0.64, -1.14);
    g.add(tl);
  }

  // 轮子
  const wheels = [];
  const steerPivots = [];
  const tireGeo = new THREE.CylinderGeometry(0.36, 0.36, 0.32, 16);
  tireGeo.rotateZ(Math.PI / 2);
  const wheelSpec = [
    [-0.82, 0.36, 0.82, true], [0.82, 0.36, 0.82, true],
    [-0.86, 0.38, -0.8, false], [0.86, 0.38, -0.8, false],
  ];
  for (const ws of wheelSpec) {
    const wg = new THREE.Group();
    const tire = new THREE.Mesh(tireGeo, tireMat);
    wg.add(tire);
    const spoke = new THREE.Mesh(new THREE.BoxGeometry(0.345, 0.07, 0.64), glowMat);
    wg.add(spoke);
    const spoke2 = new THREE.Mesh(new THREE.BoxGeometry(0.345, 0.62, 0.07), glowMat);
    wg.add(spoke2);
    if (ws[3]) {
      const pivot = new THREE.Group();
      pivot.position.set(ws[0], ws[1], ws[2]);
      pivot.add(wg);
      g.add(pivot);
      steerPivots.push(pivot);
    } else {
      wg.position.set(ws[0], ws[1], ws[2]);
      g.add(wg);
    }
    wheels.push(wg);
  }

  // 车底霓虹光晕
  const underglow = new THREE.Mesh(
    new THREE.PlaneGeometry(3.0, 4.2),
    new THREE.MeshBasicMaterial({
      map: TEX.glow, color, transparent: true, opacity: 0.62,
      blending: THREE.AdditiveBlending, depthWrite: false, toneMapped: false,
    })
  );
  underglow.rotation.x = -Math.PI / 2;
  underglow.position.y = 0.06;
  underglow.renderOrder = 3;
  g.add(underglow);

  // 尾焰（氮气）
  const flameGeo = new THREE.ConeGeometry(0.17, 0.95, 8, 1, true);
  flameGeo.translate(0, 0.475, 0);
  flameGeo.rotateX(-Math.PI / 2);
  const flames = [];
  for (const sx of [-1, 1]) {
    const f = new THREE.Mesh(flameGeo, new THREE.MeshBasicMaterial({
      color: 0x66f2ff, transparent: true, opacity: 0.9,
      blending: THREE.AdditiveBlending, depthWrite: false, toneMapped: false, side: THREE.DoubleSide,
    }));
    f.position.set(sx * 0.32, 0.64, -1.16);
    f.scale.set(0.001, 0.001, 0.001);
    f.renderOrder = 4;
    g.add(f);
    flames.push(f);
  }

  // 远近光点（提升夜间存在感）
  const halo = new THREE.Sprite(new THREE.SpriteMaterial({
    map: TEX.glow, color, transparent: true, opacity: 0.34,
    blending: THREE.AdditiveBlending, depthWrite: false, toneMapped: false,
  }));
  halo.scale.set(4.6, 4.6, 1);
  halo.position.set(0, 0.9, 0);
  g.add(halo);

  let nameSprite = null;
  if (showName && name) {
    nameSprite = makeNameSprite(name, colorCss);
    g.add(nameSprite);
  }

  return { group: g, wheels, steerPivots, flames, underglow, halo, nameSprite, color, colorCss };
}

function createCarEntity(p) {
  const view = createKartModel(p.color, p.name, !p.isLocal);
  scene.add(view.group);
  const car = {
    id: p.id, name: p.name, color: p.color % 4, isLocal: !!p.isLocal,
    x: 0, y: 0, z: 0, yaw: 0, speed: 0, vy: 0, airborne: false,
    s: 0, prevS: 0, lateral: 0, sampleIdx: -1, groundY: 0, segType: '',
    boosting: 0, boostCd: 0, nitroPrev: false, nitro: 0,
    driftActive: false, driftDir: 1, driftTime: 0, driftCharge: 0, driftShow: 0,
    slip: 0, steerSmooth: 0, wallCd: 0, wheelSpin: 0,
    finished: false, finishMs: 0, place: 1, target: null, lastRecv: 0,
    view, hudRow: null, hudPP: null, sparkAcc: 0, flameAcc: 0,
  };
  cars.push(car);
  carsById[car.id] = car;
  if (car.isLocal) localCar = car;
  return car;
}

function clearCars() {
  for (const car of cars) {
    if (car.view && car.view.group) { scene.remove(car.view.group); disposeObject(car.view.group); }
  }
  cars.length = 0;
  localCar = null;
  for (const k in carsById) delete carsById[k];
  const box = $('hud-players');
  if (box) box.innerHTML = '';
}

/* ============================================================
 * 粒子特效
 * ============================================================ */
const FX = { count: 320, head: 0, pos: null, col: null, vel: null, life: null, maxLife: null, geo: null, pts: null };

function initFX() {
  FX.pos = new Float32Array(FX.count * 3);
  FX.col = new Float32Array(FX.count * 3);
  FX.vel = new Float32Array(FX.count * 3);
  FX.life = new Float32Array(FX.count);
  FX.maxLife = new Float32Array(FX.count);
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(FX.pos, 3));
  g.setAttribute('color', new THREE.BufferAttribute(FX.col, 3));
  FX.geo = g;
  const mat = new THREE.PointsMaterial({
    size: 0.46, vertexColors: true, transparent: true, opacity: 0.95,
    blending: THREE.AdditiveBlending, depthWrite: false, sizeAttenuation: true, toneMapped: false,
  });
  FX.pts = new THREE.Points(g, mat);
  FX.pts.frustumCulled = false;
  FX.pts.renderOrder = 6;
  scene.add(FX.pts);
}

function spawnParticle(x, y, z, vx, vy, vz, r, g, b, life) {
  const i = FX.head;
  FX.head = (FX.head + 1) % FX.count;
  FX.pos[i * 3] = x; FX.pos[i * 3 + 1] = y; FX.pos[i * 3 + 2] = z;
  FX.vel[i * 3] = vx; FX.vel[i * 3 + 1] = vy; FX.vel[i * 3 + 2] = vz;
  FX.col[i * 3] = r; FX.col[i * 3 + 1] = g; FX.col[i * 3 + 2] = b;
  FX.life[i] = life; FX.maxLife[i] = life;
}

function updateFX(dt) {
  if (!FX.pos) return;
  const p = FX.pos, c = FX.col, v = FX.vel, l = FX.life, ml = FX.maxLife;
  const decay = Math.exp(-dt * 2.6);
  let any = false;
  for (let i = 0; i < FX.count; i++) {
    if (l[i] <= 0) continue;
    any = true;
    l[i] -= dt;
    if (l[i] <= 0) { c[i * 3] = 0; c[i * 3 + 1] = 0; c[i * 3 + 2] = 0; continue; }
    v[i * 3 + 1] -= 8.5 * dt;
    p[i * 3] += v[i * 3] * dt;
    p[i * 3 + 1] += v[i * 3 + 1] * dt;
    p[i * 3 + 2] += v[i * 3 + 2] * dt;
    const k = Math.exp(-2.4 * dt);
    c[i * 3] *= k; c[i * 3 + 1] *= k; c[i * 3 + 2] *= k;
  }
  if (any || FX.dirty) {
    FX.geo.attributes.position.needsUpdate = true;
    FX.geo.attributes.color.needsUpdate = true;
    FX.dirty = any;
  }
}

function sparksAt(car, n, rgb, spread, up) {
  for (let i = 0; i < n; i++) {
    const a = Math.random() * Math.PI * 2;
    const sp = spread * (0.4 + Math.random());
    spawnParticle(
      car.x + Math.cos(a) * 0.7, car.y + 0.35 + Math.random() * 0.3, car.z + Math.sin(a) * 0.7,
      Math.cos(a) * sp - Math.sin(car.yaw) * car.speed * 0.15,
      up * (0.4 + Math.random()),
      Math.sin(a) * sp - Math.cos(car.yaw) * car.speed * 0.15,
      rgb[0], rgb[1], rgb[2], 0.35 + Math.random() * 0.35
    );
  }
}

function boostFlameFx(car) {
  const rgb = PLAYER_RGB[car.color % 4];
  const fx = Math.sin(car.yaw), fz = Math.cos(car.yaw);
  spawnParticle(
    car.x - fx * 1.4 + (Math.random() - 0.5) * 0.5, car.y + 0.62, car.z - fz * 1.4 + (Math.random() - 0.5) * 0.5,
    -fx * 5 + (Math.random() - 0.5) * 2, 0.6 + Math.random(), -fz * 5 + (Math.random() - 0.5) * 2,
    Math.min(1, rgb[0] + 0.3), Math.min(1, rgb[1] + 0.4), 1, 0.28
  );
}

/* ============================================================
 * 迷你地图
 * ============================================================ */
let mmCtx = null;

function buildMinimap() {
  const canvas = $('minimap');
  if (!canvas) return;
  mmCtx = canvas.getContext('2d');
  const S = W.samples;
  if (!S.length) return;
  const W2 = canvas.width;
  let minX = 1e9, maxX = -1e9, minZ = 1e9, maxZ = -1e9;
  for (const p of S) {
    if (p.x < minX) minX = p.x; if (p.x > maxX) maxX = p.x;
    if (p.z < minZ) minZ = p.z; if (p.z > maxZ) maxZ = p.z;
  }
  const pad = 20;
  const sc = Math.min((W2 - pad * 2) / Math.max(1, maxX - minX), (W2 - pad * 2) / Math.max(1, maxZ - minZ));
  const ox = (W2 - (maxX - minX) * sc) / 2 - minX * sc;
  const oz = (W2 - (maxZ - minZ) * sc) / 2 - minZ * sc;
  W.map = { sc, ox, oz };

  const c = document.createElement('canvas');
  c.width = W2; c.height = W2;
  const g = c.getContext('2d');
  const path = () => {
    g.beginPath();
    for (let i = 0; i < S.length; i += 2) {
      const x = S[i].x * sc + ox, y = S[i].z * sc + oz;
      if (i === 0) g.moveTo(x, y); else g.lineTo(x, y);
    }
    const last = S[S.length - 1];
    g.lineTo(last.x * sc + ox, last.z * sc + oz);
  };
  g.lineJoin = 'round'; g.lineCap = 'round';
  path(); g.strokeStyle = 'rgba(0,0,0,0.7)'; g.lineWidth = 9; g.stroke();
  path(); g.strokeStyle = 'rgba(0,255,213,0.16)'; g.lineWidth = 7; g.stroke();
  path(); g.strokeStyle = 'rgba(0,255,213,0.95)'; g.lineWidth = 2.6; g.shadowColor = '#00ffd5'; g.shadowBlur = 8; g.stroke();
  g.shadowBlur = 0;

  // 模块断点（分断标记）
  let lastMod = -1;
  g.fillStyle = 'rgba(255,225,74,0.85)';
  for (const p of S) {
    if (p.mod !== lastMod) {
      lastMod = p.mod;
      g.beginPath(); g.arc(p.x * sc + ox, p.z * sc + oz, 2.2, 0, 7); g.fill();
    }
  }
  // 起点 / 终点
  const st = sampleAtS(2), fn = sampleAtS(W.finishS);
  g.fillStyle = '#8cff3d'; g.beginPath(); g.arc(st.x * sc + ox, st.z * sc + oz, 5, 0, 7); g.fill();
  g.fillStyle = '#ff2fd6'; g.beginPath(); g.arc(fn.x * sc + ox, fn.z * sc + oz, 5, 0, 7); g.fill();
  W.mapCanvas = c;
}

function drawMinimap() {
  if (!mmCtx || !W.map || !W.mapCanvas) return;
  const canvas = $('minimap');
  const W2 = canvas.width;
  mmCtx.clearRect(0, 0, W2, W2);
  mmCtx.drawImage(W.mapCanvas, 0, 0);
  const m = W.map;
  for (const car of cars) {
    const x = car.x * m.sc + m.ox, y = car.z * m.sc + m.oz;
    mmCtx.fillStyle = PLAYER_CSS[car.color % 4];
    if (car.isLocal) {
      mmCtx.beginPath(); mmCtx.arc(x, y, 5, 0, 7); mmCtx.fill();
      mmCtx.strokeStyle = '#fff'; mmCtx.lineWidth = 1.6; mmCtx.stroke();
    } else {
      mmCtx.fillRect(x - 3.5, y - 3.5, 7, 7);
      mmCtx.strokeStyle = 'rgba(0,0,0,0.8)'; mmCtx.lineWidth = 1.2; mmCtx.strokeRect(x - 3.5, y - 3.5, 7, 7);
    }
  }
}

/* ============================================================
 * 卡丁车物理
 * ============================================================ */
// 触屏转向：轻点 = 小幅修正，长按约 0.2s 打满，便于微调方向
const touchSteer = { dir: 0, since: 0 };
function touchSteerValue() {
  const dir = (touchState.left ? 1 : 0) - (touchState.right ? 1 : 0);
  if (dir === 0) { touchSteer.dir = 0; return 0; }
  const now = performance.now();
  if (dir !== touchSteer.dir) { touchSteer.dir = dir; touchSteer.since = now; }
  const held = (now - touchSteer.since) / 1000;
  return dir * Math.min(1, 0.45 + held * 2.75);
}

function readInput() {
  const kbL = pressed.has('a') || pressed.has('arrowleft');
  const kbR = pressed.has('d') || pressed.has('arrowright');
  const manualThr = pressed.has('w') || pressed.has('arrowup') || touchState.throttle;
  input.brake = pressed.has('s') || pressed.has('arrowdown') || touchState.brake;
  // 自动油门：开启后等同按住油门；踩刹车时自动收油，刹车始终优先
  input.throttle = manualThr || (app.autoThrottle && !input.brake);
  // 相机在车后看向 +Z（yaw=0 时车头朝 +Z），yaw 增大对应屏幕左转，
  // 因此按「右」应减小 yaw：右→-1，左→+1，保证按键方向与屏幕一致。
  let steer = (kbL ? 1 : 0) - (kbR ? 1 : 0);
  if (steer === 0) steer = touchSteerValue(); // 键盘优先，触屏带渐进
  input.steer = steer;
  input.drift = pressed.has(' ') || touchState.drift;
  input.nitro = pressed.has('shift') || touchState.nitro;
}

/* 自动油门开关：状态持久化到 localStorage，并同步菜单 / HUD 两处开关与触屏油门键样式 */
function setAutoThrottle(on, silent) {
  on = !!on;
  app.autoThrottle = on;
  try { localStorage.setItem('nk_autothrottle', on ? '1' : '0'); } catch (e) { /* ignore */ }
  document.body.classList.toggle('auto-thr-on', on);
  ['hud-auto', 'menu-auto'].forEach((id) => {
    const el = $(id);
    if (!el) return;
    el.classList.toggle('on', on);
    el.setAttribute('aria-pressed', on ? 'true' : 'false');
    const b = el.querySelector('b');
    if (b) b.textContent = on ? 'ON' : 'OFF';
  });
  if (!silent) toast(on ? '自动油门：开（刹车时自动收油）' : '自动油门：关', on ? 'good' : '');
}

function toggleAutoThrottle() {
  Sfx.init();
  Sfx.click();
  setAutoThrottle(!app.autoThrottle, false);
}

function autoDrive(car) {
  const look = sampleAtS(Math.min(W.totalLen - 1, car.s + 15));
  const want = Math.atan2(look.x - car.x, look.z - car.z);
  const diff = wrapPI(want - car.yaw);
  input.steer = clamp(diff * 2.4, -1, 1);
  input.throttle = Math.abs(diff) < 0.95;
  input.brake = Math.abs(diff) > 1.35 && car.speed > 13;
  input.drift = false;
  input.nitro = false;
  if (car.nitro >= 1 && Math.abs(diff) < 0.15 && !car.airborne) input.nitro = true;
}

function releaseDrift(car) {
  if (car.driftActive) {
    if (car.driftTime > 0.3 && car.driftCharge > 0.3) {
      const power = 0.5 + car.driftCharge * 0.8;
      car.boosting = Math.max(car.boosting, power);
      car.speed += 2 + car.driftCharge * 1.6;
      car.nitro = Math.min(1, car.nitro + 0.1 + car.driftCharge * 0.2);
      if (car.isLocal) {
        Sfx.boost();
        cam.shake = Math.max(cam.shake, 0.35);
        showMsg(car.driftCharge > 0.85 ? 'SUPER DRIFT!' : 'DRIFT BOOST', 0.6);
      }
      sparksAt(car, 10, PLAYER_RGB[car.color % 4], 6, 3);
    }
  }
  car.driftActive = false;
  car.driftTime = 0;
  car.driftCharge = 0;
}

function stepCar(car, dt, racing) {
  const inp = car.isLocal ? Object.assign({}, input) : { throttle: false, brake: false, steer: 0, drift: false, nitro: false };

  if (!racing) {
    car.speed += (0 - car.speed) * Math.min(1, dt * 3);
    if (car.speed < 0.02) car.speed = 0;
    car.boosting = 0;
    car.slip += (0 - car.slip) * Math.min(1, dt * 8);
    return;
  }

  // 完赛后自动驾驶：沿赛道滑行到终点线后缓缓停下
  if (car.finished && car.isLocal) {
    const ahead = sampleAtS(Math.min(W.totalLen, car.s + 9));
    const want = Math.atan2(ahead.x - car.x, ahead.z - car.z);
    car.steerSmooth += (clamp(wrapPI(want - car.yaw) * 2, -1, 1) - car.steerSmooth) * Math.min(1, dt * 8);
    inp.steer = 0; inp.drift = false; inp.nitro = false;
    if (car.s >= W.finishS + 4) { inp.throttle = false; inp.brake = true; }
    else { inp.throttle = true; inp.brake = false; }
    car.driftActive = false;
    car.driftCharge = 0;
  }

  // 转向平滑
  if (!car.finished) {
    car.steerSmooth += (inp.steer - car.steerSmooth) * Math.min(1, dt * 11);
  }
  const steer = car.steerSmooth;

  // 氮气释放（边沿触发）
  if (inp.nitro && !car.nitroPrev && car.nitro >= 0.999 && car.boosting < 0.4 && !car.finished) {
    car.nitro = 0;
    car.boosting = 2.25;
    Sfx.boost();
    cam.shake = Math.max(cam.shake, 0.5);
    if (car.isLocal) showMsg('N₂O OVERDRIVE!', 0.7);
  }
  car.nitroPrev = inp.nitro;

  // 漂移状态机
  if (!car.finished) {
    const canStart = car.speed > 9 && Math.abs(inp.steer) > 0.2 && !car.airborne;
    if (inp.drift && canStart) {
      if (!car.driftActive) {
        car.driftActive = true;
        car.driftDir = inp.steer > 0 ? 1 : -1;
        car.driftTime = 0;
        car.driftCharge = 0;
        if (car.isLocal) Sfx.driftStart();
      }
    } else if (car.driftActive && (!inp.drift || car.speed < 5)) {
      if (car.isLocal) releaseDrift(car);
      else { car.driftActive = false; car.driftTime = 0; car.driftCharge = 0; }
    }
    if (car.driftActive) {
      car.driftTime += dt;
      car.driftCharge = Math.min(1, car.driftCharge + dt / 0.95);
      if (car.isLocal) car.nitro = Math.min(1, car.nitro + dt * 0.05);
    }
  }

  // 速度
  const boosting = car.boosting > 0;
  if (car.boosting > 0) car.boosting = Math.max(0, car.boosting - dt);
  let maxSp = PHYS.maxSpeed * (boosting ? PHYS.boostMul : 1) * (car.driftActive ? 0.98 : 1);
  if (car.finished) maxSp = car.s >= W.finishS + 4 ? 0 : 12;

  if (inp.throttle && !inp.brake) {
    const acc = PHYS.accel * (boosting ? PHYS.boostAccelMul : 1) * (car.driftActive ? 0.94 : 1);
    if (car.speed < maxSp) car.speed = Math.min(maxSp, car.speed + acc * dt);
  } else if (inp.brake) {
    if (car.speed > 0.4) car.speed = Math.max(0, car.speed - PHYS.brake * dt);
    else if (car.finished) car.speed = 0;
    else car.speed = Math.max(-PHYS.reverseMax, car.speed - 9 * dt);
  } else {
    car.speed = Math.max(0, car.speed - (car.driftActive ? 3.2 : PHYS.drag) * dt);
  }
  if (car.speed > maxSp) car.speed = Math.max(maxSp, car.speed - 22 * dt);

  // 转向
  const spd = Math.abs(car.speed);
  let turn = PHYS.turn * (car.driftActive ? PHYS.driftMul : 1);
  turn *= clamp(spd / 4.5, 0, 1);
  if (car.airborne) turn *= 0.35;
  if (car.speed < 0) turn = -turn;
  if (car.driftActive && !car.finished) {
    const tight = 0.86 + 0.3 * clamp(steer * car.driftDir, -1, 1);
    car.yaw += car.driftDir * turn * tight * dt;
  } else if (!car.finished) {
    car.yaw += steer * turn * dt;
  } else {
    car.yaw += car.steerSmooth * turn * dt;
  }

  // 位移
  const fx = Math.sin(car.yaw), fz = Math.cos(car.yaw);
  let nx = car.x + fx * car.speed * dt;
  let nz = car.z + fz * car.speed * dt;

  // 车车软碰撞（本地车被其他车挤开）
  if (car.isLocal) {
    for (let i = 0; i < cars.length; i++) {
      const o = cars[i];
      if (o === car) continue;
      const ddx = nx - o.x, ddz = nz - o.z;
      const d2 = ddx * ddx + ddz * ddz;
      const minD = 2.05;
      if (d2 > 1e-4 && d2 < minD * minD) {
        const d = Math.sqrt(d2);
        const push = (minD - d) * 0.55;
        nx += ddx / d * push;
        nz += ddz / d * push;
        car.speed *= 0.988;
      }
    }
  }

  // 赛道约束
  let q = queryTrack(nx, nz, car.sampleIdx, false);
  const lim = q.half - 0.82;
  if (Math.abs(q.lateral) > lim) {
    const sgn = q.lateral > 0 ? 1 : -1;
    const over = Math.abs(q.lateral) - lim;
    nx -= q.rx * over * sgn;
    nz -= q.rz * over * sgn;
    const into = fx * q.rx * sgn + fz * q.rz * sgn; // 朝向墙外的分量
    if (Math.abs(car.speed) > 1.5) {
      if (into > 0.28) {
        car.speed *= 0.8;
        if (car.isLocal && car.wallCd <= 0 && Math.abs(car.speed) > 4) {
          car.wallCd = 0.22;
          Sfx.hit();
          cam.shake = Math.max(cam.shake, 0.55);
          sparksAt(car, 14, PLAYER_RGB[car.color % 4], 5, 4);
        }
      } else {
        car.speed *= 0.992;
      }
      // 朝向沿墙切向修正
      let targetYaw = q.yaw;
      if (Math.abs(wrapPI(q.yaw + Math.PI - car.yaw)) < Math.abs(wrapPI(q.yaw - car.yaw))) targetYaw = q.yaw + Math.PI;
      const yDiff = wrapPI(targetYaw - car.yaw);
      if (Math.abs(yDiff) < 1.45) car.yaw += clamp(yDiff, -0.75, 0.75) * Math.min(1, dt * 8);
    }
    q = queryTrack(nx, nz, q.idx, false);
  }
  car.wallCd = Math.max(0, (car.wallCd || 0) - dt);

  // 跳台起跳
  const gy = q.y;
  if (!car.airborne) {
    for (let i = 0; i < W.jumpPoints.length; i++) {
      const jp = W.jumpPoints[i];
      if (car.prevS < jp.s && q.s >= jp.s && car.speed > 12) {
        car.airborne = true;
        car.vy = 4.4 + Math.min(24, car.speed) * 0.18;
        car.y = Math.max(car.y, gy);
        if (car.isLocal) { Sfx.blip(320, 0.24, 'triangle', 0.1, 2.1); showMsg('JUMP!', 0.45); }
      }
    }
  }

  if (car.airborne) {
    car.vy -= 25 * dt;
    car.y += car.vy * dt;
    if (car.y <= gy + 0.02 && car.vy < 0) {
      car.y = gy;
      car.airborne = false;
      car.vy = 0;
      if (car.isLocal) { Sfx.hit(); sparksAt(car, 8, [1, 1, 1], 3, 2); }
    }
  } else {
    car.y += (gy - car.y) * Math.min(1, dt * 18);
    if (Math.abs(gy - car.y) < 0.005) car.y = gy;
  }

  // 加速带
  car.boostCd = Math.max(0, (car.boostCd || 0) - dt);
  if (car.boostCd <= 0 && !car.finished) {
    for (let i = 0; i < W.boostZones.length; i++) {
      const bz = W.boostZones[i];
      if (q.s >= bz.s0 && q.s <= bz.s1 && Math.abs(q.lateral - bz.offset) < bz.half + 0.55) {
        car.boosting = Math.max(car.boosting, 1.1);
        car.nitro = Math.min(1, car.nitro + 0.22);
        car.boostCd = 1.25;
        if (car.isLocal) { Sfx.boost(); cam.shake = Math.max(cam.shake, 0.45); showMsg('BOOST PAD!', 0.55); }
        sparksAt(car, 10, [0.3, 0.95, 1], 4, 3);
        break;
      }
    }
  }

  // 视觉侧滑角
  const targetSlip = car.driftActive ? -car.driftDir * 0.42 : 0;
  car.slip += (targetSlip - car.slip) * Math.min(1, dt * 9);

  // 写入状态
  car.prevS = car.s;
  car.x = nx; car.z = nz; car.y = car.y;
  car.s = q.s;
  car.lateral = q.lateral;
  car.sampleIdx = q.idx;
  car.groundY = gy;
  car.segType = q.type;

  // 本地冲线判定
  if (car.isLocal && !car.finished && q.s >= W.finishS && car.speed > 0) {
    onLocalFinish();
  }
}

function syncCarView(car, dt) {
  const v = car.view;
  if (!v) return;
  v.group.position.set(car.x, car.y, car.z);
  v.group.rotation.y = car.yaw + car.slip;
  // 漂移侧倾
  const targetRoll = car.driftActive ? -car.driftDir * 0.13 : 0;
  v.group.rotation.z += (targetRoll - v.group.rotation.z) * Math.min(1, dt * 8);

  // 轮子滚动
  car.wheelSpin += car.speed * dt / 0.36;
  for (let i = 0; i < v.wheels.length; i++) v.wheels[i].rotation.x = car.wheelSpin;
  const steerAngle = car.driftActive ? car.driftDir * 0.34 : car.steerSmooth * 0.4;
  for (let i = 0; i < v.steerPivots.length; i++) {
    v.steerPivots[i].rotation.y += (steerAngle - v.steerPivots[i].rotation.y) * Math.min(1, dt * 12);
  }

  // 尾焰
  const boosting = car.boosting > 0;
  for (let i = 0; i < v.flames.length; i++) {
    const f = v.flames[i];
    if (boosting) {
      const sc = 0.85 + Math.random() * 0.55;
      f.scale.set(1, 1, sc);
      f.material.opacity = 0.55 + Math.random() * 0.4;
    } else {
      f.scale.set(0.001, 0.001, 0.001);
    }
  }
  // 底光呼吸
  v.underglow.material.opacity = 0.5 + Math.sin(performance.now() * 0.004 + car.color) * 0.1 + (boosting ? 0.25 : 0);
  v.halo.material.opacity = 0.28 + (boosting ? 0.18 : 0) + Math.sin(performance.now() * 0.005 + car.id.length) * 0.05;

}

/* 远程车：插值到最新收到状态 */
function interpRemote(car, dt) {
  const t = car.target;
  if (!t) return;
  const k = 1 - Math.exp(-dt * 13);
  car.x += (t.x - car.x) * k;
  car.y += (t.y - car.y) * k;
  car.z += (t.z - car.z) * k;
  car.yaw += wrapPI(t.yaw - car.yaw) * k;
  car.speed = t.speed;
  car.s = t.s;
  const wasDrift = car.driftActive;
  car.driftActive = (t.flags & 1) !== 0;
  if (car.driftActive) car.driftDir = (t.flags & 2) ? 1 : -1;
  if (car.driftActive && !wasDrift) { car.driftTime = 0; }
  if (car.driftActive) car.driftTime += dt;
  car.driftShow = car.driftActive ? Math.min(1, car.driftShow + dt * 6) : Math.max(0, car.driftShow - dt * 4);
  car.boosting = (t.flags & 4) ? 0.2 : 0;
  const targetSlip = car.driftActive ? -car.driftDir * 0.42 : 0;
  car.slip += (targetSlip - car.slip) * Math.min(1, dt * 9);
  car.steerSmooth = car.driftActive ? car.driftDir : clamp(wrapPI(t.yaw - car.yaw) * 3, -1, 1);
}

/* 远程车特效（漂移火花 / 氮气尾焰） */
function remoteFx(car, dt) {
  if (!car.target) return;
  if (car.driftActive) {
    car.sparkAcc += dt;
    if (car.sparkAcc > 0.035) {
      car.sparkAcc = 0;
      const fx = Math.sin(car.yaw), fz = Math.cos(car.yaw);
      const rgb = PLAYER_RGB[car.color % 4];
      spawnParticle(
        car.x - fx * 1.0 + (Math.random() - 0.5) * 0.6, car.y + 0.2, car.z - fz * 1.0 + (Math.random() - 0.5) * 0.6,
        (Math.random() - 0.5) * 3, 1 + Math.random() * 2, (Math.random() - 0.5) * 3,
        rgb[0], rgb[1], rgb[2], 0.32
      );
    }
  }
  if (car.boosting > 0) {
    car.flameAcc += dt;
    if (car.flameAcc > 0.045) {
      car.flameAcc = 0;
      boostFlameFx(car);
    }
  }
}

/* 本地车持续特效 */
function localFx(car, dt) {
  if (car.driftActive) {
    car.sparkAcc += dt;
    if (car.sparkAcc > 0.028) {
      car.sparkAcc = 0;
      const fx = Math.sin(car.yaw), fz = Math.cos(car.yaw);
      const rgb = PLAYER_RGB[car.color % 4];
      // 漂移火花从后轮两侧喷出
      const side = car.driftDir;
      const sx = car.x - fx * 1.0 + Math.cos(car.yaw) * side * 0.85;
      const sz = car.z - fz * 1.0 - Math.sin(car.yaw) * side * 0.85;
      spawnParticle(
        sx, car.y + 0.25, sz,
        (Math.random() - 0.5) * 3 - fx * 2, 1.2 + Math.random() * 2.4, (Math.random() - 0.5) * 3 - fz * 2,
        1, 0.92 - car.driftCharge * 0.4, 0.35 + car.driftCharge * 0.6, 0.3 + car.driftCharge * 0.25
      );
    }
  }
  if (car.boosting > 0) {
    car.flameAcc += dt;
    if (car.flameAcc > 0.03) {
      car.flameAcc = 0;
      boostFlameFx(car);
    }
  }
}

/* ============================================================
 * 相机
 * ============================================================ */
function resetChaseCamera() {
  if (!localCar) return;
  const fx = Math.sin(localCar.yaw), fz = Math.cos(localCar.yaw);
  cam.pos.set(localCar.x - fx * 10, localCar.y + 4.6, localCar.z - fz * 10);
  cam.look.set(localCar.x + fx * 5, localCar.y + 1.4, localCar.z + fz * 5);
  cam.fov = 64;
  cam.shake = 0;
}

function updateChaseCamera(dt) {
  const car = localCar;
  if (!car) return;
  const spd = Math.abs(car.speed);
  const fx = Math.sin(car.yaw), fz = Math.cos(car.yaw);
  const boosting = car.boosting > 0;
  const back = 8.3 + clamp(spd, 0, 45) * 0.055 + (boosting ? 1.2 : 0);
  const height = 3.55 + clamp(spd, 0, 45) * 0.02;
  const tx = car.x - fx * back, ty = car.y + height, tz = car.z - fz * back;
  const k = 1 - Math.exp(-dt * 5.5);
  cam.pos.x += (tx - cam.pos.x) * k;
  cam.pos.y += (ty - cam.pos.y) * k;
  cam.pos.z += (tz - cam.pos.z) * k;

  const lx = car.x + fx * 6, ly = car.y + 1.5, lz = car.z + fz * 6;
  const kl = 1 - Math.exp(-dt * 8.5);
  cam.look.x += (lx - cam.look.x) * kl;
  cam.look.y += (ly - cam.look.y) * kl;
  cam.look.z += (lz - cam.look.z) * kl;

  camera.position.copy(cam.pos);
  camera.lookAt(cam.look);
  // 转向微侧倾
  camera.rotateZ(-car.steerSmooth * 0.03 * clamp(spd / 26, 0, 1));
  if (cam.shake > 0.001) {
    cam.shake = Math.max(0, cam.shake - dt * 2.6);
    camera.position.x += (Math.random() - 0.5) * cam.shake * 0.35;
    camera.position.y += (Math.random() - 0.5) * cam.shake * 0.35;
  }
  const targetFov = 62 + clamp(spd, 0, 60) * 0.62 + (boosting ? 6 : 0);
  cam.fov += (targetFov - cam.fov) * Math.min(1, dt * 4);
  camera.fov = cam.fov;
  camera.updateProjectionMatrix();
}

function updateAttractCamera(dt) {
  if (!W.ready || !W.samples.length) return;
  attractS += dt * 23;
  const len = W.totalLen;
  if (attractS > len - 10) attractS = 0;
  const p = sampleAtS(attractS);
  const look = sampleAtS(Math.min(len, attractS + 26));
  const t = performance.now() * 0.00035;
  camera.position.set(p.x + p.rx * Math.sin(t) * 2.4, p.y + 6.9 + Math.sin(t * 1.7) * 0.7, p.z + p.rz * Math.sin(t) * 2.4);
  camera.lookAt(look.x, look.y + 1.6, look.z);
  camera.rotation.z += Math.sin(t * 0.7) * 0.02;
  cam.fov = 72;
  camera.fov = 72;
  camera.updateProjectionMatrix();
}

/* ============================================================
 * HUD
 * ============================================================ */
let hudCache = {};
function setText(id, v) {
  if (hudCache[id] === v) return;
  hudCache[id] = v;
  const el = $(id);
  if (el) el.textContent = v;
}

let msgTimer = 0;
function showMsg(text, dur) {
  const el = $('hud-msg');
  if (!el) return;
  el.textContent = text;
  el.classList.remove('show');
  void el.offsetWidth;
  el.classList.add('show');
  clearTimeout(msgTimer);
  msgTimer = setTimeout(() => el.classList.remove('show'), (dur || 0.9) * 1000);
}

function computeStandings() {
  const list = cars.slice();
  list.sort((a, b) => {
    if (a.finished && b.finished) return a.finishMs - b.finishMs;
    if (a.finished) return -1;
    if (b.finished) return 1;
    return b.s - a.s;
  });
  for (let i = 0; i < list.length; i++) list[i].place = i + 1;
  return list;
}

function buildHudPlayers() {
  const box = $('hud-players');
  box.innerHTML = '';
  for (const car of cars) {
    const row = document.createElement('div');
    row.className = 'hud-pl' + (car.isLocal ? ' me' : '');
    row.style.setProperty('--pc', PLAYER_CSS[car.color % 4]);
    const dot = document.createElement('span'); dot.className = 'dot';
    const pn = document.createElement('span'); pn.className = 'pn'; pn.textContent = car.name + (car.isLocal ? ' (YOU)' : '');
    const pp = document.createElement('span'); pp.className = 'pp'; pp.textContent = 'P' + (car.color + 1);
    row.appendChild(dot); row.appendChild(pn); row.appendChild(pp);
    car.hudRow = row; car.hudPP = pp;
    box.appendChild(row);
  }
}

let hudTick = 0;
function updateHUD(now) {
  if (!localCar || !W.ready) return;
  const standings = computeStandings();
  const me = localCar;

  // 玩家列表
  for (let i = 0; i < standings.length; i++) {
    const c = standings[i];
    if (!c.hudRow) continue;
    c.hudRow.style.order = String(i);
    const label = c.finished ? 'FINISH' : 'P' + (i + 1);
    if (c.hudPP.textContent !== label) c.hudPP.textContent = label;
    c.hudRow.classList.toggle('done', c.finished);
  }

  // 名次
  setText('hud-place', String(me.place));
  const placeEl = $('hud-place').parentElement;
  if (app.lastPlace !== me.place) {
    if (app.lastPlace > 0 && app.phase === 'racing' && !me.finished) {
      if (me.place < app.lastPlace) showMsg(me.place === 1 ? '领先！P1' : '超越！P' + me.place, 0.7);
      else showMsg('被超越 P' + me.place, 0.7);
    }
    app.lastPlace = me.place;
    placeEl.classList.toggle('p1', me.place === 1);
  }

  // 计时
  let elapsed = 0;
  if (me.finished) elapsed = me.finishMs;
  else if (app.phase === 'racing') elapsed = Math.max(0, now - app.raceStartPerf);
  setText('hud-time', (elapsed / 1000).toFixed(2));

  // 进度
  const prog = clamp(me.s / W.finishS, 0, 1) * 100;
  const fill = $('hud-progress-fill');
  if (Math.abs((fill._p || -1) - prog) > 0.05) { fill._p = prog; fill.style.width = prog.toFixed(1) + '%'; }

  // 速度
  const kmh = Math.round(Math.abs(me.speed) * 6.4);
  setText('hud-speed', String(kmh));
  const sf = clamp(Math.abs(me.speed) / (PHYS.maxSpeed * PHYS.boostMul), 0, 1) * 100;
  const sfill = $('hud-speed-fill');
  if (Math.abs((sfill._p || -1) - sf) > 0.5) { sfill._p = sf; sfill.style.width = sf.toFixed(0) + '%'; }

  // 氮气 / 漂移
  const np = Math.round(me.nitro * 100);
  const nfill = $('hud-nitro-fill');
  if (Math.abs((nfill._p || -1) - np) > 0.5) {
    nfill._p = np; nfill.style.width = np + '%';
    nfill.classList.toggle('full', me.nitro >= 0.999);
  }
  let driftPct = 0;
  if (me.driftActive) driftPct = Math.round(me.driftCharge * 100);
  const dfill = $('hud-drift-fill');
  if (Math.abs((dfill._p || -1) - driftPct) > 0.5) { dfill._p = driftPct; dfill.style.width = driftPct + '%'; }

  // Ping
  if (net.connected) setText('hud-ping', Math.round(app.ping) + 'ms');

  // 小地图（每 2 帧）
  hudTick++;
  if ((hudTick & 1) === 0) drawMinimap();
}

/* ============================================================
 * 倒计时 / 比赛流程
 * ============================================================ */
function hideCountdown() {
  $('countdown').classList.add('hidden');
  app.cdLabel = null;
}

function updateCountdownUI(remain) {
  const n = Math.ceil(remain / 1000);
  let label;
  if (n >= 4) label = 'READY';
  else if (n >= 1) label = String(n);
  else label = 'GO!';
  if (label === app.cdLabel) return;
  app.cdLabel = label;
  const el = $('cd-label');
  el.textContent = label;
  el.classList.remove('go');
  el.style.animation = 'none';
  void el.offsetWidth;
  el.style.animation = '';
  $('cd-sub').textContent = '赛道已随机生成 · 准备发车';
  if (label === '3' || label === '2' || label === '1') Sfx.countBeep();
}

function beginGo() {
  app.phase = 'racing';
  app.raceStartPerf = performance.now() + Math.min(0, app.startAtLocal - Date.now());
  app.lastPlace = 0;
  const el = $('cd-label');
  el.textContent = 'GO!';
  el.classList.add('go');
  el.style.animation = 'none';
  void el.offsetWidth;
  el.style.animation = '';
  $('cd-sub').textContent = 'FIRST ACROSS THE LINE WINS';
  Sfx.goBeep();
  cam.shake = 0.5;
  clearTimeout(app.goTimer);
  app.goTimer = setTimeout(() => { $('countdown').classList.add('hidden'); app.cdLabel = null; }, 780);
}

function setupRace(opts) {
  clearCars();
  clearTimeout(app.goTimer);
  clearTimeout(app.soloTimer);
  app.solo = !!opts.solo;
  app.rid = opts.rid || '';
  app.phase = 'countdown';
  app.cdLabel = null;
  app.lastPlace = 0;
  app.raceStartPerf = 0;
  app.autoPilot = FORCE_AUTO;
  hudCache = {};

  $('menu').classList.add('hidden');
  $('lobby').classList.add('hidden');
  $('result').classList.add('hidden');
  $('hud').classList.remove('hidden');
  $('hud-finish').classList.add('hidden');
  $('hud-msg').classList.remove('show');
  if (isTouch) $('touch').classList.remove('hidden');

  $('hud-total').textContent = String(opts.players.length);
  $('hud-trackname').textContent = W.track.name;
  $('hud-tracken').textContent = W.track.nameEn + ' · ' + Math.round(W.track.estLen) + 'M · SEED ' + W.track.seed;
  $('hud-code').textContent = opts.solo ? 'SOLO' : ('ROOM ' + net.code);
  $('hud-ping').textContent = '';

  // 车轮/进度条状态复位
  $('hud-progress-fill')._p = -1;
  $('hud-speed-fill')._p = -1;
  $('hud-nitro-fill')._p = -1;
  $('hud-drift-fill')._p = -1;

  for (const p of opts.players) {
    const car = createCarEntity(p);
    const g = gridPos(car.color);
    car.x = g.x; car.y = g.y; car.z = g.z; car.yaw = g.yaw; car.s = g.s; car.prevS = g.s;
    const q = queryTrack(car.x, car.z, -1, true);
    car.sampleIdx = q.idx; car.s = q.s;
    syncCarView(car, 0.016);
  }
  buildHudPlayers();

  app.startAtLocal = opts.startAtLocal || (Date.now() + (opts.countdownMs || 4200));
  const remain = app.startAtLocal - Date.now();
  $('countdown').classList.remove('hidden');
  $('cd-sub').textContent = '赛道已随机生成 · 准备发车';
  $('cd-label').textContent = 'READY';
  $('cd-label').classList.remove('go');
  $('cd-label').style.animation = 'none';
  void $('cd-label').offsetWidth;
  $('cd-label').style.animation = '';
  app.cdLabel = 'READY';
  if (remain <= 0) beginGo();

  resetChaseCamera();
  updateAttractOrChase();
  Sfx.engine(0, false, false);
  Sfx.driftSet(false);
}

function updateAttractOrChase() {
  if (!localCar) return;
  camera.position.copy(cam.pos);
  camera.lookAt(cam.look);
  camera.fov = cam.fov;
  camera.updateProjectionMatrix();
}

function onLocalFinish() {
  const car = localCar;
  if (!car || car.finished) return;
  if (car.driftActive) releaseDrift(car);
  car.finished = true;
  car.finishMs = Math.max(1, Math.round(performance.now() - app.raceStartPerf));
  car.boosting = 0;
  Sfx.finish();
  Sfx.driftSet(false);
  $('hud-finish').classList.remove('hidden');
  $('hud-finish-time').textContent = fmtTime(car.finishMs) + ' 秒';
  cam.shake = 0.8;

  if (app.solo) {
    app.soloTimer = setTimeout(() => soloResult(car.finishMs), 1500);
  } else {
    netSend({ t: 'f', ms: car.finishMs, rid: app.rid });
  }
}

async function soloResult(ms) {
  if (app.phase === 'menu') return;
  app.phase = 'result';
  Sfx.engine(0, false, false);
  const me = getMe();
  let extra = null;
  try {
    extra = await api('/api/solo/result', {
      id: me.id, name: me.name, ms,
      trackName: W.track.name, trackNameEn: W.track.nameEn, seed: W.track.seed, estLen: W.track.estLen,
    });
  } catch (e) { console.warn('保存成绩失败', e); }
  showResults({
    solo: true,
    results: [{ id: me.id, name: me.name, color: 0, timeMs: ms, rank: 1 }],
    extra,
  });
}

function showResults(opts) {
  app.phase = 'result';
  Sfx.engine(0, false, false);
  Sfx.driftSet(false);
  clearTimeout(app.goTimer);
  hideCountdown();
  $('hud').classList.add('hidden');
  $('touch').classList.add('hidden');
  $('menu').classList.add('hidden');
  $('lobby').classList.add('hidden');
  $('result').classList.remove('hidden');

  const solo = !!opts.solo;
  $('result-kicker').textContent = solo ? 'TIME ATTACK COMPLETE' : 'RACE COMPLETE · ROOM ' + (net.code || '----');
  $('result-title').textContent = solo ? '计时完成' : '比赛结算';
  $('result-track').textContent = (W.track ? W.track.name + ' / ' + W.track.nameEn + ' · ' + Math.round(W.track.estLen) + 'M · SEED ' + W.track.seed : '');

  const list = $('result-list');
  list.innerHTML = '';
  const results = opts.results || [];
  const myId = net.id || getMe().id;
  for (const r of results) {
    const row = document.createElement('div');
    const isMe = r.id === myId;
    row.className = 'res-row' + (isMe ? ' me' : '');
    row.style.setProperty('--sc', PLAYER_CSS[(r.color || 0) % 4]);

    const rp = document.createElement('div'); rp.className = 'rp'; rp.textContent = String(r.rank);
    const rn = document.createElement('div'); rn.className = 'rn';
    const didFinish = r.timeMs > 0;
    const nameTxt = document.createTextNode(r.name + (isMe ? '（你）' : ''));
    rn.appendChild(nameTxt);
    const sub = document.createElement('small');
    sub.textContent = (didFinish ? (r.rank === 1 ? 'WINNER · 冠军' : 'FINISHER · 完赛') : 'DNF · 未完赛') + ' · ' + PLAYER_CODENAME[(r.color || 0) % 4];
    rn.appendChild(sub);
    const rtm = document.createElement('div');
    rtm.className = 'rtm' + (didFinish ? '' : ' dnf');
    rtm.textContent = didFinish ? fmtTime(r.timeMs) + 's' : 'DNF 未完赛';
    const badge = document.createElement('div');
    badge.className = 'rbadge';
    badge.textContent = didFinish && r.rank === 1 ? '★ BEST' : (isMe ? 'YOU' : '');
    if (!badge.textContent) badge.style.visibility = 'hidden';
    row.appendChild(rp); row.appendChild(rn); row.appendChild(rtm); row.appendChild(badge);
    list.appendChild(row);
  }

  // 底部提示 + 按钮
  const hint = $('result-hint');
  const againBtn = $('btn-again');
  const menuBtn = $('btn-result-menu');
  if (solo) {
    const ex = opts.extra;
    if (ex) {
      hint.innerHTML = (ex.isNewBest ? '<b>新纪录！</b> ' : '最佳成绩 ' + fmtTime(ex.bestMs) + 's · ') +
        '已写入内嵌数据库 · 排行榜第 <b>' + (ex.rank || '-') + '</b> 名';
    } else {
      hint.textContent = '成绩已生成（本地服务器未连接，未写入排行榜）';
    }
    againBtn.classList.remove('hidden');
    againBtn.disabled = false;
    againBtn.querySelector('b').textContent = '再来一局';
    againBtn.querySelector('small').textContent = 'NEW RANDOM TRACK';
    menuBtn.textContent = '返回主菜单';
  } else if (net.isHost) {
    hint.innerHTML = '你是房主 · 点击「再来一局」将<b>重新随机生成一条全新赛道</b>';
    againBtn.classList.remove('hidden');
    againBtn.disabled = false;
    againBtn.querySelector('b').textContent = '再来一局';
    againBtn.querySelector('small').textContent = 'NEW RANDOM TRACK';
    menuBtn.textContent = '离开房间';
  } else {
    hint.innerHTML = '<span class="warn">等待房主开始下一局…</span> 新一局会随机生成全新赛道';
    againBtn.classList.add('hidden');
    menuBtn.textContent = '离开房间';
  }
}

/* ============================================================
 * 房间 / 网络
 * ============================================================ */
function getMe() {
  let id = '';
  try { id = localStorage.getItem('nk_id') || ''; } catch (e) { /* ignore */ }
  if (!id) {
    id = 'p' + Math.random().toString(36).slice(2, 10) + Date.now().toString(36).slice(-4);
    try { localStorage.setItem('nk_id', id); } catch (e) { /* ignore */ }
  }
  let name = '';
  try { name = localStorage.getItem('nk_name') || ''; } catch (e) { /* ignore */ }
  return { id, name };
}
function saveMe(name) {
  try { localStorage.setItem('nk_name', name); } catch (e) { /* ignore */ }
}

function netSend(obj) {
  if (net.ws && net.ws.readyState === 1) {
    net.ws.send(typeof obj === 'string' ? obj : JSON.stringify(obj));
  }
}

function netClose() {
  net.wantClose = true;
  clearInterval(net.pingTimer);
  if (net.ws) {
    try { net.ws.onclose = null; net.ws.close(); } catch (e) { /* ignore */ }
  }
  net.ws = null;
  net.connected = false;
  net.wantClose = false;
}

function netConnect(code, id) {
  netClose();
  const proto = location.protocol === 'https:' ? 'wss' : 'ws';
  const url = proto + '://' + location.host + '/ws?code=' + encodeURIComponent(code) + '&id=' + encodeURIComponent(id);
  let ws;
  try { ws = new WebSocket(url); } catch (e) { toast('无法连接房间服务器', 'err'); return; }
  net.ws = ws;
  ws.onopen = () => {
    net.connected = true;
    clearInterval(net.pingTimer);
    net.pingTimer = setInterval(() => {
      if (net.connected) netSend({ t: 'ping', ts: Date.now() });
    }, 2000);
    netSend({ t: 'ping', ts: Date.now() });
  };
  ws.onmessage = (ev) => {
    let m;
    try { m = JSON.parse(ev.data); } catch (e) { return; }
    handleServerMsg(m);
  };
  ws.onclose = () => {
    const wasConnected = net.connected;
    net.connected = false;
    clearInterval(net.pingTimer);
    if (net.ws === ws) net.ws = null;
    if (!net.wantClose && wasConnected) {
      toast('与房间的连接已断开', 'err');
      if (app.phase !== 'menu') enterMenu();
    }
  };
  ws.onerror = () => { /* onclose 会处理 */ };
}

function handleServerMsg(m) {
  switch (m.t) {
    case 'room': onRoomMsg(m); break;
    case 'track': onTrackMsg(m); break;
    case 's': onRemoteState(m); break;
    case 'finish': onRemoteFinish(m); break;
    case 'end': onEndMsg(m); break;
    case 'chat': toast(m.name + '：' + m.text, 'good'); break;
    case 'pong':
      app.ping = Math.max(0, Date.now() - m.ts);
      if (m.now) net.serverOffset = m.now - Date.now();
      break;
  }
}

function onRoomMsg(m) {
  net.code = m.code;
  net.hostId = m.hostId;
  net.players = m.players || [];
  net.isHost = m.hostId === net.id;
  const mine = net.players.find((p) => p.id === net.id);
  if (mine) net.color = mine.color;

  if (m.state === 'lobby') {
    if (app.phase === 'lobby') {
      renderLobby();
    } else {
      // 房主把全场拉回大厅（含结算后 / 比赛重开）
      returnToLobby();
    }
    return;
  }
  // 比赛中（racing/countdown）有人离开
  if (app.phase === 'racing' || app.phase === 'countdown') {
    const ids = new Set(net.players.map((p) => p.id));
    for (const car of cars.slice()) {
      if (!car.isLocal && !ids.has(car.id)) removeCarEntity(car);
    }
    updateHudPlayersDOM();
    if (app.phase === 'racing' && localCar && localCar.finished && net.players.length) {
      // 其他人都走光了：直接结算
    }
  }
}

function removeCarEntity(car) {
  const idx = cars.indexOf(car);
  if (idx >= 0) cars.splice(idx, 1);
  delete carsById[car.id];
  if (car.view && car.view.group) { scene.remove(car.view.group); disposeObject(car.view.group); }
}

function updateHudPlayersDOM() {
  const box = $('hud-players');
  if (!box) return;
  box.innerHTML = '';
  for (const car of cars) {
    if (!car.hudRow) continue;
    box.appendChild(car.hudRow);
  }
}

function onTrackMsg(m) {
  net.serverOffset = (m.now || Date.now()) - Date.now();
  loadWorld(m.track);
  const players = (m.players || []).map((p) => ({ id: p.id, name: p.name, color: p.color, isLocal: p.id === net.id }));
  if (!players.length) return;
  setupRace({
    solo: false,
    rid: m.rid,
    players,
    startAtLocal: (m.startAt || 0) - net.serverOffset,
  });
}

function onRemoteState(m) {
  const car = carsById[m.id];
  if (!car || car.isLocal) return;
  car.target = { x: +m.x || 0, y: +m.y || 0, z: +m.z || 0, yaw: +m.yaw || 0, speed: +m.sp || 0, s: +m.s || 0, flags: m.f | 0 };
  car.lastRecv = performance.now();
  if (!car.finished && car.s > 0 && m.s > 0) car.s = m.s;
}

function onRemoteFinish(m) {
  const car = carsById[m.id];
  if (car) {
    car.finished = true;
    car.finishMs = m.ms;
    car.place = m.rank;
    car.s = W.finishS;
  }
  toast(m.name + ' 冲线！第 ' + m.rank + ' 名 · ' + fmtTime(m.ms) + 's', m.rank === 1 ? 'good' : '');
}

function onEndMsg(m) {
  clearTimeout(app.soloTimer);
  const results = m.results || [];
  for (const r of results) {
    const car = carsById[r.id];
    if (car) {
      if (r.timeMs > 0) { car.finished = true; car.finishMs = r.timeMs; }
      car.place = r.rank;
    }
  }
  // 本地若未完赛标记 DNF
  showResults({ solo: false, results });
}

function returnToLobby() {
  clearTimeout(app.goTimer);
  clearTimeout(app.soloTimer);
  hideCountdown();
  $('hud').classList.add('hidden');
  $('touch').classList.add('hidden');
  $('result').classList.add('hidden');
  $('menu').classList.add('hidden');
  clearCars();
  app.phase = 'lobby';
  showLobby();
}

/* ============================================================
 * UI 交互
 * ============================================================ */
function toast(text, kind) {
  const box = $('toasts');
  const el = document.createElement('div');
  el.className = 'toast' + (kind ? ' ' + kind : '');
  el.textContent = text;
  box.appendChild(el);
  setTimeout(() => {
    el.classList.add('out');
    setTimeout(() => el.remove(), 320);
  }, 2400);
}

function setMenuMsg(text, kind) {
  const el = $('menu-msg');
  el.textContent = text || '';
  el.className = 'msg' + (kind ? ' ' + kind : '');
}

function showScreen(id) {
  for (const s of ['menu', 'lobby', 'result']) {
    const el = $(s);
    if (el) el.classList.toggle('hidden', s !== id);
  }
}

function getDisplayName() {
  const raw = ($('name-input').value || '').trim();
  const name = raw ? raw.slice(0, 12) : ('车手' + Math.floor(Math.random() * 900 + 100));
  $('name-input').value = name;
  saveMe(name);
  return name;
}

async function startSolo() {
  if (app.busy) return;
  app.busy = true;
  Sfx.init();
  Sfx.click();
  getDisplayName();
  setMenuMsg('正在生成随机赛道…', '');
  try {
    const track = await fetchJSON('/api/track/preview');
    loadWorld(track);
    const me = getMe();
    setupRace({
      solo: true,
      players: [{ id: me.id, name: me.name, color: 0, isLocal: true }],
      countdownMs: 4200,
    });
    setMenuMsg('');
  } catch (e) {
    setMenuMsg('生成赛道失败：' + e.message, 'err');
  }
  app.busy = false;
}

async function createRoom() {
  if (app.busy) return;
  app.busy = true;
  Sfx.init();
  Sfx.click();
  const name = getDisplayName();
  setMenuMsg('正在创建房间…', '');
  try {
    const me = getMe();
    const r = await api('/api/rooms', { name, id: me.id });
    net.code = r.code; net.id = r.id; net.name = r.name; net.color = r.color; net.isHost = true;
    net.players = [{ id: r.id, name: r.name, color: r.color }];
    net.hostId = r.id;
    $('name-input').value = r.name; saveMe(r.name);
    netConnect(r.code, r.id);
    setMenuMsg('');
    showLobby();
  } catch (e) {
    setMenuMsg('创建房间失败：' + e.message, 'err');
  }
  app.busy = false;
}

async function joinRoom() {
  if (app.busy) return;
  const code = ($('code-input').value || '').trim().toUpperCase();
  if (code.length !== 4) { setMenuMsg('请输入 4 位房间码', 'err'); return; }
  app.busy = true;
  Sfx.init();
  Sfx.click();
  const name = getDisplayName();
  setMenuMsg('正在加入房间 ' + code + '…', '');
  try {
    const me = getMe();
    const r = await api('/api/rooms/' + encodeURIComponent(code) + '/join', { name, id: me.id });
    net.code = r.code; net.id = r.id; net.name = r.name; net.color = r.color; net.hostId = r.hostId; net.isHost = !!r.host;
    $('name-input').value = r.name; saveMe(r.name);
    netConnect(r.code, r.id);
    setMenuMsg('');
    showLobby();
  } catch (e) {
    const msg = e.status === 404 ? '房间不存在，请检查房间码' : (e.status === 409 ? '房间已满（最多 4 人）' : (e.status === 423 ? '房间正在比赛中，请稍后再试' : '加入失败：' + e.message));
    setMenuMsg(msg, 'err');
  }
  app.busy = false;
}

function showLobby() {
  app.phase = 'lobby';
  clearTimeout(app.goTimer);
  hideCountdown();
  $('hud').classList.add('hidden');
  $('touch').classList.add('hidden');
  $('result').classList.add('hidden');
  $('menu').classList.add('hidden');
  $('lobby').classList.remove('hidden');
  $('lobby-code').textContent = net.code || '----';
  renderLobby();
}

function renderLobby() {
  const seats = $('lobby-seats');
  seats.innerHTML = '';
  const players = net.players || [];
  for (let i = 0; i < 4; i++) {
    const div = document.createElement('div');
    const p = players[i];
    if (p) {
      div.className = 'seat';
      div.style.setProperty('--sc', PLAYER_CSS[(p.color || 0) % 4]);
      const name = document.createElement('div'); name.className = 'seat-name'; name.textContent = p.name;
      const meta = document.createElement('div'); meta.className = 'seat-meta';
      const code = document.createElement('span');
      code.textContent = 'P' + ((p.color || 0) + 1) + ' · ' + PLAYER_CODENAME[(p.color || 0) % 4];
      meta.appendChild(code);
      if (p.id === net.hostId) {
        const t = document.createElement('span'); t.className = 'tag host'; t.textContent = '房主'; meta.appendChild(t);
      }
      if (p.id === net.id) {
        const t = document.createElement('span'); t.className = 'tag you'; t.textContent = '你'; meta.appendChild(t);
      }
      div.appendChild(name); div.appendChild(meta);
    } else {
      div.className = 'seat empty';
      const name = document.createElement('div'); name.className = 'seat-name'; name.textContent = '空位 · 等待车手加入';
      div.appendChild(name);
    }
    seats.appendChild(div);
  }
  $('lobby-state').textContent = players.length + '/4 ONLINE';
  const startBtn = $('btn-start');
  startBtn.disabled = !net.isHost;
  startBtn.classList.toggle('hidden', !net.isHost);
  $('lobby-wait').classList.toggle('hidden', net.isHost || !net.connected);
  $('lobby-hint').textContent = net.isHost
    ? (players.length >= 4 ? '房间已满员，可以开始比赛！' : '把房间码发给好友，最多 4 人同场竞技')
    : '等待房主开始比赛…';
}

function leaveRoom(toMenu) {
  netClose();
  net.code = ''; net.id = ''; net.players = []; net.isHost = false; net.hostId = '';
  if (toMenu) enterMenu();
}

function enterMenu() {
  app.phase = 'menu';
  app.solo = false;
  clearTimeout(app.goTimer);
  clearTimeout(app.soloTimer);
  hideCountdown();
  $('hud').classList.add('hidden');
  $('touch').classList.add('hidden');
  $('lobby').classList.add('hidden');
  $('result').classList.add('hidden');
  $('menu').classList.remove('hidden');
  clearCars();
  Sfx.engine(0, false, false);
  Sfx.driftSet(false);
  attractS = 0;
  refreshLeaderboard();
  if (!W.ready) loadPreview();
}

async function loadPreview() {
  try {
    const track = await fetchJSON('/api/track/preview');
    loadWorld(track);
  } catch (e) {
    console.warn('预览赛道加载失败', e);
  }
  $('loading').classList.add('hidden');
}

async function refreshLeaderboard() {
  let d;
  try { d = await fetchJSON('/api/leaderboard'); } catch (e) { return; }
  const topEl = $('board-top');
  if (!d.top || !d.top.length) {
    topEl.innerHTML = '<div class="board-empty">暂无记录 · 成为第一个冲线的车手</div>';
  } else {
    topEl.innerHTML = d.top.slice(0, 8).map((p, i) =>
      '<div class="board-row">' +
      '<span class="rk">' + String(i + 1).padStart(2, '0') + '</span>' +
      '<span class="nm">' + esc(p.name) + '<span class="tr">' + esc(p.bestTrack || '') + ' · ' + p.races + ' 场</span></span>' +
      '<span class="tm">' + fmtTime(p.bestMs) + 's</span>' +
      '</div>'
    ).join('');
  }
  const recEl = $('board-recent');
  if (!d.recent || !d.recent.length) {
    recEl.innerHTML = '<div class="board-empty">还没有比赛记录</div>';
  } else {
    recEl.innerHTML = d.recent.slice(0, 6).map((r) => {
      const win = (r.results || []).find((x) => x.rank === 1);
      const when = new Date(r.startedAt || Date.now());
      const hh = String(when.getHours()).padStart(2, '0') + ':' + String(when.getMinutes()).padStart(2, '0');
      return '<div class="recent-row">' +
        '<span class="rm ' + (r.mode === 'solo' ? 'solo' : '') + '">' + (r.mode === 'solo' ? 'SOLO' : 'ROOM') + '</span>' +
        '<span class="rt">' + esc(r.trackName) + (win ? ' · ' + esc(win.name) : '') + '</span>' +
        '<span class="rw">' + (win && win.timeMs > 0 ? fmtTime(win.timeMs) + 's' : '--') + '</span>' +
        '<span>' + hh + '</span>' +
        '</div>';
    }).join('');
  }
  const st = d.stats || {};
  $('board-stats').innerHTML =
    '<div><b>' + (st.players || 0) + '</b>车手档案</div>' +
    '<div><b>' + (st.races || 0) + '</b>已记录比赛</div>' +
    '<div><b>' + (st.tracks || 0) + '</b>随机赛道种子</div>' +
    '<div><b>' + (st.bestMs ? fmtTime(st.bestMs) : '--') + '</b>全场最佳(秒)</div>';
}

/* ---------- 排行榜 / 事件绑定 ---------- */
function bindUI() {
  $('btn-solo').addEventListener('click', startSolo);
  $('btn-create').addEventListener('click', createRoom);
  $('btn-join').addEventListener('click', joinRoom);
  $('code-input').addEventListener('input', () => {
    $('code-input').value = $('code-input').value.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 4);
  });
  $('code-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') joinRoom(); });
  $('name-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('name-input').blur(); });
  $('name-input').addEventListener('change', () => { if ($('name-input').value.trim()) saveMe($('name-input').value.trim().slice(0, 12)); });

  $('btn-copy').addEventListener('click', async () => {
    const code = net.code || '';
    try {
      await navigator.clipboard.writeText(code);
      $('btn-copy').textContent = '已复制 ✓';
    } catch (e) {
      // 降级
      const ta = document.createElement('textarea');
      ta.value = code; document.body.appendChild(ta); ta.select();
      try { document.execCommand('copy'); $('btn-copy').textContent = '已复制 ✓'; } catch (e2) { /* ignore */ }
      ta.remove();
    }
    setTimeout(() => { $('btn-copy').textContent = '复制房间码'; }, 1500);
  });

  $('btn-leave').addEventListener('click', () => { Sfx.click(); leaveRoom(true); });
  $('btn-start').addEventListener('click', () => {
    if (!net.isHost) return;
    Sfx.click();
    netSend({ t: 'start' });
    $('btn-start').disabled = true;
    setTimeout(() => { $('btn-start').disabled = !net.isHost; }, 1200);
  });

  $('btn-again').addEventListener('click', () => {
    Sfx.click();
    if (app.solo) {
      if (app.busy) return;
      startSolo();
    } else if (net.isHost) {
      netSend({ t: 'start' });
      $('btn-again').disabled = true;
      setTimeout(() => { $('btn-again').disabled = false; }, 1500);
    }
  });
  $('btn-result-menu').addEventListener('click', () => {
    Sfx.click();
    if (app.solo) enterMenu();
    else leaveRoom(true);
  });

  // 自动油门开关（菜单 + HUD 两处同步）
  ['hud-auto', 'menu-auto'].forEach((id) => {
    const el = $(id);
    if (!el) return;
    el.addEventListener('click', (e) => {
      toggleAutoThrottle();
      // 立即失焦：否则之后按空格（漂移）会再次触发按钮点击
      try { e.currentTarget.blur(); } catch (err) { /* ignore */ }
    });
  });
}

/* ---------- 键盘输入 ---------- */
function bindKeys() {
  window.addEventListener('keydown', (e) => {
    const tag = (e.target && e.target.tagName) || '';
    if (tag === 'INPUT' || tag === 'TEXTAREA') return;
    const k = e.key.length === 1 ? e.key.toLowerCase() : e.key.toLowerCase();
    if (k === 'arrowup' || k === 'arrowdown' || k === 'arrowleft' || k === 'arrowright' || k === ' ') e.preventDefault();
    if (k === 'escape') {
      if (app.phase === 'racing' || app.phase === 'countdown' || app.phase === 'result') {
        if (app.solo) enterMenu(); else leaveRoom(true);
        toast('已退出比赛', '');
      }
      return;
    }
    if (e.repeat) return;
    pressed.add(k);
    // 比赛中快捷短语
    if (app.phase === 'racing' && !app.solo && ['1', '2', '3', '4'].indexOf(k) >= 0) {
      const phrases = ['GG!', '全速前进!', '漂亮!', '别挡道~'];
      netSend({ t: 'chat', text: phrases[Number(k) - 1] });
    }
    if (k === 'm') {
      Sfx.init();
      Sfx.setMuted(!Sfx.muted);
      toast(Sfx.muted ? '已静音' : '音效已开启', '');
    }
    if (k === 't') toggleAutoThrottle();
  });
  window.addEventListener('keyup', (e) => {
    const k = e.key.length === 1 ? e.key.toLowerCase() : e.key.toLowerCase();
    pressed.delete(k);
  });
  window.addEventListener('blur', () => pressed.clear());
}

/* ---------- 触控 ----------
 * 用 Touch Events 全量跟踪每个触摸点（长按稳定、不依赖 pointer capture），
 * 支持多指同时按、手指滑动换键；滑出按键范围时保持原键，避免抖动丢键。
 * 鼠标 / 触控笔仍走 Pointer Events 兜底。
 */
function bindTouchButtons() {
  const root = $('touch');
  if (!root) return;
  const btns = Array.from(root.querySelectorAll('.tbtn'));
  const active = new Map(); // 触摸点 id -> 当前按键 key

  const refresh = () => {
    const on = {};
    active.forEach((k) => { if (k) on[k] = true; });
    for (let i = 0; i < btns.length; i++) {
      const key = btns[i].getAttribute('data-key');
      const v = !!on[key];
      touchState[key] = v;
      btns[i].classList.toggle('down', v);
    }
  };
  const keyAt = (x, y) => {
    const el = document.elementFromPoint(x, y);
    const b = el && el.closest ? el.closest('#touch .tbtn') : null;
    return b ? b.getAttribute('data-key') : null;
  };
  const clearAll = () => { active.clear(); refresh(); };

  root.addEventListener('touchstart', (e) => {
    e.preventDefault(); // 阻止长按手势 / 文本选择 / 滚动
    Sfx.init();
    for (let i = 0; i < e.changedTouches.length; i++) {
      const t = e.changedTouches[i];
      active.set(t.identifier, keyAt(t.clientX, t.clientY));
    }
    refresh();
  }, { passive: false });

  root.addEventListener('touchmove', (e) => {
    e.preventDefault();
    for (let i = 0; i < e.changedTouches.length; i++) {
      const t = e.changedTouches[i];
      if (!active.has(t.identifier)) continue;
      const k = keyAt(t.clientX, t.clientY);
      if (k) active.set(t.identifier, k); // 滑到别的键上则换键；滑出范围则保持原键（防抖）
    }
    refresh();
  }, { passive: false });

  const onEnd = (e) => {
    for (let i = 0; i < e.changedTouches.length; i++) active.delete(e.changedTouches[i].identifier);
    refresh();
  };
  root.addEventListener('touchend', onEnd);
  root.addEventListener('touchcancel', onEnd);
  // 兜底：所有手指都离开屏幕时清空，防止极端情况下 touchend 丢失造成卡键
  window.addEventListener('touchend', (e) => { if (e.touches.length === 0) clearAll(); }, { passive: true });
  window.addEventListener('touchcancel', (e) => { if (e.touches.length === 0) clearAll(); }, { passive: true });

  // 鼠标 / 触控笔：Pointer Events 兜底（触屏走上面的 touch 事件，避免重复触发）
  btns.forEach((btn) => {
    const key = btn.getAttribute('data-key');
    btn.addEventListener('pointerdown', (e) => {
      if (e.pointerType === 'touch') return;
      e.preventDefault();
      Sfx.init();
      active.set('p' + e.pointerId, key);
      refresh();
      try { btn.setPointerCapture(e.pointerId); } catch (err) { /* ignore */ }
    });
    const up = (e) => {
      if (e.pointerType === 'touch') return;
      active.delete('p' + e.pointerId);
      refresh();
    };
    btn.addEventListener('pointerup', up);
    btn.addEventListener('pointercancel', up);
    btn.addEventListener('lostpointercapture', up);
  });

  // 抑制长按 / 右键 / 选择 / 拖拽 / 双指缩放等系统手势
  root.addEventListener('contextmenu', (e) => e.preventDefault());
  root.addEventListener('selectstart', (e) => e.preventDefault());
  root.addEventListener('dragstart', (e) => e.preventDefault());
  document.addEventListener('gesturestart', (e) => e.preventDefault());

  // 触控层隐藏时清空按键状态
  if (window.MutationObserver) {
    new MutationObserver(() => {
      if (root.classList.contains('hidden')) clearAll();
    }).observe(root, { attributes: true, attributeFilter: ['class'] });
  }
  window.addEventListener('blur', clearAll);
  document.addEventListener('visibilitychange', () => { if (document.hidden) clearAll(); });
}

function detectTouch() {
  isTouch = window.matchMedia('(pointer: coarse)').matches || ('ontouchstart' in window) || (navigator.maxTouchPoints || 0) > 0;
  if (isTouch) {
    document.body.classList.add('has-touch');
    // 尝试锁定横屏（多数移动端浏览器需在用户手势中触发；失败也不影响遮罩方案）
    const lockLandscape = () => {
      try {
        const so = screen.orientation;
        if (so && so.lock) {
          const p = so.lock('landscape');
          if (p && p.catch) p.catch(() => {});
        }
      } catch (e) { /* ignore */ }
    };
    document.addEventListener('pointerdown', lockLandscape, { once: true });
    document.addEventListener('touchend', lockLandscape, { once: true });
  }
  bindTouchButtons();
  // 横屏提示：竖屏时允许玩但仍提示
  const orientHint = () => {
    if (isTouch && app.phase === 'racing' && window.innerHeight > window.innerWidth && !app._orientShown) {
      app._orientShown = true;
      toast('建议横屏游玩体验更佳', '');
    }
  };
  window.addEventListener('resize', orientHint);
  // 触屏上首次触摸恢复音频
  window.addEventListener('pointerdown', () => Sfx.init(), { once: true });
}

/* ============================================================
 * 主循环
 * ============================================================ */
let lastT = 0;

function loop(now) {
  requestAnimationFrame(loop);
  const dt = Math.min(0.05, lastT ? (now - lastT) / 1000 : 0.016);
  lastT = now;

  if (app.phase === 'menu' || app.phase === 'lobby') {
    updateAttractCamera(dt);
    updateFX(dt);
  } else {
    updateRace(dt, now);
  }

  if (skyGroup) skyGroup.position.copy(camera.position);
  composer.render();
}

function updateRace(dt, now) {
  // 倒计时
  if (app.phase === 'countdown') {
    const remain = app.startAtLocal - Date.now();
    if (remain <= 0) beginGo();
    else updateCountdownUI(remain);
  }

  readInput();
  const racing = app.phase === 'racing';

  // 本地车
  if (localCar) {
    if (app.autoPilot && racing && !localCar.finished) autoDrive(localCar);
    stepCar(localCar, dt, racing);
  }
  // 远程车
  for (let i = 0; i < cars.length; i++) {
    const car = cars[i];
    if (car.isLocal) continue;
    interpRemote(car, dt);
  }
  // 视图 + 特效
  for (let i = 0; i < cars.length; i++) {
    const car = cars[i];
    syncCarView(car, dt);
    if (car.isLocal) { if (racing) localFx(car, dt); }
    else remoteFx(car, dt);
  }
  updateFX(dt);

  // 相机
  if (localCar) updateChaseCamera(dt);

  // 位置广播（约 18Hz）
  if (racing && net.connected && !app.solo && now - net.lastSend > 55) {
    net.lastSend = now;
    const c = localCar;
    if (c) {
      const flags = (c.driftActive ? 1 : 0) | (c.driftActive && c.driftDir > 0 ? 2 : 0) | (c.boosting > 0 ? 4 : 0);
      net.ws && net.ws.readyState === 1 && net.ws.send(
        '{"t":"s","x":' + c.x.toFixed(2) + ',"y":' + c.y.toFixed(2) + ',"z":' + c.z.toFixed(2) +
        ',"yaw":' + c.yaw.toFixed(3) + ',"sp":' + c.speed.toFixed(1) + ',"s":' + c.s.toFixed(1) + ',"f":' + flags + '}'
      );
    }
  }

  // HUD
  if (app.phase !== 'result') updateHUD(now);

  // 音频
  if (localCar) {
    const active = racing && app.phase !== 'result';
    Sfx.engine(Math.abs(localCar.speed), localCar.boosting > 0, active);
    Sfx.driftSet(active && localCar.driftActive);
  }
}

/* ============================================================
 * 启动
 * ============================================================ */
function fatal(msg) {
  const el = $('fatal');
  el.textContent = msg;
  el.classList.remove('hidden');
  $('loading').classList.add('hidden');
}

function boot() {
  try {
    detectTouch();
    initTextures();
    initGL();
    bindUI();
    bindKeys();
  } catch (e) {
    console.error(e);
    fatal('初始化失败：' + (e && e.message ? e.message : e) + '\n请使用支持 WebGL 的现代浏览器（Chrome / Edge）。');
    return;
  }
  const me = getMe();
  $('name-input').value = me.name || '';
  try {
    if (localStorage.getItem('nk_mute') === '1' || MUTE_BOOT) { Sfx.muted = true; }
  } catch (e) { /* ignore */ }
  if (MUTE_BOOT) Sfx.muted = true;
  // 恢复上次的自动油门开关状态（?autothr=1 可强制开启）
  let autoThrSaved = false;
  try { autoThrSaved = localStorage.getItem('nk_autothrottle') === '1'; } catch (e) { /* ignore */ }
  setAutoThrottle(FORCE_AUTOTHR || autoThrSaved, true);

  $('menu-foot-text').textContent = 'SYSTEM ONLINE · ' + location.host;
  $('loading').classList.remove('hidden');
  $('loading-text').textContent = '正在生成随机赛道…';

  refreshLeaderboard();
  requestAnimationFrame(loop);

  // 稍等一帧让 loading 渲染，再同步构建（构建约几十毫秒）
  setTimeout(() => {
    loadPreview().then(() => {
      if (QS.get('autostart') === 'solo') {
        setTimeout(startSolo, 300);
      }
    });
  }, 30);

  // 调试钩子
  window.__nk = {
    app, W, cars, net, startSolo, createRoom, joinRoom, enterMenu, sampleAtS, queryTrack,
    getWorldGroup() { return worldGroup; },
    state() {
      return {
        phase: app.phase, s: localCar ? +localCar.s.toFixed(1) : 0, len: W.totalLen,
        speed: localCar ? +localCar.speed.toFixed(1) : 0, finished: localCar ? localCar.finished : false,
        placed: localCar ? localCar.place : 0, cars: cars.length, code: net.code,
        track: W.track ? W.track.name : '', segs: W.track ? W.track.segments.length : 0,
      };
    },
  };
}

window.addEventListener('DOMContentLoaded', boot);
