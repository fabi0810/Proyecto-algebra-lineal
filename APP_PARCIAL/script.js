/* ═══════════════════════════════════════════════════════════════════
   Hill Cipher Simulator · script.js
   Autor: Simulador Educativo
   Secciones:
     1. Estado global
     2. Lógica matemática (Hill Cipher)
     3. Generación de UI (matriz, vectores, tablas)
     4. Controladores de UI (tabs, modos, inputs)
     5. Proceso de cifrado/descifrado con animación
     6. Historial (LocalStorage)
     7. Inicialización
═══════════════════════════════════════════════════════════════════ */

/* ─────────────────────────────────────────────
   §1  ESTADO GLOBAL
───────────────────────────────────────────── */
const State = {
  matrixSize: 2,          // 2 o 3
  matrixValues: [],        // Valores actuales de la matriz (array plano)
  mode: 'encrypt',         // 'encrypt' | 'decrypt'
  processing: false,       // Bloquea doble clic
};

/* Presetes de matrices válidas */
const PRESETS = {
  classic:  { size: 2, values: [3, 2, 5, 7] },
  secure:   { size: 2, values: [6, 24, 1, 13] },
  matrix3:  { size: 3, values: [6, 24, 1, 13, 16, 10, 20, 17, 15] },
};

/* ─────────────────────────────────────────────
   §2  LÓGICA MATEMÁTICA
───────────────────────────────────────────── */

/**
 * Convierte un carácter a número (A=0 … Z=25).
 * @param {string} ch - Carácter en mayúsculas.
 * @returns {number}
 */
const charToNum = ch => ch.charCodeAt(0) - 65;

/**
 * Convierte número a letra (0=A … 25=Z).
 * @param {number} n
 * @returns {string}
 */
const numToChar = n => String.fromCharCode(((n % 26) + 26) % 26 + 65);

/**
 * Normaliza el texto: mayúsculas, elimina tildes, espacios y caracteres no A-Z.
 * @param {string} text
 * @returns {string}
 */
function normalizeText(text) {
  const accentMap = { á:'a', é:'e', í:'i', ó:'o', ú:'u', ü:'u', ñ:'n',
                      Á:'A', É:'E', Í:'I', Ó:'O', Ú:'U', Ü:'U', Ñ:'N' };
  return text
    .replace(/[áéíóúüñÁÉÍÓÚÜÑ]/g, m => accentMap[m] || m)
    .toUpperCase()
    .replace(/[^A-Z]/g, '');
}

/**
 * Multiplica dos matrices cuadradas de tamaño n.
 * @param {number[][]} A
 * @param {number[][]} B
 * @param {number} n
 * @returns {number[][]}
 */
function matMul(A, B, n) {
  const C = Array.from({ length: n }, () => Array(n).fill(0));
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++)
      for (let k = 0; k < n; k++)
        C[i][j] += A[i][k] * B[k][j];
  return C;
}

/**
 * Multiplica matriz n×n por vector columna n×1 (sin módulo todavía).
 * @param {number[][]} A
 * @param {number[]} v
 * @returns {number[]}
 */
function matVecMul(A, v) {
  return A.map(row => row.reduce((s, a, k) => s + a * v[k], 0));
}

/**
 * Determinante 2×2 — fórmula directa, sin recursión.
 */
function det2(M) {
  return M[0][0] * M[1][1] - M[0][1] * M[1][0];
}

/**
 * Determinante 3×3 — Regla de Sarrus, completamente explícita.
 * No llama a ninguna otra función, sin riesgo de recursión infinita.
 */
function det3(M) {
  return (
    M[0][0] * M[1][1] * M[2][2] +
    M[0][1] * M[1][2] * M[2][0] +
    M[0][2] * M[1][0] * M[2][1] -
    M[0][2] * M[1][1] * M[2][0] -
    M[0][1] * M[1][0] * M[2][2] -
    M[0][0] * M[1][2] * M[2][1]
  );
}

/**
 * Determinante genérico: despacha a det2 o det3 según tamaño.
 * @param {number[][]} M
 * @returns {number}
 */
function determinant(M) {
  if (M.length === 1) return M[0][0];
  if (M.length === 2) return det2(M);
  return det3(M);
}

/**
 * Extrae la submatriz menor eliminando la fila fi y columna fj.
 * Usa índices explícitos con bucles for para máxima claridad y seguridad.
 * @param {number[][]} M
 * @param {number} fi - fila a eliminar
 * @param {number} fj - columna a eliminar
 * @returns {number[][]}
 */
function minor(M, fi, fj) {
  const result = [];
  for (let i = 0; i < M.length; i++) {
    if (i === fi) continue;          // saltar fila fi
    const row = [];
    for (let j = 0; j < M[i].length; j++) {
      if (j === fj) continue;        // saltar columna fj
      row.push(M[i][j]);
    }
    result.push(row);
  }
  return result;
}

/**
 * Máximo común divisor de dos enteros (algoritmo de Euclides).
 */
function gcd(a, b) {
  a = Math.abs(a); b = Math.abs(b);
  while (b) { const t = b; b = a % b; a = t; }
  return a;
}

/**
 * Inverso multiplicativo de a módulo m.
 * Usa el algoritmo extendido de Euclides.
 * Retorna null si no existe inverso.
 * @param {number} a
 * @param {number} m
 * @returns {number|null}
 */
function modInverse(a, m) {
  a = ((a % m) + m) % m;
  if (a === 0) return null;
  let old_r = a, r = m;
  let old_s = 1, s = 0;
  while (r !== 0) {
    const q = Math.floor(old_r / r);
    const tmp_r = r; r = old_r - q * r; old_r = tmp_r;
    const tmp_s = s; s = old_s - q * s; old_s = tmp_s;
  }
  if (old_r !== 1) return null;
  return ((old_s % m) + m) % m;
}

/**
 * Matriz de cofactores de M.
 * Usa la función minor() con bucles for para evitar cualquier
 * problema de scope o shadowing de variables.
 * @param {number[][]} M
 * @returns {number[][]}
 */
function cofactorMatrix(M) {
  const n = M.length;
  const C = [];
  for (let i = 0; i < n; i++) {
    const row = [];
    for (let j = 0; j < n; j++) {
      const sign = ((i + j) % 2 === 0) ? 1 : -1;
      const m = minor(M, i, j);       // submatriz sin fila i ni columna j
      row.push(sign * determinant(m));
    }
    C.push(row);
  }
  return C;
}

/**
 * Transpuesta de una matriz n×n.
 * @param {number[][]} M
 * @returns {number[][]}
 */
function transpose(M) {
  const n = M.length;
  const T = [];
  for (let i = 0; i < n; i++) {
    const row = [];
    for (let j = 0; j < n; j++) {
      row.push(M[j][i]);
    }
    T.push(row);
  }
  return T;
}

/**
 * Calcula la matriz inversa modular A⁻¹ (mod 26).
 * Pasos: det → det mod 26 → det⁻¹ mod 26 → adjunta → inv = det⁻¹ * adj mod 26
 * @param {number[][]} M
 * @returns {{ inv, det, detMod, detInv, adj } | null}
 */
function modInverseMatrix(M) {
  const det    = determinant(M);
  const detMod = ((det % 26) + 26) % 26;
  const detInv = modInverse(detMod, 26);
  if (detInv === null) return null;

  const adj = transpose(cofactorMatrix(M));
  const n   = M.length;
  const inv = [];
  for (let i = 0; i < n; i++) {
    const row = [];
    for (let j = 0; j < n; j++) {
      const v = ((adj[i][j] % 26) + 26) % 26;
      row.push((detInv * v) % 26);
    }
    inv.push(row);
  }
  return { inv, det, detMod, detInv, adj };
}

/**
 * Verifica si la matriz actual es válida para Hill y retorna info.
 * @param {number[][]} M
 * @returns {{ valid: boolean, det: number, detMod: number, detInv: number|null, gcdVal: number }}
 */
function validateMatrix(M) {
  const det = determinant(M);
  const detMod = ((det % 26) + 26) % 26;
  const gcdVal = gcd(detMod, 26);
  const detInv = (gcdVal === 1) ? modInverse(detMod, 26) : null;
  return { valid: gcdVal === 1, det, detMod, gcdVal, detInv };
}

/**
 * Lee la matriz del DOM y la convierte en array 2D.
 * @returns {number[][]}
 */
function readMatrixFromDOM() {
  const n = State.matrixSize;
  const inputs = document.querySelectorAll('.matrix-input');
  const M = [];
  for (let i = 0; i < n; i++) {
    const row = [];
    for (let j = 0; j < n; j++) {
      row.push(parseInt(inputs[i * n + j].value) || 0);
    }
    M.push(row);
  }
  return M;
}

/* ─────────────────────────────────────────────
   §3  GENERACIÓN DE UI
───────────────────────────────────────────── */

/**
 * Construye la cuadrícula de inputs de la matriz en el DOM.
 */
function buildMatrixGrid() {
  const n = State.matrixSize;
  const container = document.getElementById('matrix-grid');
  container.innerHTML = '';

  // Wrapper con brackets visuales
  const wrap = document.createElement('div');
  wrap.className = 'flex items-stretch gap-1';

  // Bracket izquierdo
  const bL = document.createElement('div');
  bL.className = 'matrix-bracket matrix-bracket-left self-stretch';
  wrap.appendChild(bL);

  // Filas de inputs
  const colsWrap = document.createElement('div');
  colsWrap.className = 'flex flex-col gap-1 py-1';

  for (let i = 0; i < n; i++) {
    const row = document.createElement('div');
    row.className = 'matrix-row';
    for (let j = 0; j < n; j++) {
      const inp = document.createElement('input');
      inp.type = 'number';
      inp.className = 'matrix-input';
      inp.min = 0; inp.max = 99;
      // Valor por defecto del preset "classic"
      inp.value = State.matrixValues[i * n + j] ?? 0;
      inp.dataset.row = i; inp.dataset.col = j;
      inp.addEventListener('input', onMatrixChange);
      row.appendChild(inp);
    }
    colsWrap.appendChild(row);
  }
  wrap.appendChild(colsWrap);

  // Bracket derecho
  const bR = document.createElement('div');
  bR.className = 'matrix-bracket matrix-bracket-right self-stretch';
  wrap.appendChild(bR);

  container.appendChild(wrap);

  // Actualizar info de validación
  onMatrixChange();
}

/**
 * Actualiza el panel de info de validación cuando cambia la matriz.
 */
function onMatrixChange() {
  const M = readMatrixFromDOM();
  const info = document.getElementById('matrix-info');
  const { valid, det, detMod, gcdVal, detInv } = validateMatrix(M);

  info.classList.remove('hidden', 'valid', 'invalid');
  info.classList.add(valid ? 'valid' : 'invalid');

  if (valid) {
    info.innerHTML = `
      ✅ Matriz <strong>válida</strong> para el cifrado de Hill<br/>
      det(A) = ${det} &nbsp;|&nbsp; det mod 26 = ${detMod}<br/>
      gcd(${detMod}, 26) = 1 &nbsp;|&nbsp; det⁻¹ mod 26 = ${detInv}
    `;
  } else {
    info.innerHTML = `
      ❌ Matriz <strong>inválida</strong>: no se puede usar<br/>
      det(A) = ${det} &nbsp;|&nbsp; det mod 26 = ${detMod}<br/>
      gcd(${detMod}, 26) = ${gcdVal} ≠ 1 → No tiene inverso modular<br/>
      <em>Ajusta los valores o usa un preset.</em>
    `;
  }
}

/**
 * Genera visualmente un vector columna como HTML.
 * @param {number[]} vec - Vector de números.
 * @param {string[]} [labels] - Letras para mostrar encima.
 * @returns {string} HTML
 */
function renderVector(vec, labels) {
  const rows = vec.map((v, i) => {
    const lbl = labels ? `<span class="vec-letter">${labels[i]}</span>` : '';
    return `${lbl}<span class="vec-num">${v}</span>`;
  }).join('');
  return `
    <div class="matrix-display" style="align-items:stretch">
      <div class="matrix-bracket-l"></div>
      <div class="grid grid-cols-1 gap-2 px-3 py-2" style="font-family:'JetBrains Mono',monospace;font-size:.9rem">
        ${vec.map((v,i) => `
          <div class="text-center">
            ${labels ? `<div style="color:#8ed698;font-weight:700">${labels[i]}</div>` : ''}
            <div style="color:#c4ecc9">${v}</div>
          </div>
        `).join('')}
      </div>
      <div class="matrix-bracket-r"></div>
    </div>
  `;
}

/**
 * Genera una matriz HTML.
 * @param {number[][]} M
 * @returns {string} HTML
 */
function renderMatrix(M) {
  const n = M.length;
  return `
    <div class="matrix-display" style="align-items:stretch">
      <div class="matrix-bracket-l"></div>
      <div style="display:grid;grid-template-columns:repeat(${n},auto);gap:.5rem .75rem;padding:.5rem .6rem;font-family:'JetBrains Mono',monospace;font-size:.9rem">
        ${M.flat().map(v => `<span class="matrix-cell">${v}</span>`).join('')}
      </div>
      <div class="matrix-bracket-r"></div>
    </div>
  `;
}

/**
 * Construye y registra una step-card en el contenedor.
 * @param {number} num  - Número del paso.
 * @param {string} title
 * @param {string} bodyHTML
 * @param {boolean} [autoOpen=false]
 * @returns {HTMLElement}
 */
function buildStepCard(num, title, bodyHTML, autoOpen = false) {
  const card = document.createElement('div');
  card.className = 'step-card';

  card.innerHTML = `
    <div class="step-header" onclick="toggleStep(this)">
      <div class="step-number">${num}</div>
      <div class="step-title">${title}</div>
      <span class="step-toggle ${autoOpen ? 'open' : ''}">▼</span>
    </div>
    <div class="step-body ${autoOpen ? 'open' : ''}">${bodyHTML}</div>
  `;

  document.getElementById('steps-container').appendChild(card);
  return card;
}

/* ─────────────────────────────────────────────
   §4  CONTROLADORES DE UI
───────────────────────────────────────────── */

/** Cambia entre secciones (tabs). */
function showSection(name) {
  ['app', 'learn', 'history'].forEach(s => {
    document.getElementById(`section-${s}`).classList.toggle('hidden', s !== name);
    document.getElementById(`tab-${s}`).classList.toggle('active', s === name);
  });
  if (name === 'history') renderHistory();
  if (name === 'learn')   renderAlphabetTable();
}

/** Cambia el tamaño de la matriz. */
function setMatrixSize(n) {
  State.matrixSize = n;
  // Valores por defecto al cambiar tamaño
  State.matrixValues = n === 2 ? [3, 2, 5, 7] : [6, 24, 1, 13, 16, 10, 20, 17, 15];
  document.getElementById('btn-2x2').classList.toggle('active', n === 2);
  document.getElementById('btn-3x3').classList.toggle('active', n === 3);
  buildMatrixGrid();
}

/** Carga un preset de matriz. */
function loadPreset(name) {
  const p = PRESETS[name];
  if (!p) return;
  State.matrixSize = p.size;
  State.matrixValues = [...p.values];
  document.getElementById('btn-2x2').classList.toggle('active', p.size === 2);
  document.getElementById('btn-3x3').classList.toggle('active', p.size === 3);
  buildMatrixGrid();
}

/** Genera una matriz aleatoria válida. */
function randomMatrix() {
  const n = State.matrixSize;
  let M, valid = false, attempts = 0;
  while (!valid && attempts < 5000) {
    attempts++;
    M = Array.from({ length: n }, () =>
      Array.from({ length: n }, () => Math.floor(Math.random() * 26))
    );
    valid = validateMatrix(M).valid;
  }
  if (!valid) { alert('No se pudo generar aleatoria válida. Intenta de nuevo.'); return; }
  State.matrixValues = M.flat();
  buildMatrixGrid();
  // Inyectar valores en inputs manualmente
  const inputs = document.querySelectorAll('.matrix-input');
  M.flat().forEach((v, i) => inputs[i].value = v);
  onMatrixChange();
}

/** Cambia el modo cifrar/descifrar. */
function setMode(mode) {
  State.mode = mode;
  document.getElementById('mode-encrypt').classList.toggle('active', mode === 'encrypt');
  document.getElementById('mode-decrypt').classList.toggle('active', mode === 'decrypt');
  document.getElementById('input-label').textContent = mode === 'encrypt' ? 'Texto plano' : 'Texto cifrado';
  document.getElementById('btn-label').textContent = mode === 'encrypt' ? '🔒 Cifrar Mensaje' : '🔓 Descifrar Mensaje';
  document.getElementById('msg-input').placeholder = mode === 'encrypt'
    ? 'Escribe tu mensaje aquí...'
    : 'Pega el texto cifrado aquí...';
  onInputChange();
}

/** Actualiza info de caracteres al escribir. */
function onInputChange() {
  const raw = document.getElementById('msg-input').value;
  const normalized = normalizeText(raw);
  const n = State.matrixSize;
  const needed = n - (normalized.length % n || n);
  const padded = normalized.length % n !== 0 ? normalized.length + needed : normalized.length;
  document.getElementById('char-info').textContent =
    `${normalized.length} letra(s) válida(s) · ${Math.ceil(normalized.length / n)} bloque(s) de ${n}`;
}

/** Toggle de un paso (acordeón). */
function toggleStep(header) {
  const body   = header.nextElementSibling;
  const toggle = header.querySelector('.step-toggle');
  const isOpen = body.classList.contains('open');
  body.classList.toggle('open', !isOpen);
  toggle.classList.toggle('open', !isOpen);
}

/** Limpia todo. */
function clearAll() {
  document.getElementById('msg-input').value = '';
  document.getElementById('char-info').textContent = '';
  document.getElementById('steps-container').innerHTML = '';
  document.getElementById('result-card').classList.add('hidden');
  document.getElementById('progress-bar-wrap').classList.add('hidden');
}

/** Copia el resultado al portapapeles. */
function copyResult() {
  const text = document.getElementById('result-output').textContent;
  navigator.clipboard.writeText(text).then(() => {
    const btn = event.target;
    const orig = btn.textContent;
    btn.textContent = '✅ Copiado!';
    setTimeout(() => btn.textContent = orig, 1500);
  });
}

/* ─────────────────────────────────────────────
   §5  PROCESO PRINCIPAL (cifrar / descifrar)
───────────────────────────────────────────── */

/** Punto de entrada al pulsar el botón principal. */
async function processMessage() {
  if (State.processing) return;

  const rawInput = document.getElementById('msg-input').value.trim();
  if (!rawInput) { showAlert('Por favor escribe un mensaje.'); return; }

  const M = readMatrixFromDOM();
  const { valid } = validateMatrix(M);
  if (!valid) { showAlert('La matriz no es válida. Corrígela antes de continuar.'); return; }

  const text = normalizeText(rawInput);
  if (!text) { showAlert('El mensaje no contiene letras válidas (A-Z).'); return; }

  State.processing = true;
  clearSteps();
  document.getElementById('result-card').classList.add('hidden');

  if (State.mode === 'encrypt') {
    await runEncrypt(text, M);
  } else {
    await runDecrypt(text, M);
  }

  State.processing = false;
}

/** Borra solo los pasos. */
function clearSteps() {
  document.getElementById('steps-container').innerHTML = '';
}

/**
 * Muestra la barra de progreso y la avanza.
 * @param {number} pct - 0 a 100
 */
function setProgress(pct) {
  const wrap = document.getElementById('progress-bar-wrap');
  wrap.classList.remove('hidden');
  document.getElementById('progress-bar').style.width = pct + '%';
  document.getElementById('progress-label').textContent = Math.round(pct) + '%';
  if (pct >= 100) setTimeout(() => wrap.classList.add('hidden'), 800);
}

/**
 * Muestra una step-card con animación de aparición.
 * @param {HTMLElement} card
 * @param {number} delay - ms
 */
function animateCard(card, delay = 0) {
  return new Promise(resolve => {
    setTimeout(() => {
      card.classList.add('visible');
      setTimeout(resolve, 400);
    }, delay);
  });
}

/** Pausa async. */
const sleep = ms => new Promise(r => setTimeout(r, ms));

/* ══ CIFRADO ══ */
async function runEncrypt(text, M) {
  const n = State.matrixSize;
  const totalSteps = 7;
  let step = 0;

  // ── Paso 1: Normalización ──
  step++;
  setProgress((step / totalSteps) * 100);
  const card1 = buildStepCard(1, '📝 Normalización del texto', `
    <p class="text-forest-400 text-sm mb-3">Se eliminan tildes, espacios y caracteres no alfabéticos. El texto se convierte a mayúsculas.</p>
    <div class="flex items-center gap-4 flex-wrap">
      <div class="bg-forest-900/60 rounded-lg px-4 py-2 font-mono text-sm text-forest-200 border border-forest-700/30">
        "${document.getElementById('msg-input').value.trim()}"
      </div>
      <span class="text-forest-500">→</span>
      <div class="bg-forest-800/60 rounded-lg px-4 py-2 font-mono text-sm text-forest-300 font-semibold border border-forest-400/30">
        "${text}"
      </div>
    </div>
  `, true);
  await animateCard(card1, 0);
  await sleep(200);

  // ── Relleno con X si es necesario ──
  let padded = text;
  const rem = padded.length % n;
  if (rem !== 0) padded += 'X'.repeat(n - rem);

  // ── Paso 2: Conversión letras → números ──
  step++;
  setProgress((step / totalSteps) * 100);
  const rows2 = padded.split('').map(ch =>
    `<tr><td>${ch}</td><td>${charToNum(ch)}</td></tr>`
  ).join('');
  const card2 = buildStepCard(2, '🔢 Conversión: Letras → Números (A=0 … Z=25)', `
    <p class="text-forest-400 text-sm mb-3">Cada letra se mapea a su valor numérico. El relleno con "X" (=23) completa bloques incompletos.</p>
    ${rem !== 0 ? `<div class="pill mb-3">Se añadió ${n - rem} "X" de relleno para completar el bloque</div>` : ''}
    <div class="overflow-x-auto">
      <table class="edu-table">
        <thead><tr><th>Letra</th><th>Valor</th></tr></thead>
        <tbody>${rows2}</tbody>
      </table>
    </div>
  `);
  await animateCard(card2, 150);
  await sleep(200);

  // ── Paso 3: Formación de vectores ──
  step++;
  setProgress((step / totalSteps) * 100);
  const nums = padded.split('').map(charToNum);
  const blocks = [];
  for (let i = 0; i < nums.length; i += n) blocks.push(nums.slice(i, i + n));

  const blocksHTML = blocks.map((b, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    return `
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-1">Bloque ${idx + 1}</div>
        ${renderVector(b, letters)}
      </div>
    `;
  }).join('');

  const card3 = buildStepCard(3, '🧮 Formación de vectores columna', `
    <p class="text-forest-400 text-sm mb-3">Los números se agrupan en vectores de tamaño ${n} (tamaño de la matriz clave).</p>
    <div class="flex flex-wrap gap-4 items-start">${blocksHTML}</div>
  `);
  await animateCard(card3, 150);
  await sleep(200);

  // ── Paso 4: Multiplicación matricial ──
  step++;
  setProgress((step / totalSteps) * 100);
  const multDetails = blocks.map((b, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    const raw = matVecMul(M, b);
    const rowsDetail = raw.map((val, i) => {
      const terms = M[i].map((m, k) => `${m}×${b[k]}`).join(' + ');
      return `<div class="mult-block"><span class="mult-eq">Fila ${i+1}:</span> ${terms} = <strong style="color:#c4ecc9">${val}</strong></div>`;
    }).join('');
    return `
      <div class="mb-5">
        <div class="text-xs text-forest-500 font-mono mb-2">Bloque ${idx+1}: [${letters.join('')}]</div>
        <div class="flex flex-wrap items-center gap-3 mb-3">
          ${renderMatrix(M)}
          <span class="text-forest-400 text-lg">×</span>
          ${renderVector(b, letters)}
          <span class="text-forest-400 text-lg">=</span>
          ${renderVector(raw)}
        </div>
        <div>${rowsDetail}</div>
      </div>
    `;
  }).join('<hr style="border-color:rgba(36,92,43,0.2);margin:1rem 0"/>');

  const card4 = buildStepCard(4, '✖ Multiplicación matricial: A × P', `
    <p class="text-forest-400 text-sm mb-3">Cada vector columna se multiplica por la matriz clave A. Los resultados aún no tienen módulo aplicado.</p>
    <div class="font-mono">${multDetails}</div>
  `);
  await animateCard(card4, 150);
  await sleep(200);

  // ── Paso 5: Módulo 26 ──
  step++;
  setProgress((step / totalSteps) * 100);
  const modDetails = blocks.map((b, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    const raw = matVecMul(M, b);
    const modded = raw.map(v => ((v % 26) + 26) % 26);
    const rows = raw.map((v, i) => `
      <div class="mod-step">
        <span class="num-raw">${v}</span>
        <span class="mod-sign">mod 26</span>
        <span>=</span>
        <span class="num-result">${modded[i]}</span>
      </div>
    `).join('');
    return `
      <div class="mb-4">
        <div class="text-xs text-forest-500 font-mono mb-2">Bloque ${idx+1}: [${letters.join('')}]</div>
        ${rows}
      </div>
    `;
  }).join('');

  const card5 = buildStepCard(5, '🔁 Aplicación del módulo 26', `
    <p class="text-forest-400 text-sm mb-3">El módulo 26 reduce cada resultado al rango [0, 25], que corresponde a las 26 letras del alfabeto. Esto garantiza que siempre obtengamos una letra válida.</p>
    <p class="text-forest-500 text-xs font-mono mb-3">x mod 26 = remainder cuando x ÷ 26</p>
    ${modDetails}
  `);
  await animateCard(card5, 150);
  await sleep(200);

  // ── Paso 6: Conversión números → letras ──
  step++;
  setProgress((step / totalSteps) * 100);
  const encBlocks = blocks.map(b => {
    const raw = matVecMul(M, b);
    return raw.map(v => ((v % 26) + 26) % 26);
  });
  const encDetails = encBlocks.map((modVec, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    const encLetters = modVec.map(numToChar);
    const rows = modVec.map((v, i) => `
      <div class="mod-step">
        <span class="num-result">${v}</span>
        <span class="mod-sign">=</span>
        <span class="letter-result">${encLetters[i]}</span>
      </div>
    `).join('');
    return `
      <div class="mb-3">
        <div class="text-xs text-forest-500 font-mono mb-2">Bloque ${idx+1}: ${letters.join('')} → ${encLetters.join('')}</div>
        ${rows}
      </div>
    `;
  }).join('');

  const card6 = buildStepCard(6, '🔤 Conversión: Números → Letras', `
    <p class="text-forest-400 text-sm mb-3">Cada número módulo 26 se convierte nuevamente a su letra correspondiente.</p>
    ${encDetails}
  `);
  await animateCard(card6, 150);
  await sleep(200);

  // ── Paso 7: Resultado final ──
  step++;
  setProgress(100);
  const cipherText = encBlocks.flat().map(numToChar).join('');

  const card7 = buildStepCard(7, '🏁 Resultado final', `
    <div class="flex flex-col sm:flex-row items-center gap-4">
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-2">TEXTO ORIGINAL</div>
        <div class="font-mono text-lg text-forest-200 bg-forest-900/60 rounded-xl px-5 py-3 border border-forest-700/30">${text}</div>
      </div>
      <div class="text-3xl text-forest-500">→</div>
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-2">TEXTO CIFRADO</div>
        <div class="font-mono text-lg font-bold text-white bg-forest-700/60 rounded-xl px-5 py-3 border border-forest-400/40 result-glow">${cipherText}</div>
      </div>
    </div>
  `, true);
  await animateCard(card7, 150);

  // Mostrar resultado
  showResult(text, cipherText);

  // Guardar en historial
  saveHistory({
    date: new Date().toLocaleString('es-CO'),
    op: 'encrypt',
    original: text,
    result: cipherText,
    matrix: M,
  });
}

/* ══ DESCIFRADO ══ */
async function runDecrypt(text, M) {
  const n = State.matrixSize;
  const totalSteps = 8;
  let step = 0;

  // Calcular inversa
  const invData = modInverseMatrix(M);
  if (!invData) { showAlert('La matriz no tiene inverso modular (gcd(det,26)≠1).'); State.processing = false; return; }
  const { inv, det, detMod, detInv, adj } = invData;

  // ── Paso 1: Normalización ──
  step++;
  setProgress((step / totalSteps) * 100);
  const card1 = buildStepCard(1, '📝 Normalización del texto cifrado', `
    <p class="text-forest-400 text-sm mb-3">El texto cifrado se convierte a mayúsculas y se eliminan caracteres no válidos.</p>
    <div class="flex items-center gap-4 flex-wrap">
      <div class="bg-forest-900/60 rounded-lg px-4 py-2 font-mono text-sm text-forest-200 border border-forest-700/30">
        "${document.getElementById('msg-input').value.trim()}"
      </div>
      <span class="text-forest-500">→</span>
      <div class="bg-forest-800/60 rounded-lg px-4 py-2 font-mono text-sm text-forest-300 font-semibold border border-forest-400/30">
        "${text}"
      </div>
    </div>
  `, true);
  await animateCard(card1, 0);
  await sleep(200);

  // Relleno
  let padded = text;
  const rem = padded.length % n;
  if (rem !== 0) padded += 'X'.repeat(n - rem);

  // ── Paso 2: Determinante y validación ──
  step++;
  setProgress((step / totalSteps) * 100);
  const card2 = buildStepCard(2, '🔍 Cálculo del determinante', `
    <p class="text-forest-400 text-sm mb-3">Para poder descifrar necesitamos la matriz inversa A⁻¹. Primero verificamos que la matriz sea invertible módulo 26.</p>
    <div class="space-y-2 font-mono text-sm">
      <div class="inv-step-block">
        <span style="color:#8ed698">Matriz clave A:</span><br/>
        ${M.map(row => '[' + row.join(', ') + ']').join('<br/>')}
      </div>
      <div class="inv-step-block">
        <span style="color:#8ed698">det(A) =</span> <strong style="color:#c4ecc9">${det}</strong><br/>
        <span style="color:#8ed698">det(A) mod 26 =</span> <strong style="color:#c4ecc9">${detMod}</strong><br/>
        <span style="color:#8ed698">gcd(${detMod}, 26) =</span> <strong style="color:#6ee7b7">1 ✅</strong><br/>
        <span style="color:#8ed698">det⁻¹ mod 26 =</span> <strong style="color:#c4ecc9">${detInv}</strong>
        <span style="color:#5bbf68"> (porque ${detMod} × ${detInv} ≡ 1 mod 26)</span>
      </div>
    </div>
  `);
  await animateCard(card2, 150);
  await sleep(200);

  // ── Paso 3: Matriz adjunta ──
  step++;
  setProgress((step / totalSteps) * 100);
  const adjHTML = adj.map(row => row.join(', ')).map(r => `<div>[${r}]</div>`).join('');
  const card3 = buildStepCard(3, '📐 Cálculo de la matriz adjunta (Adj(A))', `
    <p class="text-forest-400 text-sm mb-3">La adjunta es la transpuesta de la matriz de cofactores. Cada cofactor Cᵢⱼ = (−1)^(i+j) · det(Mᵢⱼ), donde Mᵢⱼ es la submatriz menor.</p>
    <div class="flex flex-wrap gap-4 items-start font-mono text-sm">
      <div>
        <div class="text-xs text-forest-500 mb-2">Matriz A</div>
        ${renderMatrix(M)}
      </div>
      <span class="text-forest-400 text-xl self-center">→ Adj →</span>
      <div>
        <div class="text-xs text-forest-500 mb-2">Adj(A)</div>
        ${renderMatrix(adj)}
      </div>
    </div>
    <div class="inv-step-block mt-3">
      Adj(A) sin módulo:<br/>
      ${adjHTML}
    </div>
  `);
  await animateCard(card3, 150);
  await sleep(200);

  // ── Paso 4: Matriz inversa modular ──
  step++;
  setProgress((step / totalSteps) * 100);
  const card4 = buildStepCard(4, '🔄 Matriz inversa A⁻¹ (mod 26)', `
    <p class="text-forest-400 text-sm mb-3">
      La inversa modular se calcula: <code class="pill">A⁻¹ = det⁻¹ × Adj(A) (mod 26)</code>
    </p>
    <div class="flex flex-wrap gap-4 items-start font-mono text-sm">
      <div>
        <div class="text-xs text-forest-500 mb-2">det⁻¹ = ${detInv}</div>
        <div class="inv-step-block">× Adj(A) mod 26</div>
      </div>
      <span class="text-forest-400 text-xl self-center">=</span>
      <div>
        <div class="text-xs text-forest-500 mb-2">A⁻¹ mod 26</div>
        ${renderMatrix(inv)}
      </div>
    </div>
    <div class="inv-step-block mt-3 text-xs">
      Verificación: cada elemento = (${detInv} × cofactor) mod 26<br/>
      ${inv.map((row,i) => `Fila ${i+1}: [${row.join(', ')}]`).join(' | ')}
    </div>
  `);
  await animateCard(card4, 150);
  await sleep(200);

  // ── Paso 5: Conversión del texto cifrado a números ──
  step++;
  setProgress((step / totalSteps) * 100);
  const nums = padded.split('').map(charToNum);
  const rows5 = padded.split('').map(ch =>
    `<tr><td>${ch}</td><td>${charToNum(ch)}</td></tr>`
  ).join('');
  const card5 = buildStepCard(5, '🔢 Conversión: Texto cifrado → Números', `
    <p class="text-forest-400 text-sm mb-3">Las letras del texto cifrado se convierten a valores numéricos.</p>
    <div class="overflow-x-auto">
      <table class="edu-table">
        <thead><tr><th>Letra</th><th>Valor</th></tr></thead>
        <tbody>${rows5}</tbody>
      </table>
    </div>
  `);
  await animateCard(card5, 150);
  await sleep(200);

  // ── Paso 6: Vectores del texto cifrado ──
  step++;
  setProgress((step / totalSteps) * 100);
  const blocks = [];
  for (let i = 0; i < nums.length; i += n) blocks.push(nums.slice(i, i + n));
  const blocksHTML = blocks.map((b, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    return `
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-1">Bloque ${idx+1}</div>
        ${renderVector(b, letters)}
      </div>
    `;
  }).join('');
  const card6 = buildStepCard(6, '🧮 Vectores del texto cifrado', `
    <p class="text-forest-400 text-sm mb-3">Los números se agrupan en vectores de tamaño ${n}.</p>
    <div class="flex flex-wrap gap-4 items-start">${blocksHTML}</div>
  `);
  await animateCard(card6, 150);
  await sleep(200);

  // ── Paso 7: Multiplicación con A⁻¹ ──
  step++;
  setProgress((step / totalSteps) * 100);
  const decBlocks = blocks.map(b => {
    const raw = matVecMul(inv, b);
    return raw.map(v => ((v % 26) + 26) % 26);
  });

  const multDetails7 = blocks.map((b, idx) => {
    const letters = padded.slice(idx * n, idx * n + n).split('');
    const raw = matVecMul(inv, b);
    const modded = raw.map(v => ((v % 26) + 26) % 26);
    const rowsDetail = inv.map((row, i) => {
      const terms = row.map((m, k) => `${m}×${b[k]}`).join(' + ');
      return `<div class="mult-block"><span class="mult-eq">Fila ${i+1}:</span> ${terms} = ${raw[i]} → <strong style="color:#c4ecc9">${modded[i]} mod 26 = ${modded[i]}</strong></div>`;
    }).join('');
    return `
      <div class="mb-5">
        <div class="text-xs text-forest-500 font-mono mb-2">Bloque ${idx+1}: [${letters.join('')}]</div>
        <div class="flex flex-wrap items-center gap-3 mb-3">
          ${renderMatrix(inv)}
          <span class="text-forest-400 text-lg">×</span>
          ${renderVector(b, letters)}
        </div>
        <div>${rowsDetail}</div>
        <div class="text-xs font-mono text-forest-300 mt-2">→ ${modded.map(numToChar).join('')}</div>
      </div>
    `;
  }).join('<hr style="border-color:rgba(36,92,43,0.2);margin:1rem 0"/>');

  const card7 = buildStepCard(7, '✖ Multiplicación: A⁻¹ × C (mod 26)', `
    <p class="text-forest-400 text-sm mb-3">Cada vector del texto cifrado se multiplica por la inversa de la clave para recuperar el texto original.</p>
    <div class="font-mono">${multDetails7}</div>
  `);
  await animateCard(card7, 150);
  await sleep(200);

  // ── Paso 8: Resultado ──
  step++;
  setProgress(100);
  const plainText = decBlocks.flat().map(numToChar).join('');

  const card8 = buildStepCard(8, '🏁 Mensaje descifrado', `
    <div class="flex flex-col sm:flex-row items-center gap-4">
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-2">TEXTO CIFRADO</div>
        <div class="font-mono text-lg text-forest-200 bg-forest-900/60 rounded-xl px-5 py-3 border border-forest-700/30">${text}</div>
      </div>
      <div class="text-3xl text-forest-500">→</div>
      <div class="text-center">
        <div class="text-xs text-forest-500 font-mono mb-2">MENSAJE ORIGINAL</div>
        <div class="font-mono text-lg font-bold text-white bg-forest-700/60 rounded-xl px-5 py-3 border border-forest-400/40 result-glow">${plainText}</div>
      </div>
    </div>
    <p class="text-forest-500 text-xs font-mono mt-3">Nota: Las "X" al final pueden ser relleno añadido durante el cifrado.</p>
  `, true);
  await animateCard(card8, 150);

  showResult(text, plainText, true);

  saveHistory({
    date: new Date().toLocaleString('es-CO'),
    op: 'decrypt',
    original: text,
    result: plainText,
    matrix: M,
  });
}

/** Muestra la tarjeta de resultado. */
function showResult(original, output, isDecrypt = false) {
  document.getElementById('result-card').classList.remove('hidden');
  document.getElementById('result-original').textContent = original;
  document.getElementById('result-output').textContent = output;
  document.getElementById('result-from-label').textContent = isDecrypt ? 'CIFRADO' : 'ORIGINAL';
  document.getElementById('result-to-label').textContent = isDecrypt ? 'DESCIFRADO' : 'CIFRADO';
}

/** Muestra una alerta visual inline. */
function showAlert(msg) {
  const container = document.getElementById('steps-container');
  container.innerHTML = `
    <div class="card border-red-500/30 bg-red-900/10">
      <div class="flex items-start gap-3">
        <span class="text-2xl">⚠️</span>
        <div>
          <div class="font-semibold text-red-300 mb-1">Error de validación</div>
          <div class="text-red-400/80 text-sm font-mono">${msg}</div>
        </div>
      </div>
    </div>
  `;
}

/* ─────────────────────────────────────────────
   §6  HISTORIAL (LocalStorage)
───────────────────────────────────────────── */
const HISTORY_KEY = 'hill_cipher_history';

function saveHistory(entry) {
  try {
    const hist = getHistory();
    hist.unshift(entry);                  // Agregar al inicio
    if (hist.length > 50) hist.pop();     // Limitar a 50 registros
    localStorage.setItem(HISTORY_KEY, JSON.stringify(hist));
  } catch (e) { /* LocalStorage no disponible */ }
}

function getHistory() {
  try {
    return JSON.parse(localStorage.getItem(HISTORY_KEY) || '[]');
  } catch { return []; }
}

function renderHistory() {
  const hist = getHistory();
  const empty = document.getElementById('history-empty');
  const table = document.getElementById('history-table');

  if (!hist.length) {
    empty.classList.remove('hidden');
    table.classList.add('hidden');
    return;
  }

  empty.classList.add('hidden');
  table.classList.remove('hidden');

  table.innerHTML = `
    <table class="hist-table">
      <thead>
        <tr>
          <th>Fecha</th>
          <th>Operación</th>
          <th>Original</th>
          <th>Resultado</th>
          <th>Matriz</th>
        </tr>
      </thead>
      <tbody>
        ${hist.map(h => `
          <tr>
            <td>${h.date}</td>
            <td><span class="hist-badge ${h.op}">${h.op === 'encrypt' ? '🔒 Cifrar' : '🔓 Descifrar'}</span></td>
            <td title="${h.original}">${h.original}</td>
            <td title="${h.result}"><strong>${h.result}</strong></td>
            <td class="text-xs">${h.matrix ? h.matrix.map(r => '['+r.join(',')+']').join(' ') : '-'}</td>
          </tr>
        `).join('')}
      </tbody>
    </table>
  `;
}

function clearHistory() {
  if (!confirm('¿Borrar todo el historial? Esta acción no se puede deshacer.')) return;
  localStorage.removeItem(HISTORY_KEY);
  renderHistory();
}

/* ─────────────────────────────────────────────
   §7  TABLA ALFABETO (sección Aprender)
───────────────────────────────────────────── */
function renderAlphabetTable() {
  const container = document.getElementById('alphabet-table');
  if (container.children.length > 0) return; // Ya renderizada
  for (let i = 0; i < 26; i++) {
    const letter = String.fromCharCode(65 + i);
    const cell = document.createElement('div');
    cell.className = 'alpha-cell';
    cell.innerHTML = `
      <span class="a-letter">${letter}</span>
      <span class="a-num">${i}</span>
    `;
    container.appendChild(cell);
  }
}

/* ─────────────────────────────────────────────
   §8  INICIALIZACIÓN
───────────────────────────────────────────── */
document.addEventListener('DOMContentLoaded', () => {
  // Cargar preset clásico por defecto
  State.matrixValues = [...PRESETS.classic.values];
  buildMatrixGrid();

  // Listener inicial del textarea
  onInputChange();
});
