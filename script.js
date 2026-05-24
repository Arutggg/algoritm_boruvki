/* ============================================
   Алгоритм Борувки
   Построение минимального остовного дерева (MST)
   ============================================ */

// ===== Состояние приложения =====
const state = {
    inputMode: 'json',         // 'json' | 'draw'
    viewMode: 'result',        // 'result' | 'animation'
    vertices: [],              // [{ id, x, y }]
    edges: [],                 // [{ u, v, w }]
    mstEdges: [],              // финальное MST: [{ u, v, w }]
    phases: [],                // история работы алгоритма по фазам
    currentPhase: -1,          // индекс текущей фазы в режиме анимации (-1 = начальное состояние)
    animTimer: null,
    dragState: null,           // для рисования рёбер: { fromId, x, y }
    nextVertexId: 0,
};

// ===== DOM-элементы =====
const $ = id => document.getElementById(id);

const tabs            = document.querySelectorAll('.tab');
const modeJson        = $('modeJson');
const modeDraw        = $('modeDraw');
const jsonInput       = $('jsonInput');
const graphSvg        = $('graphSvg');
const edgesLayer      = $('edgesLayer');
const weightsLayer    = $('weightsLayer');
const verticesLayer   = $('verticesLayer');
const placeholderText = $('placeholderText');

const btnRun     = $('btnRun');
const btnExample = $('btnExample');
const btnClear   = $('btnClear');

const resultEdges    = $('resultEdges');
const resultWeight   = $('resultWeight');
const resultPhases   = $('resultPhases');
const resultVertices = $('resultVertices');
const phaseLog       = $('phaseLog');

const drawVertexCount = $('drawVertexCount');
const drawEdgeCount   = $('drawEdgeCount');

const switchBtns    = document.querySelectorAll('.switch__btn');
const animControls  = $('animControls');
const btnAnimReset  = $('btnAnimReset');
const btnAnimStep   = $('btnAnimStep');
const btnAnimPlay   = $('btnAnimPlay');
const animPhaseInfo = $('animPhaseInfo');

const weightModal   = $('weightModal');
const modalEdgeLbl  = $('modalEdgeLabel');
const weightInput   = $('weightInput');
const modalCancel   = $('modalCancel');
const modalConfirm  = $('modalConfirm');


/* ============================================
   1. Структура данных Union-Find (DSU)
   Используется для эффективного отслеживания
   компонент связности.
   ============================================ */
class DSU {
    constructor(items) {
        this.parent = {};
        this.rank = {};
        items.forEach(x => {
            this.parent[x] = x;
            this.rank[x] = 0;
        });
    }
    find(x) {
        if (this.parent[x] !== x) {
            this.parent[x] = this.find(this.parent[x]); // сжатие путей
        }
        return this.parent[x];
    }
    union(x, y) {
        const rx = this.find(x);
        const ry = this.find(y);
        if (rx === ry) return false;
        // объединение по рангу
        if (this.rank[rx] < this.rank[ry])      this.parent[rx] = ry;
        else if (this.rank[rx] > this.rank[ry]) this.parent[ry] = rx;
        else { this.parent[ry] = rx; this.rank[rx]++; }
        return true;
    }
    components() {
        const comps = {};
        Object.keys(this.parent).forEach(x => {
            const root = this.find(x);
            if (!comps[root]) comps[root] = [];
            comps[root].push(x);
        });
        return comps;
    }
}


/* ============================================
   2. Алгоритм Борувки
   На каждой фазе каждая компонента выбирает
   самое дешёвое ребро, ведущее наружу, и все
   они одновременно объединяются.
   ============================================ */
function boruvka(vertexIds, edges) {
    const dsu = new DSU(vertexIds);
    const mst = [];
    const phases = [];
    let totalWeight = 0;
    let phaseNumber = 0;

    // Сохраняем начальное состояние (фаза 0)
    phases.push({
        number: 0,
        candidates: [],
        addedEdges: [],
        components: cloneComponents(dsu.components()),
        mstSoFar: [],
        log: ['Инициализация: каждая вершина — отдельная компонента.']
    });

    while (true) {
        const comps = dsu.components();
        const compCount = Object.keys(comps).length;
        if (compCount === 1) break;  // одно дерево — готово

        phaseNumber++;
        // Для каждой компоненты ищем самое дешёвое исходящее ребро
        const cheapest = {}; // root → { edge, weight }
        edges.forEach(e => {
            const ru = dsu.find(e.u);
            const rv = dsu.find(e.v);
            if (ru === rv) return; // ребро внутри компоненты — пропускаем

            if (!cheapest[ru] || e.w < cheapest[ru].w ||
                (e.w === cheapest[ru].w && edgeKey(e) < edgeKey(cheapest[ru]))) {
                cheapest[ru] = e;
            }
            if (!cheapest[rv] || e.w < cheapest[rv].w ||
                (e.w === cheapest[rv].w && edgeKey(e) < edgeKey(cheapest[rv]))) {
                cheapest[rv] = e;
            }
        });

        // Если для какой-то компоненты не нашлось ребра — граф несвязный
        const candidates = Object.values(cheapest);
        if (candidates.length === 0) break;

        // Собираем уникальные рёбра-кандидаты (одно ребро могло быть выбрано двумя компонентами)
        const uniqueCandidates = uniqueEdges(candidates);

        // Применяем рёбра, объединяя компоненты
        const addedThisPhase = [];
        const logLines = [];
        const phaseLogHead = `Фаза ${phaseNumber}: компонент — ${compCount}`;

        // Лог "что выбрала каждая компонента"
        Object.entries(cheapest).forEach(([root, edge]) => {
            const compVerts = comps[root].join(', ');
            logLines.push(`Компонента {${compVerts}} выбирает ребро ${edge.u}–${edge.v} (вес ${edge.w})`);
        });

        uniqueCandidates.forEach(e => {
            if (dsu.union(e.u, e.v)) {
                mst.push(e);
                totalWeight += e.w;
                addedThisPhase.push(e);
            }
        });

        if (addedThisPhase.length > 0) {
            logLines.push(`Добавлено в MST: ${addedThisPhase.map(e => `${e.u}–${e.v}`).join(', ')}`);
        }

        phases.push({
            number: phaseNumber,
            candidates: uniqueCandidates,
            addedEdges: addedThisPhase,
            components: cloneComponents(dsu.components()),
            mstSoFar: [...mst],
            log: [phaseLogHead, ...logLines]
        });

        // Защита от бесконечного цикла на несвязных графах
        if (addedThisPhase.length === 0) break;
    }

    return { mstEdges: mst, totalWeight, phases, connected: Object.keys(dsu.components()).length === 1 };
}

function cloneComponents(comps) {
    const out = {};
    for (const k in comps) out[k] = [...comps[k]];
    return out;
}

function edgeKey(e) {
    return [e.u, e.v].sort().join('|') + '|' + e.w;
}

function uniqueEdges(edges) {
    const seen = new Set();
    const result = [];
    edges.forEach(e => {
        const key = [e.u, e.v].sort().join('-');
        if (!seen.has(key)) {
            seen.add(key);
            result.push(e);
        }
    });
    return result;
}


/* ============================================
   3. Парсинг JSON-графа
   Формат: { "A": { "B": 4, "C": 2 }, ... }
   ============================================ */
function parseJsonGraph(text) {
    const obj = JSON.parse(text);
    if (typeof obj !== 'object' || obj === null || Array.isArray(obj)) {
        throw new Error('Граф должен быть JSON-объектом');
    }
    const vertices = Object.keys(obj);
    if (vertices.length === 0) throw new Error('Граф не может быть пустым');

    const edgeMap = new Map(); // ключ "A|B" (сортированный) → вес
    for (const u of vertices) {
        const neighbors = obj[u];
        if (typeof neighbors !== 'object' || neighbors === null) {
            throw new Error(`Соседи вершины "${u}" должны быть объектом`);
        }
        for (const v in neighbors) {
            const w = neighbors[v];
            if (typeof w !== 'number' || !isFinite(w) || w <= 0) {
                throw new Error(`Вес ребра ${u}–${v} должен быть положительным числом`);
            }
            if (!vertices.includes(v)) {
                throw new Error(`Вершина "${v}" встречается как сосед, но не объявлена в графе`);
            }
            const key = [u, v].sort().join('|');
            if (edgeMap.has(key)) {
                if (edgeMap.get(key) !== w) {
                    throw new Error(`Несогласованные веса ребра ${u}–${v}: ${edgeMap.get(key)} и ${w}`);
                }
            } else {
                edgeMap.set(key, w);
            }
        }
    }

    const edges = [];
    for (const [key, w] of edgeMap.entries()) {
        const [u, v] = key.split('|');
        edges.push({ u, v, w });
    }
    return { vertices, edges };
}


/* ============================================
   4. Раскладка вершин по кругу (для JSON-ввода)
   ============================================ */
function layoutInCircle(vertexIds) {
    const cx = 450, cy = 250;
    const r = Math.min(180, 60 + vertexIds.length * 12);
    const n = vertexIds.length;
    const result = [];
    vertexIds.forEach((id, i) => {
        const angle = (i / n) * 2 * Math.PI - Math.PI / 2;
        result.push({
            id,
            x: cx + r * Math.cos(angle),
            y: cy + r * Math.sin(angle)
        });
    });
    return result;
}


/* ============================================
   5. Отрисовка графа на SVG
   ============================================ */
function renderGraph(opts = {}) {
    // opts: { mstEdges, candidateEdges, components }
    edgesLayer.innerHTML = '';
    weightsLayer.innerHTML = '';
    verticesLayer.innerHTML = '';

    if (state.vertices.length === 0) {
        placeholderText.style.display = '';
        return;
    }
    placeholderText.style.display = 'none';

    const vmap = {};
    state.vertices.forEach(v => vmap[v.id] = v);

    // Определяем цвет компонент
    const componentColor = {};
    if (opts.components) {
        const roots = Object.keys(opts.components);
        roots.forEach((root, idx) => {
            const colorIdx = (idx % 7) + 1;
            opts.components[root].forEach(vid => {
                componentColor[vid] = colorIdx;
            });
        });
    }

    // Множества для классификации рёбер
    const mstKeys = new Set((opts.mstEdges || []).map(e => [e.u, e.v].sort().join('|')));
    const candKeys = new Set((opts.candidateEdges || []).map(e => [e.u, e.v].sort().join('|')));

    // Рисуем рёбра
    state.edges.forEach(e => {
        const a = vmap[e.u], b = vmap[e.v];
        if (!a || !b) return;
        const key = [e.u, e.v].sort().join('|');

        const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
        line.setAttribute('x1', a.x);
        line.setAttribute('y1', a.y);
        line.setAttribute('x2', b.x);
        line.setAttribute('y2', b.y);
        line.setAttribute('class', 'edge' +
            (mstKeys.has(key)  ? ' edge--mst'       : '') +
            (candKeys.has(key) ? ' edge--candidate' : ''));
        line.dataset.edgeKey = key;
        // ПКМ — удалить ребро (в режиме рисования)
        line.addEventListener('contextmenu', (ev) => {
            ev.preventDefault();
            if (state.inputMode === 'draw') {
                removeEdge(e.u, e.v);
            }
        });
        edgesLayer.appendChild(line);

        // Подпись веса — фон + текст в средней точке
        const mx = (a.x + b.x) / 2;
        const my = (a.y + b.y) / 2;
        const wStr = String(e.w);
        const padX = 6 + wStr.length * 4;
        const rect = document.createElementNS('http://www.w3.org/2000/svg', 'rect');
        rect.setAttribute('x', mx - padX);
        rect.setAttribute('y', my - 9);
        rect.setAttribute('width', padX * 2);
        rect.setAttribute('height', 18);
        rect.setAttribute('rx', 3);
        rect.setAttribute('class', 'weight-bg');
        weightsLayer.appendChild(rect);

        const label = document.createElementNS('http://www.w3.org/2000/svg', 'text');
        label.setAttribute('x', mx);
        label.setAttribute('y', my);
        label.setAttribute('class', 'weight-label');
        label.textContent = wStr;
        weightsLayer.appendChild(label);
    });

    // Рисуем вершины
    state.vertices.forEach(v => {
        const g = document.createElementNS('http://www.w3.org/2000/svg', 'g');
        const cls = 'vertex' + (componentColor[v.id] ? ` vertex--c${componentColor[v.id]}` : '');
        g.setAttribute('class', cls);
        g.dataset.vertexId = v.id;

        const circle = document.createElementNS('http://www.w3.org/2000/svg', 'circle');
        circle.setAttribute('cx', v.x);
        circle.setAttribute('cy', v.y);
        circle.setAttribute('r', 18);
        g.appendChild(circle);

        const text = document.createElementNS('http://www.w3.org/2000/svg', 'text');
        text.setAttribute('x', v.x);
        text.setAttribute('y', v.y);
        text.textContent = v.id;
        g.appendChild(text);

        // Обработчики только в режиме рисования
        if (state.inputMode === 'draw') {
            g.addEventListener('mousedown', (ev) => startEdgeDrag(ev, v.id));
            g.addEventListener('contextmenu', (ev) => {
                ev.preventDefault();
                removeVertex(v.id);
            });
        }
        verticesLayer.appendChild(g);
    });
}


/* ============================================
   6. Запуск алгоритма и вывод результата
   ============================================ */
function runAlgorithm() {
    try {
        // Если JSON-режим — парсим JSON и перестраиваем вершины
        if (state.inputMode === 'json') {
            const text = jsonInput.value.trim();
            if (!text) {
                showError('Введите граф в формате JSON или загрузите пример.');
                return;
            }
            const { vertices, edges } = parseJsonGraph(text);
            state.vertices = layoutInCircle(vertices);
            state.edges = edges;
            state.nextVertexId = vertices.length;
        }

        if (state.vertices.length === 0) {
            showError('Добавьте хотя бы одну вершину.');
            return;
        }
        if (state.edges.length === 0 && state.vertices.length > 1) {
            showError('Добавьте рёбра между вершинами.');
            return;
        }

        const vertexIds = state.vertices.map(v => v.id);
        const result = boruvka(vertexIds, state.edges);

        state.mstEdges = result.mstEdges;
        state.phases = result.phases;
        state.currentPhase = result.phases.length - 1; // последняя фаза = финальное MST

        // Заполнение результатов
        if (result.connected) {
            const edgesStr = result.mstEdges
                .map(e => `${e.u}–${e.v}(${e.w})`)
                .join(', ');
            resultEdges.textContent = edgesStr || '—';
            resultWeight.textContent = result.totalWeight;
        } else {
            resultEdges.innerHTML = '<span style="color:var(--danger)">граф несвязный</span>';
            resultWeight.textContent = '—';
        }
        resultPhases.textContent = result.phases.length - 1; // не считаем "нулевую" инициализацию
        resultVertices.textContent = state.vertices.length;

        renderPhaseLog(result.phases);

        // Отрисовка в зависимости от выбранного режима показа
        if (state.viewMode === 'result') {
            renderGraph({
                mstEdges: result.mstEdges,
                components: result.phases[result.phases.length - 1].components
            });
        } else {
            // Режим анимации: показываем последнюю фазу
            renderAnimationFrame(state.currentPhase);
        }
    } catch (err) {
        showError(`Ошибка: ${err.message}`);
    }
}

function showError(msg) {
    state.mstEdges = [];
    state.phases = [];
    state.currentPhase = -1;
    resultEdges.innerHTML = `<span style="color:var(--danger)">${escapeHtml(msg)}</span>`;
    resultWeight.textContent = '—';
    resultPhases.textContent = '—';
    resultVertices.textContent = state.vertices.length || '—';
    phaseLog.textContent = '—';
    renderGraph();
}

function escapeHtml(s) {
    return String(s)
        .replace(/&/g, '&amp;').replace(/</g, '&lt;')
        .replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}


/* ============================================
   7. Отрисовка журнала фаз
   ============================================ */
function renderPhaseLog(phases, activeIdx = -1) {
    if (!phases || phases.length === 0) {
        phaseLog.textContent = '—';
        return;
    }
    const html = phases.map((ph, idx) => {
        const activeClass = idx === activeIdx ? ' log-phase--active' : '';
        const head = ph.log[0];
        const rest = ph.log.slice(1);
        const restHtml = rest.length
            ? rest.map(line => `<div class="log-phase__item">• ${escapeHtml(line)}</div>`).join('')
            : '';
        return `<div class="log-phase${activeClass}">
            <div class="log-phase__head">${escapeHtml(head)}</div>
            ${restHtml}
        </div>`;
    }).join('');
    phaseLog.innerHTML = html;
}


/* ============================================
   8. Режим анимации: рендер кадра по индексу фазы
   ============================================ */
function renderAnimationFrame(idx) {
    if (idx < 0 || idx >= state.phases.length) return;
    const ph = state.phases[idx];

    renderGraph({
        mstEdges: ph.mstSoFar,
        candidateEdges: ph.candidates,
        components: ph.components
    });

    animPhaseInfo.textContent = `Фаза ${ph.number} / ${state.phases.length - 1}`;
    btnAnimReset.disabled = idx === 0;
    btnAnimStep.disabled  = idx === state.phases.length - 1;

    renderPhaseLog(state.phases, idx);
}

function animReset() {
    if (state.phases.length === 0) return;
    state.currentPhase = 0;
    renderAnimationFrame(0);
    stopAutoPlay();
}

function animStep() {
    if (state.phases.length === 0) return;
    if (state.currentPhase < state.phases.length - 1) {
        state.currentPhase++;
        renderAnimationFrame(state.currentPhase);
    }
    if (state.currentPhase === state.phases.length - 1) {
        stopAutoPlay();
    }
}

function stopAutoPlay() {
    if (state.animTimer) {
        clearInterval(state.animTimer);
        state.animTimer = null;
        btnAnimPlay.textContent = '▶';
    }
}

function toggleAutoPlay() {
    if (state.phases.length === 0) return;
    if (state.animTimer) {
        stopAutoPlay();
    } else {
        // Если на последней фазе — начнём с начала
        if (state.currentPhase === state.phases.length - 1) {
            state.currentPhase = 0;
            renderAnimationFrame(0);
        }
        btnAnimPlay.textContent = '⏸';
        state.animTimer = setInterval(() => {
            if (state.currentPhase >= state.phases.length - 1) {
                stopAutoPlay();
                return;
            }
            animStep();
        }, 1500);
    }
}


/* ============================================
   9. Режим рисования мышью
   ============================================ */
function getSvgPoint(ev) {
    const pt = graphSvg.createSVGPoint();
    pt.x = ev.clientX;
    pt.y = ev.clientY;
    const ctm = graphSvg.getScreenCTM().inverse();
    return pt.matrixTransform(ctm);
}

function findVertexAt(x, y, radius = 22) {
    for (const v of state.vertices) {
        const dx = v.x - x, dy = v.y - y;
        if (dx * dx + dy * dy <= radius * radius) return v;
    }
    return null;
}

function nextVertexLabel() {
    // Используем латинские буквы A..Z, потом AA, AB и т.д.
    let n = state.nextVertexId;
    let label = '';
    do {
        label = String.fromCharCode(65 + (n % 26)) + label;
        n = Math.floor(n / 26) - 1;
    } while (n >= 0);
    state.nextVertexId++;
    // Если такая метка уже есть — попробуем следующую
    while (state.vertices.some(v => v.id === label)) {
        return nextVertexLabel();
    }
    return label;
}

function addVertex(x, y) {
    const id = nextVertexLabel();
    state.vertices.push({ id, x, y });
    updateDrawStats();
    renderGraph();
}

function removeVertex(id) {
    state.vertices = state.vertices.filter(v => v.id !== id);
    state.edges = state.edges.filter(e => e.u !== id && e.v !== id);
    updateDrawStats();
    renderGraph();
}

function removeEdge(u, v) {
    state.edges = state.edges.filter(e =>
        !((e.u === u && e.v === v) || (e.u === v && e.v === u))
    );
    updateDrawStats();
    renderGraph();
}

function updateDrawStats() {
    drawVertexCount.textContent = state.vertices.length;
    drawEdgeCount.textContent = state.edges.length;
}

function startEdgeDrag(ev, fromId) {
    if (state.inputMode !== 'draw') return;
    ev.preventDefault();
    ev.stopPropagation();
    const pt = getSvgPoint(ev);
    state.dragState = { fromId, x: pt.x, y: pt.y };

    // Если зажат Shift — режим перетаскивания вершины
    if (ev.shiftKey) {
        state.dragState.mode = 'move';
    } else {
        state.dragState.mode = 'edge';
        drawDragLine();
    }
}

function drawDragLine() {
    // Удаляем предыдущую временную линию
    const old = document.getElementById('tempDragLine');
    if (old) old.remove();
    if (!state.dragState || state.dragState.mode !== 'edge') return;

    const fromV = state.vertices.find(v => v.id === state.dragState.fromId);
    if (!fromV) return;

    const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
    line.setAttribute('id', 'tempDragLine');
    line.setAttribute('x1', fromV.x);
    line.setAttribute('y1', fromV.y);
    line.setAttribute('x2', state.dragState.x);
    line.setAttribute('y2', state.dragState.y);
    line.setAttribute('stroke', '#1e40af');
    line.setAttribute('stroke-width', '2');
    line.setAttribute('stroke-dasharray', '5 4');
    line.style.pointerEvents = 'none';
    edgesLayer.appendChild(line);
}

graphSvg.addEventListener('mousemove', (ev) => {
    if (!state.dragState) return;
    const pt = getSvgPoint(ev);
    state.dragState.x = pt.x;
    state.dragState.y = pt.y;

    if (state.dragState.mode === 'move') {
        const v = state.vertices.find(x => x.id === state.dragState.fromId);
        if (v) {
            v.x = pt.x;
            v.y = pt.y;
            renderGraph();
        }
    } else if (state.dragState.mode === 'edge') {
        drawDragLine();
    }
});

graphSvg.addEventListener('mouseup', (ev) => {
    if (!state.dragState) return;
    const wasMode = state.dragState.mode;
    const fromId = state.dragState.fromId;
    const pt = getSvgPoint(ev);
    state.dragState = null;
    const tempLine = document.getElementById('tempDragLine');
    if (tempLine) tempLine.remove();

    if (wasMode === 'edge') {
        const target = findVertexAt(pt.x, pt.y);
        if (target && target.id !== fromId) {
            // Проверяем, нет ли уже ребра
            const existing = state.edges.find(e =>
                (e.u === fromId && e.v === target.id) ||
                (e.u === target.id && e.v === fromId)
            );
            if (existing) {
                // Показываем модалку для обновления веса
                openWeightModal(fromId, target.id, existing.w, (newW) => {
                    existing.w = newW;
                    renderGraph();
                });
            } else {
                openWeightModal(fromId, target.id, 1, (w) => {
                    state.edges.push({ u: fromId, v: target.id, w });
                    updateDrawStats();
                    renderGraph();
                });
            }
        }
    }
});

graphSvg.addEventListener('mousedown', (ev) => {
    if (state.inputMode !== 'draw') return;
    if (ev.button !== 0) return;
    // Если клик не по вершине — добавляем новую
    const pt = getSvgPoint(ev);
    if (findVertexAt(pt.x, pt.y)) return; // клик попал в вершину — обрабатывается там
    if (ev.target.closest('.vertex')) return;
    addVertex(pt.x, pt.y);
});

graphSvg.addEventListener('contextmenu', (ev) => {
    if (state.inputMode === 'draw') ev.preventDefault();
});


/* ============================================
   10. Модалка для ввода веса ребра
   ============================================ */
let modalCallback = null;

function openWeightModal(u, v, currentWeight, onConfirm) {
    modalEdgeLbl.textContent = `${u} — ${v}`;
    weightInput.value = currentWeight;
    weightModal.classList.remove('modal--hidden');
    weightInput.focus();
    weightInput.select();
    modalCallback = onConfirm;
}

function closeWeightModal() {
    weightModal.classList.add('modal--hidden');
    modalCallback = null;
}

modalConfirm.addEventListener('click', () => {
    const w = parseInt(weightInput.value, 10);
    if (!isFinite(w) || w <= 0) {
        weightInput.focus();
        return;
    }
    if (modalCallback) modalCallback(w);
    closeWeightModal();
});

modalCancel.addEventListener('click', closeWeightModal);

weightInput.addEventListener('keydown', (e) => {
    if (e.key === 'Enter') modalConfirm.click();
    if (e.key === 'Escape') closeWeightModal();
});


/* ============================================
   11. Переключатели режимов
   ============================================ */
tabs.forEach(tab => {
    tab.addEventListener('click', () => {
        tabs.forEach(t => t.classList.remove('tab--active'));
        tab.classList.add('tab--active');
        state.inputMode = tab.dataset.mode;

        if (state.inputMode === 'json') {
            modeJson.classList.add('mode--active');
            modeDraw.classList.remove('mode--active');
            graphSvg.classList.remove('mode-draw');
        } else {
            modeJson.classList.remove('mode--active');
            modeDraw.classList.add('mode--active');
            graphSvg.classList.add('mode-draw');
            updateDrawStats();
        }
        renderGraph(); // перерисовать с правильными обработчиками
    });
});

switchBtns.forEach(btn => {
    btn.addEventListener('click', () => {
        switchBtns.forEach(b => b.classList.remove('switch__btn--active'));
        btn.classList.add('switch__btn--active');
        state.viewMode = btn.dataset.view;
        stopAutoPlay();

        if (state.viewMode === 'animation') {
            animControls.classList.remove('anim-controls--hidden');
            if (state.phases.length > 0) {
                state.currentPhase = 0;
                renderAnimationFrame(0);
            }
        } else {
            animControls.classList.add('anim-controls--hidden');
            if (state.mstEdges.length > 0) {
                renderGraph({
                    mstEdges: state.mstEdges,
                    components: state.phases[state.phases.length - 1].components
                });
                renderPhaseLog(state.phases);
            }
        }
    });
});


/* ============================================
   12. Главные кнопки
   ============================================ */
btnRun.addEventListener('click', runAlgorithm);

btnExample.addEventListener('click', () => {
    const example = `{
  "A": {"B": 4, "C": 2},
  "B": {"A": 4, "D": 3, "E": 7},
  "C": {"A": 2, "D": 5, "F": 6},
  "D": {"B": 3, "C": 5, "E": 1, "F": 8},
  "E": {"B": 7, "D": 1, "F": 2},
  "F": {"C": 6, "D": 8, "E": 2}
}`;
    jsonInput.value = example;
    // переключаемся в JSON-режим
    document.querySelector('.tab[data-mode="json"]').click();
    runAlgorithm();
});

btnClear.addEventListener('click', () => {
    state.vertices = [];
    state.edges = [];
    state.mstEdges = [];
    state.phases = [];
    state.currentPhase = -1;
    state.nextVertexId = 0;
    jsonInput.value = '';
    resultEdges.textContent = '—';
    resultWeight.textContent = '—';
    resultPhases.textContent = '—';
    resultVertices.textContent = '—';
    phaseLog.textContent = '—';
    animPhaseInfo.textContent = '—';
    updateDrawStats();
    stopAutoPlay();
    renderGraph();
});

btnAnimReset.addEventListener('click', animReset);
btnAnimStep.addEventListener('click', animStep);
btnAnimPlay.addEventListener('click', toggleAutoPlay);


/* ============================================
   13. Инициализация: первичная отрисовка
   ============================================ */
renderGraph();
updateDrawStats();

console.log('Boruvka app: готов к работе.');
