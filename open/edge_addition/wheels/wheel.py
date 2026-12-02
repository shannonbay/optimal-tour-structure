"""Task 1: rim order with hub inserted is optimal for planar graphs with all
vertices but h on the outer face.  Vertex h = n, rim = 0..n-1 in outer order.
Checks: opt (Held-Karp, all pairs) == min over insertion positions.
Also: is the best insertion always at a rim edge with an end adjacent to h?
Also: counter-tests where chords are outside (h universal over outerplanar)."""
import random, sys, time
import networkx as nx
from core import metric, held_karp, tour_len, weightings

def wheel_like(n, rng, chords=True, drop=0.0, spokes_frac=1.0):
    h = n
    A = sorted(rng.sample(range(n), max(1, int(round(spokes_frac * n)))))
    if spokes_frac >= 1:
        A = list(range(n))
    E = set((i, (i + 1) % n) for i in range(n))
    E = set(tuple(sorted(e)) for e in E)
    for a in A:
        E.add((a, h))
    if chords:
        # sectors between consecutive spokes: polygon a_j .. a_{j+1} (cyclic)
        for j in range(len(A)):
            a, b = A[j], A[(j + 1) % len(A)]
            seg = []
            x = a
            while True:
                seg.append(x)
                if x == b and len(seg) > 1:
                    break
                x = (x + 1) % n
                if len(A) == 1 and x == a:
                    break
            # random non-crossing chords inside polygon seg (outerplanar)
            add_chords(seg, E, rng)
    E = sorted(E)
    if drop:
        G = nx.Graph(E)
        for e in list(E):
            if rng.random() < drop:
                G.remove_edge(*e)
                if not nx.is_connected(G) or G.number_of_nodes() < n + 1:
                    G.add_edge(*e)
        E = sorted(tuple(sorted(e)) for e in G.edges())
    return E, set(A)

def add_chords(seg, E, rng):
    if len(seg) < 4:
        return
    if rng.random() < 0.5:
        return
    i = 0
    j = rng.randrange(2, len(seg) - 1) if len(seg) > 3 else 2
    E.add(tuple(sorted((seg[i], seg[j]))))
    add_chords(seg[:j + 1], E, rng)
    add_chords(seg[j:] + [seg[0]], E, rng)

def best_insertion(D, n):
    rim = sum(D[i, (i + 1) % n] for i in range(n))
    g = [D[i, n] + D[n, (i + 1) % n] - D[i, (i + 1) % n] for i in range(n)]
    return rim, g

def run(tag, n, count, rng, outside=False, **kw):
    bad = 0; badA = 0; worst = 1.0
    for t in range(count):
        if outside:
            # h universal; chords among rim drawn inside the rim (h outside)
            E = set(tuple(sorted((i, (i + 1) % n))) for i in range(n))
            add_chords(list(range(n)), E, rng)
            E |= {(i, n) for i in range(n)}
            E = sorted(E); A = set(range(n))
        else:
            E, A = wheel_like(n, rng, **kw)
        for w in weightings(len(E), rng, 5):
            D = metric(n + 1, E, w)
            opt = held_karp(D)
            rim, g = best_insertion(D, n)
            r = rim + min(g)
            rA = rim + min(g[i] for i in range(n) if i in A or (i + 1) % n in A)
            if r > opt * (1 + 1e-9) + 1e-9:
                bad += 1; worst = max(worst, r / opt)
                if bad <= 2:
                    print('  FAIL', tag, n, E, [round(x, 3) for x in w], opt, r)
            if rA > r * (1 + 1e-9) + 1e-9:
                badA += 1
                if badA <= 2:
                    print('  insertion not at N(h):', n, E, [round(x, 3) for x in w], r, rA)
    print(f'{tag} n={n}: {count*5} weightings, fails={bad} worst={worst:.4f}, nonN(h)-insertion-needed={badA}', flush=True)

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    t0 = time.time()
    for n in range(3, 10):
        run('wheel', n, 200 if n < 9 else 60, rng, chords=False)
    for n in range(4, 10):
        run('planar1', n, 200 if n < 9 else 60, rng, chords=True, spokes_frac=rng.choice([0.3, 0.5, 0.7]))
        run('planar1drop', n, 200 if n < 9 else 60, rng, chords=True, drop=0.3, spokes_frac=0.6)
    for n in range(4, 9):
        run('outside(h universal, chords)', n, 200, rng, outside=True)
    print('time', time.time() - t0)
