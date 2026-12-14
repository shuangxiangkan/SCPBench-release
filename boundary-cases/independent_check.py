"""Independent check of two instances, written from the definitions in the source papers.
Does not use any SCPBench code."""
import itertools

def components(vertices, adj, removed):
    left = set(vertices) - set(removed)
    comps = []
    while left:
        start = next(iter(left)); seen = {start}; stack = [start]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y in left and y not in seen:
                    seen.add(y); stack.append(y)
        comps.append(seen); left -= seen
    return comps

def is_cut(vertices, adj, removed):
    comps = components(vertices, adj, removed)
    return len(comps) >= 2 or (len(comps) == 1 and len(comps[0]) == 1)

# ---- Bubble-sort star graph BS_n (You, Jiang, Han 2023, Definition 1)
def bs(n):
    V = ["".join(p) for p in itertools.permutations("1234567"[:n])]
    adj = {v: set() for v in V}
    for v in V:
        for i in range(2, n + 1):                 # exchange positions 1 and i
            w = list(v); w[0], w[i-1] = w[i-1], w[0]; adj[v].add("".join(w))
        for i in range(2, n):                     # exchange positions i and i+1, 2 <= i <= n-1
            w = list(v); w[i-1], w[i] = w[i], w[i-1]; adj[v].add("".join(w))
    return V, adj

V, adj = bs(4)
assert len(V) == 24 and all(len(adj[v]) == 5 for v in V)
edges = sorted({tuple(sorted((u, v))) for u in V for v in adj[u]})
cut = [("1234", "1243"), ("2341", "2431"), ("3214", "4213"), ("3421", "4321")]
assert all(tuple(sorted(e)) in edges for e in cut), "not all are links"
removed = {x for e in cut for x in e}
comps = components(V, adj, removed)
print("BS_4: 4 links ->", sorted(map(sorted, comps), key=len)[0], "sizes", sorted(len(c) for c in comps))
small = [k for k in (1, 2, 3) if any(is_cut(V, adj, {x for e in F for x in e}) for F in itertools.combinations(edges, k))]
print("BS_4: links =", len(edges), "| sizes below 4 that admit a cut:", small, "| the formula 2n-3 gives", 5)

# ---- Moebius cube (Zhao, Xue, Deng, Li 2024, Definitions 1.2 and 1.3); u = u_{n-1} ... u_0
def mq(n, kind):
    V = ["".join(b) for b in itertools.product("01", repeat=n)]
    flip = {"0": "1", "1": "0"}
    adj = {v: set() for v in V}
    for u in V:
        bit = lambda i: u[n-1-i]                  # u_i
        for i in range(0, n - 1):                 # 0 <= i <= n-2
            w = list(u)
            if bit(i + 1) == "0":
                w[n-1-i] = flip[w[n-1-i]]         # flip u_i
            else:
                for j in range(0, i + 1):         # flip u_i ... u_0
                    w[n-1-j] = flip[w[n-1-j]]
            adj[u].add("".join(w))
        w = list(u)                               # i = n-1
        if kind == 0:
            w[0] = flip[w[0]]
        else:
            w = [flip[c] for c in w]
        adj[u].add("".join(w))
    assert all(u in adj[v] for u in V for v in adj[u]), "not symmetric"
    return V, adj

V, adj = mq(4, 1)
assert all(len(adj[v]) == 4 for v in V)
stars = [(c, pair) for c in V for pair in itertools.combinations(sorted(adj[c]), 2)]
print("MQ^(1)_4: copies of K_{1,2} =", len(stars))
sets = [frozenset((c,) + p) for c, p in stars]
single = sum(is_cut(V, adj, s) for s in sets)
pairs = sum(is_cut(V, adj, a | b) for a, b in itertools.combinations(sets, 2))
print("MQ^(1)_4: single copies that are cuts:", single, "| pairs that are cuts:", pairs, "of", len(sets)*(len(sets)-1)//2, "| the formula ceil(n/2) gives", 2)
wit = [("0000", ("0001", "0010")), ("0001", ("0000", "0101")), ("1000", ("0111", "1001"))]
ok = all(set(l) <= adj[c] for c, l in wit)
removed = {x for c, l in wit for x in (c,) + l}
comps = components(V, adj, removed)
print("MQ^(1)_4: the three stars are copies:", ok, "| components after removal:", sorted(map(sorted, comps), key=len)[0], sorted(len(c) for c in comps))
for kind, n in ((0, 4), (1, 5), (0, 5)):
    V, adj = mq(n, kind)
    sets = [frozenset((c,) + p) for c in V for p in itertools.combinations(sorted(adj[c]), 2)]
    k2 = any(is_cut(V, adj, a | b) for a, b in itertools.combinations(sets, 2))
    print(f"MQ^({kind})_{n}: some pair of K_{{1,2}} is a cut: {k2} (formula gives {-(-n//2)})")
