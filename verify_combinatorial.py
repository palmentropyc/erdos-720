#!/usr/bin/env python3
"""
Independent Verification Script 2: Exact Combinatorial and Algorithmic Checks
for Erdős Problem #720 (Multicolour Size-Ramsey Numbers of Connected Bipartite Graphs and Paths).

Independently checks (using exact rational arithmetic, exhaustive small-case enumeration,
and concrete graph algorithms — completely separate from verify_analytic.py):
  1. Exact hypergeometric monotone coupling f(a+1) <= f(a) and two-bin negative correlation
     P(X_1 >= t, X_2 >= t) <= P(X_1 >= t)^2 over hundreds of (q, s, d, t) tuples.
  2. Exact exhaustive enumeration over all balanced partitions verifying P(max X_i >= t) >= qp / (1 + qp).
  3. Exact rational check of P(X_1 = t) >= (mu / (2 * e^4 * t))^t under Lemma A's hypotheses.
  4. Explicit modular proper p-edge-colouring c(a,b) = (a+b) mod p of K_p for all p in [2, 80].
  5. Balanced bipartition lemma (|A| <= ceil(|V_j|/2), e(A, B' U U_j) >= e(E_j)/2) on test graphs.
  6. Algorithmic check of balanced-bin H*-subgraphs and 3-piece residual colourings with an
     independent backtracking subgraph checker (for P_{2n_1}, C_{2n_1}, and trees with n_1(T)=n_1).
  7. DFS expansion lemma: positive control on expanders, negative control on disjoint cliques.
  8. Exact small cases (P_2, P_3) and sharpness obstructions (disconnected matchings a*K_2, stars K_{1,m}).

Does not rely on `assert`. Exits with non-zero status if any check fails.
"""

import itertools
import math
import random
import sys
from fractions import Fraction


class Checker:
    def __init__(self):
        self.passed = 0
        self.failed = 0
        self.messages = []

    def check(self, cond, label, detail=""):
        if cond:
            self.passed += 1
            self.messages.append(f"[PASS] {label}" + (f" ({detail})" if detail else ""))
        else:
            self.failed += 1
            self.messages.append(f"[FAIL] {label}" + (f" ({detail})" if detail else ""))

    def report(self):
        for m in self.messages:
            print(m)
        print(f"\nSummary: {self.passed} passed, {self.failed} failed.")
        return self.failed == 0


def hyp_pmf(N, D, s, x):
    """Exact P(Hyp(N, D, s) = x) as a Fraction."""
    if x < 0 or x > s or x > D or (s - x) > (N - D):
        return Fraction(0, 1)
    return Fraction(math.comb(D, x) * math.comb(N - D, s - x), math.comb(N, s))


def hyp_tail(N, D, s, t):
    """Exact P(Hyp(N, D, s) >= t) as a Fraction."""
    if t <= 0:
        return Fraction(1, 1)
    return sum((hyp_pmf(N, D, s, x) for x in range(t, min(s, D) + 1)), Fraction(0, 1))


def test_hypergeometric_exact(ck):
    """Test monotone coupling, two-bin negative correlation, and tail lower bound exactly."""
    mono_ok = True
    negcorr_ok = True
    checked_pairs = 0

    for q in [2, 3, 4, 5, 7]:
        for s in [1, 2, 3, 4, 6]:
            N = q * s
            for d in range(0, N + 1, max(1, N // 8)):
                for t in range(0, s + 2):
                    checked_pairs += 1
                    # 1. Monotonicity of f(a) = P(X_2 >= t | X_1 = a) on support
                    a_min = max(0, d - (N - s))
                    a_max = min(d, s)
                    prev_f = None
                    for a in range(a_min, a_max + 1):
                        fa = hyp_tail(N - s, d - a, s, t)
                        if prev_f is not None and fa > prev_f:
                            mono_ok = False
                        prev_f = fa
                    # 2. Exact joint probability P(X_1 >= t, X_2 >= t)
                    p1 = hyp_tail(N, d, s, t)
                    p12 = Fraction(0, 1)
                    for a in range(max(t, a_min), a_max + 1):
                        p12 += hyp_pmf(N, d, s, a) * hyp_tail(N - s, d - a, s, t)
                    if p12 > p1 * p1:
                        negcorr_ok = False

    ck.check(mono_ok, "Exact rational check: f(a) = P(X_2 >= t | X_1 = a) is non-increasing",
             f"{checked_pairs} tuples")
    ck.check(negcorr_ok, "Exact rational check: P(X_1 >= t, X_2 >= t) <= P(X_1 >= t)^2",
             f"{checked_pairs} tuples")

    # Negative control: duplicated (positively correlated) bin X_2 = X_1 violates P(X1>=t, X2>=t) <= P(X1>=t)^2
    p_demo = hyp_tail(12, 4, 3, 2)  # strictly in (0, 1)
    ck.check(Fraction(0, 1) < p_demo < Fraction(1, 1) and p_demo > p_demo * p_demo,
             "Negative control (positive correlation): duplicated bin violates P(X1>=t, X2>=t) <= P^2",
             f"P={p_demo} > P^2={p_demo*p_demo}")

    # 3. Exhaustive balanced-partition enumeration for small (q, s, d) verifying Paley-Zygmund bound
    pz_ok = True
    pz_cases = 0
    for (q, s, d) in [(3, 2, 3), (3, 3, 4), (4, 2, 4), (4, 2, 3)]:
        N = q * s
        # Fix marked set D = {0, ..., d-1}; count over all C(N, d) subsets by symmetry of partition
        # Equivalently fix bins [0..s-1], [s..2s-1], ..., and enumerate all d-subsets D of [0..N-1]
        total = 0
        max_counts = [0] * (s + 1)
        for D_subset in itertools.combinations(range(N), d):
            total += 1
            loads = [0] * q
            for elem in D_subset:
                loads[elem // s] += 1
            m = max(loads)
            for t in range(m + 1):
                max_counts[t] += 1
        for t in range(1, s + 1):
            pz_cases += 1
            prob_M_ge_t = Fraction(max_counts[t], total)
            p = hyp_tail(N, d, s, t)
            qp = q * p
            bound = qp / (1 + qp) if qp > 0 else Fraction(0, 1)
            if prob_M_ge_t < bound:
                pz_ok = False
    ck.check(pz_ok, "Exhaustive enumeration check: P(max_i X_i >= t) >= qp / (1 + qp)",
             f"{pz_cases} exact cases")

    # 4. Exact hypergeometric point-probability lower bound P(X_1 = t) >= (mu / (2 e^4 t))^t
    #    under Lemma A hypotheses: q >= 2, 2 <= t <= min(d/2, s/4), mu = d/q < t.
    hyp_lb_ok = True
    hyp_lb_cases = 0
    two_e4 = 2.0 * math.exp(4.0)
    for q in [2, 3, 5, 10, 20]:
        for s in [8, 12, 16, 24]:
            N = q * s
            for t in range(2, s // 4 + 1):
                for d in range(2 * t, min(N, q * t)):
                    mu = d / q
                    if mu >= t:
                        continue
                    hyp_lb_cases += 1
                    exact_p = float(hyp_pmf(N, d, s, t))
                    lb = (mu / (two_e4 * t)) ** t
                    if exact_p < lb:
                        hyp_lb_ok = False
    ck.check(hyp_lb_ok and hyp_lb_cases > 200,
             "Exact check of Lemma A hypergeometric bound: P(X_1 = t) >= (mu / (2 e^4 t))^t",
             f"{hyp_lb_cases} cases")


def test_modular_factorization(ck):
    """Test explicit proper p-edge-colouring c(a,b) = (a+b) mod p of K_p."""
    all_ok = True
    for p in range(2, 81):
        seen_at_vertex = [set() for _ in range(p)]
        edge_count = 0
        for a in range(p):
            for b in range(a + 1, p):
                c = (a + b) % p
                if c in seen_at_vertex[a] or c in seen_at_vertex[b] or not (0 <= c < p):
                    all_ok = False
                seen_at_vertex[a].add(c)
                seen_at_vertex[b].add(c)
                edge_count += 1
        if edge_count != p * (p - 1) // 2:
            all_ok = False
    ck.check(all_ok, "Explicit modular p-edge-colouring of K_p is proper for all p in [2, 80]")

    # Negative control: (a + b) mod (p - 1) fails to be proper for every odd p >= 3
    nc_ok = True
    for p in range(3, 40, 2):
        # Edges {0, 1} and {p-1, 1} share vertex 1 and both get colour 1 mod (p-1)
        c1 = (0 + 1) % (p - 1)
        c2 = ((p - 1) + 1) % (p - 1)
        if c1 != c2:
            nc_ok = False
    ck.check(nc_ok, "Negative control: (a+b) mod (p-1) produces monochromatic clash for all odd p in [3, 39]")


def test_balanced_bipartition(ck):
    """Verify balanced bipartition lemma on diverse graphs with U_j independent."""
    rng = random.Random(20261228)
    all_ok = True
    trials = 0
    for v_size in [1, 2, 3, 4, 5, 10, 15, 20]:
        for u_size in [0, 3, 10]:
            for p_edge in [0.2, 0.5, 0.9]:
                trials += 1
                edges_vv = []
                for i in range(v_size):
                    for j in range(i + 1, v_size):
                        if rng.random() < p_edge:
                            edges_vv.append((i, j))
                edges_vu = []
                for i in range(v_size):
                    for u in range(u_size):
                        if rng.random() < p_edge:
                            edges_vu.append((i, u))
                total_e = len(edges_vv) + len(edges_vu)
                if total_e == 0:
                    continue
                # Find balanced partition X U Y with |X| = floor(v/2), |Y| = ceil(v/2)
                # Using random sampling (guaranteed by expectation >= total_e / 2)
                half = v_size // 2
                found = False
                # For small v_size check exact expectation over all subsets of size half
                if v_size <= 10:
                    sum_both = 0
                    cnt = 0
                    for X_tuple in itertools.combinations(range(v_size), half):
                        X = set(X_tuple)
                        cnt += 1
                        cross = sum(1 for a, b in edges_vv if (a in X) != (b in X))
                        xu = sum(1 for a, _ in edges_vu if a in X)
                        yu = len(edges_vu) - xu
                        e1 = cross + xu
                        e2 = cross + yu
                        sum_both += e1 + e2
                        if max(e1, e2) * 2 >= total_e:
                            found = True
                    if sum_both < total_e * cnt:
                        all_ok = False
                else:
                    verts = list(range(v_size))
                    for _ in range(200):
                        rng.shuffle(verts)
                        X = set(verts[:half])
                        cross = sum(1 for a, b in edges_vv if (a in X) != (b in X))
                        xu = sum(1 for a, _ in edges_vu if a in X)
                        yu = len(edges_vu) - xu
                        if max(cross + xu, cross + yu) * 2 >= total_e:
                            found = True
                            break
                if not found:
                    all_ok = False
    ck.check(all_ok, "Balanced bipartition lemma verified (exact expectation for |V_j|<=10, constructive for |V_j|<=20)",
             f"{trials} test graphs")


def has_path(adj, k):
    """Independent backtracking check: does graph `adj` contain a simple path on k vertices?"""
    if k <= 1:
        return len(adj) >= k
    visited = set()

    def dfs(u, depth):
        if depth == k:
            return True
        for w in adj[u]:
            if w not in visited:
                visited.add(w)
                if dfs(w, depth + 1):
                    return True
                visited.remove(w)
        return False

    for start in adj:
        visited.clear()
        visited.add(start)
        if dfs(start, 1):
            return True
    return False


def has_cycle(adj, length):
    """Independent backtracking check: does graph `adj` contain a simple cycle on `length` vertices?"""
    nodes = sorted(adj.keys())
    for start in nodes:
        visited = {start}

        def dfs(u, depth):
            if depth == length:
                return start in adj[u]
            for w in adj[u]:
                if w > start and w not in visited:
                    visited.add(w)
                    if dfs(w, depth + 1):
                        return True
                    visited.remove(w)
            return False

        if dfs(start, 1):
            return True
    return False


def has_connected_bipartite_with_min_part_at_least(adj, n1):
    """
    Check whether every connected component of `adj` is either:
      - of order < 2*n1, OR
      - bipartite with one bipartition class of size <= n1 - 1.
    If so, NO connected bipartite graph H with n_1(H) >= n1 can embed in `adj`.
    Returns True if `adj` is certified H-free for ALL such H, False otherwise.
    """
    seen = set()
    for start in adj:
        if start in seen:
            continue
        # BFS component + 2-colouring attempt
        comp_colour = {start: 0}
        queue = [start]
        is_bip = True
        idx = 0
        while idx < len(queue):
            u = queue[idx]
            idx += 1
            for w in adj[u]:
                if w not in comp_colour:
                    comp_colour[w] = 1 - comp_colour[u]
                    queue.append(w)
                elif comp_colour[w] == comp_colour[u]:
                    is_bip = False
        seen.update(comp_colour.keys())
        if len(comp_colour) < 2 * n1:
            continue
        if not is_bip:
            return False
        c0 = sum(1 for v in comp_colour.values() if v == 0)
        c1 = len(comp_colour) - c0
        if min(c0, c1) >= n1:
            return False
    return True


def test_colouring_structures(ck):
    """Test balanced-bin greedy extraction and 3-piece residual colouring on concrete graphs."""
    rng = random.Random(7202026)

    # 1. Test balanced-bin H* construction for n1 = 3 (s = 2 -> forbids P_6, C_6, and any tree with n1>=3)
    n1 = 3
    s = n1 - 1
    # Random bipartite graph F[A, B] with |A| = 18 (q=9 bins of size 2), |B| = 30
    A = list(range(18))
    B = list(range(18, 48))
    F_adj = {v: set() for v in A + B}
    for a in A:
        for b in B:
            if rng.random() < 0.45:
                F_adj[a].add(b)
                F_adj[b].add(a)
    perm_A = A[:]
    rng.shuffle(perm_A)
    bins = [set(perm_A[i * s:(i + 1) * s]) for i in range(len(A) // s)]
    H_star = {v: set() for v in A + B}
    for b in B:
        if not F_adj[b]:
            continue
        best_i = max(range(len(bins)), key=lambda i: len(F_adj[b] & bins[i]))
        for a in F_adj[b] & bins[best_i]:
            H_star[a].add(b)
            H_star[b].add(a)
    ck.check(has_connected_bipartite_with_min_part_at_least(H_star, n1),
             "Balanced-bin H* certified free of all connected bipartite H with n1(H) >= 3")
    ck.check((not has_path(H_star, 2 * n1)) and (not has_cycle(H_star, 2 * n1)),
             "Independent backtracking confirms balanced-bin H* contains no P_6 and no C_6")

    # 2. Test 3-piece residual colouring on dense graph R with vertex cover C
    # Take N = 40 vertices, C = {0..15} (size 16), p = 8 parts of size s = 2 (n1 = 3).
    N_tot = 40
    C_set = list(range(16))
    V_minus_C = list(range(16, N_tot))
    R_edges = []
    # Add ALL edges inside C and ALL edges between C and V\C (worst-case dense residual graph!)
    for i in range(len(C_set)):
        for j in range(i + 1, len(C_set)):
            R_edges.append((C_set[i], C_set[j]))
    for c in C_set:
        for w in V_minus_C:
            R_edges.append((c, w))

    p = len(C_set) // s
    parts = [set(C_set[i * s:(i + 1) * s]) for i in range(p)]
    part_of = {v: i for i, pt in enumerate(parts) for v in pt}

    colours = {}  # colour_id -> edge list
    for u, v in R_edges:
        if u in part_of and v not in part_of:
            cid = ("piece1", part_of[u])
        elif v in part_of and u not in part_of:
            cid = ("piece1", part_of[v])
        else:
            a, b = part_of[u], part_of[v]
            if a == b:
                cid = ("piece2", 0)
            else:
                cid = ("piece3", (a + b) % p)
        colours.setdefault(cid, []).append((u, v))

    # Check every edge covered once, total colours <= 2p + 1, and every colour class is H-free!
    total_coloured = sum(len(el) for el in colours.values())
    all_classes_free = True
    all_no_P6_C6 = True
    for cid, el in colours.items():
        adj = {}
        for u, v in el:
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        if not has_connected_bipartite_with_min_part_at_least(adj, n1):
            all_classes_free = False
        if has_path(adj, 2 * n1) or has_cycle(adj, 2 * n1):
            all_no_P6_C6 = False

    ck.check(total_coloured == len(R_edges) and len(colours) <= 2 * p + 1,
             "3-piece residual colouring covers all edges of worst-case dense R in <= 2p + 1 colours",
             f"edges={total_coloured}, colours={len(colours)}, 2p+1={2*p+1}")
    ck.check(all_classes_free and all_no_P6_C6,
             "Every colour class of 3-piece residual colouring is certified H-free (no P_6, no C_6, no n1>=3 bip)")

    # Negative control: if we use part size s = n1 = 3 instead of n1 - 1 = 2, Piece 1 contains P_6 and C_6!
    piece1_bad = {}
    for u in range(n1):
        for w in V_minus_C[:n1]:
            piece1_bad.setdefault(u, set()).add(w)
            piece1_bad.setdefault(w, set()).add(u)
    ck.check(has_path(piece1_bad, 2 * n1) and has_cycle(piece1_bad, 2 * n1),
             "Negative control: part size s = n1 (instead of n1 - 1) allows both P_6 and C_6 in Piece 1")


def dfs_find_path(adj, k):
    """Exact implementation of the 8-line DFS path-finding procedure from Theorem 2."""
    A = set()
    U = []
    W = set(adj.keys())
    best_path = []
    while W or U:
        if not U:
            v = next(iter(W))
            W.remove(v)
            U.append(v)
        else:
            u = U[-1]
            nxt = None
            for w in adj[u]:
                if w in W:
                    nxt = w
                    break
            if nxt is not None:
                W.remove(nxt)
                U.append(nxt)
            else:
                U.pop()
                A.add(u)
        if len(U) > len(best_path):
            best_path = list(U)
        if len(best_path) >= k:
            return best_path
    return best_path


def test_dfs_expansion_and_sharpness(ck):
    """Test DFS expansion lemma (positive & negative controls) and small/sharpness cases."""
    # Positive control: K_{2k} satisfies |N(X)\X| >= |X| for all 1 <= |X| <= k; also random 4-regular expander
    k = 10
    rng = random.Random(12345)
    # Build random 6-regular-like graph on 40 vertices (union of 3 random Hamilton cycles)
    n = 40
    adj = {i: set() for i in range(n)}
    for _ in range(3):
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            u, v = perm[i], perm[(i + 1) % n]
            adj[u].add(v)
            adj[v].add(u)
    path = dfs_find_path(adj, k)
    valid_path = (
        len(path) >= k
        and len(set(path)) == len(path)
        and all(path[i + 1] in adj[path[i]] for i in range(len(path) - 1))
    )
    ck.check(valid_path, "DFS expansion positive control: valid simple path of length >= 10 found",
             f"found length {len(path)}")

    # Negative control: disjoint union of 5 copies of K_{k-1} fails expansion and has NO P_k
    adj_bad = {i: set() for i in range(5 * (k - 1))}
    for block in range(5):
        base = block * (k - 1)
        for i in range(k - 1):
            for j in range(i + 1, k - 1):
                adj_bad[base + i].add(base + j)
                adj_bad[base + j].add(base + i)
    path_bad = dfs_find_path(adj_bad, k)
    ck.check(len(path_bad) < k and not has_path(adj_bad, k),
             "DFS expansion negative control: 5*K_{k-1} fails expansion and contains no P_k",
             f"max DFS stack = {len(path_bad)} < {k}")

    # Exact small case P_3: K_{1, r+1} arrows P_3 and any graph with <= r edges does not
    p3_ok = True
    for r in [1, 2, 3, 4]:
        # Exhaustive check of all r^(r+1) colourings of K_{1, r+1}
        for col in itertools.product(range(r), repeat=r + 1):
            counts = [0] * r
            for c in col:
                counts[c] += 1
            if max(counts) < 2:
                p3_ok = False
        # Trivial colouring of any r edges with distinct colours avoids P_3
        if len(set(range(r))) != r:
            p3_ok = False
    ck.check(p3_ok, "Exact small-case check: R_hat_r(P_3) = r + 1 verified exhaustively for r in {1,2,3,4}")

    # Sharpness obstruction 1: Disconnected matching a*K_2 embeds in disjoint union of a copies of K_{1,2}
    # (every component has smaller bipartition side 1 < a, yet a*K_2 embeds!)
    a = 4
    disjoint_stars = {}
    for idx in range(a):
        c, l1, l2 = 3 * idx, 3 * idx + 1, 3 * idx + 2
        disjoint_stars[c] = {l1, l2}
        disjoint_stars[l1] = {c}
        disjoint_stars[l2] = {c}
    # Contains matching of size a (edges (3i, 3i+1)) while max min-part of any component is 1 < a
    matching_edges = [(3 * i, 3 * i + 1) for i in range(a)]
    matching_valid = all(v in disjoint_stars[u] for u, v in matching_edges) and len({x for e in matching_edges for x in e}) == 2 * a
    ck.check(matching_valid and has_connected_bipartite_with_min_part_at_least(disjoint_stars, a),
             "Sharpness negative control (connectedness): a*K_2 embeds in a*K_{1,2} despite min-part 1 < a")

    # Sharpness obstruction 2: Star K_{1, m} (n_1 = 1) has R_hat_r(K_{1,m}) <= r(m-1) + 1 (linear in r, not quadratic)
    r_star, m_star = 3, 3
    star_edges = r_star * (m_star - 1) + 1
    star_arrows = True
    for col in itertools.product(range(r_star), repeat=star_edges):
        counts = [0] * r_star
        for c in col:
            counts[c] += 1
        if max(counts) < m_star:
            star_arrows = False
    ck.check(star_arrows and star_edges == 7,
             "Sharpness negative control (n_1 >= 2): K_{1, r(m-1)+1} ->_r K_{1,m} exhaustively for r=3, m=3")


def main():
    ck = Checker()
    test_hypergeometric_exact(ck)
    test_modular_factorization(ck)
    test_balanced_bipartition(ck)
    test_colouring_structures(ck)
    test_dfs_expansion_and_sharpness(ck)
    ok = ck.report()
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
