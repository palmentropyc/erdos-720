# Erdős Problem #720 — Multicolour Size-Ramsey Numbers of Connected Bipartite Graphs and Paths

This folder contains a self-contained proof and independent computational verification for a partial result associated with Erdős Problem #720 (whose printed two-colour questions were already answered by Beck 1983 for paths and Haxell–Kohayakawa–Łuczak 1995 for cycles).

## Main results (`PROOF.md`)
- **Theorem 1:** For every $r \ge 2$ and every connected bipartite graph $H$ with smaller bipartition class $n_1(H) \ge 2$, $\widehat{R}_r(H) > c_1 r^2 n_1(H) \min(n_1(H), \log r)$ with $c_1 = 10^{-60}/450$.
- **Theorem 2:** For every $r \ge 2$, $\widehat{R}_r(P_2) = 1$, $\widehat{R}_r(P_3) = r + 1$, and for **all** $r \ge 2$ and **all** $k \ge 4$, $\widehat{R}_r(P_k) = \Theta\big(r^2 k \min(k, \log r)\big)$ with explicit uniform constants, resolving the short-path regime $4 \le k < 200 \log r$ left open by Beke, Li, and Sahasrabudhe (arXiv:2511.16656).
- **Corollary 3:** Resolves DeBiasio's April 2026 question (arXiv:2404.05856v3, Section 6) for bounded-degree trees by proving $\widehat{R}_r(T) = \Omega_\Delta(r^2 (\log r) n)$ for non-star trees with maximum degree $\Delta$ and $n \ge (\Delta + 1) \log r$, plus general even-cycle and vertex-cover lower bounds.

## Files and verification
- `PROOF.md`: complete hand-written proof; `body.md`: submission summary (< 6000 chars); `NOTES.md`: prior-art search log and development notes.
- `verify_analytic.py` & `verify_combinatorial.py`: two independent Python verification scripts (exact rational arithmetic, 80-digit `Decimal` checks, exhaustive small-case enumeration, graph algorithms, and 11 negative controls).
- Reproduce all checks in ~1.1 s with `./run_all.sh` (writes outputs to `logs/`).

## Use of AI
This note, its proofs, and its verification scripts were written by **Google Gemini in Antigravity** at Daniel Seijo's request, and checked with two independent Python verification scripts. It has **not** been reviewed by a human mathematician.
