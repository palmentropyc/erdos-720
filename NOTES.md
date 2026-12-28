# Research Notes and Prior-Art Log for Erdős Problem #720

## 1. Initial Problem Triage (BRIEF.md Section 1)

- `python3 ops/mm.py 720`:
  `720 | open for partials | counted partials: 1 | set aside: 0`
- `python3 ops/status.py 720`:
  `720 | status: solved | claim: answered | updated 2026-10-08 | claims 2: 1983_03_01_beck, 1995_09_01_haxell_kohayakawa_luczak`
- `COUNTED.md` entry for 720:
  `720: xncb9g (2026-12-27, VERIFIED)`
- `python3 -I ops/rev.py xncb9g`:
  ToskElCalcetin proved new lower bounds (in Lean) for the **ordered** size-Ramsey number $\tilde{r}(P_r, P_s)$ of two monotone increasing paths (Balogh–Clemen–Heath–Lavrov, arXiv:1810.08325). Completely disjoint from our unordered multicolour results.
- `erdosproblemaday.com/problem/720` and `erdosproblemaday.com/report/720`:
  Problem page confirms status PROVED LEAN (Beck 1983 for paths, Haxell–Kohayakawa–Łuczak 1995 for cycles; Lean proof in `plby/lean-proofs`). Report page returned `Not found`.
- `FormalConjectures/ErdosProblems/720.lean`:
  Formalizes three parts: (i) $\neg (\widehat{R}(P_{n+1})/n \to \infty)$, (ii) $\widehat{R}(P_{n+1})/n^2 \to 0$, (iii) $\widehat{R}(C_n)/n^2 \to 0$, plus Beck's linear bound variant.
- `python3 ops/ghtree.py 720`:
  Hits in `grandchallenge/MATH-PROGRAMME` (`0720.md`: editorial summary of Beck + HKL), `rjwalters/lean-genius` (`Erdos720Problem.lean`), `plby/lean-proofs` (25 files formalizing Beck + HKL two-colour linear bounds).
- `python3 -I ops/hexagrep.py 'size.?[rR]amsey' '\b720\b'`:
  `matches 0`.
- `grep -iE '720|size ramsey' ops/nistal.txt`:
  No matches.
- `python3 -I ops/ztitle.py 720`:
  123 hits checked; top non-math hits (`SKOPION Verdict`, `DD1-720-1.eaf`), no relevant math results on #720.
- `python3 -I ops/prior.py 'Erdős Problem 720' 'size Ramsey number paths cycles'`:
  Surfaced `arXiv:2608.30481` (L. Wang & X. Wang, *The Multicolour Size–Ramsey Number of an Even Cycle*, Aug/Nov 2026), `arXiv:1310.7208`, `arXiv:1901.03671`.
- `sh ops/ghprior.sh 720`:
  Repos: `vibemathing/problem-erdosproblems-720` (empty `results.jsonl`, only harness files), `plby/lean-proofs` (two-colour Lean formalization).

## 2. Papers Opened and Checked (via `ops/axget.py`)

- `arXiv:2511.16656v2` (Beke, Li, Sahasrabudhe, *The multicolour size Ramsey number of a path*, Apr 2026):
  Proves $\widehat{R}_r(P_k) = \Theta(r^2 (\log r) k)$ for $r \ge 2$ and **$k \ge 200 \log r$**. Uses independent bin assignment and Chernoff bound $\mathbb{P}(|A_i| \ge k/2 - 1) \le \exp(-k/30)$, which fundamentally requires $k = \Omega(\log r)$. Does not address $k < 200 \log r$, general bipartite graphs, or trees.
- `arXiv:2608.30481v2` (L. Wang & X. Wang, *The Multicolour Size–Ramsey Number of an Even Cycle*, Nov 2026):
  Proves $\widehat{R}_k(C_n) = \Theta(k^2 (\log k) n)$ for even $n \ge 200 \log k$ (relying on Beke–Li–Sahasrabudhe for the lower bound).
- `arXiv:2612.26211v1` (X. Wang & G. Yu, *The Multicolour Induced Size–Ramsey Numbers of Paths and Even Cycles*, Dec 2026):
  Proves $\widehat{R}_{\mathrm{ind}, k}(P_n), \widehat{R}_{\mathrm{ind}, k}(C_{2n}) = \Theta\big(\frac{k^2 (\log k)^2}{\log \log k}\big) n$ for sufficiently large $n$.
- `arXiv:2404.05856v3` (L. DeBiasio, *A note on the multicolor size-Ramsey numbers of connected graphs*, Apr 2026):
  Proves $\widehat{R}_r(H) = \Omega(r^2 e(H))$ for all connected non-star $H$, $\widehat{R}_r(T) = \Omega(r^2 \beta(T))$ for non-star trees $T$, and $\widehat{R}_r(T) = \Theta(r^2 \beta(T))$ for $\alpha$-full trees (including double stars $S_{m, m}$). In Section 6 (*Note added in paper*, Apr 2026), explicitly observes that Beke–Li–Sahasrabudhe's $\log r$ improvement is only known for paths, asks whether it extends to bounded-degree trees, and asks what properties of a tree $T$ beyond $\beta(T)$ influence $\widehat{R}_r(T)$.
- `arXiv:2612.15401` (abs, Campos et al., *Size-Ramsey for bounded-degree graphs via containers*, Dec 2026):
  Upper bounds $\widehat{r}_t(H) \le n^{2 - 2/\Delta + O(\Delta^{-2})}$ for general $\Delta \ge 3$ graphs. Unrelated to our lower bounds.
- `arXiv:2602.21453` (abs, Javadi et al., *The Multicolor Size-Ramsey Number of Bipartite Long Subdivisions*, Feb 2026):
  Upper bound $r^{400 D \log D} n$ for bipartite long subdivisions. Unrelated to our lower bounds.

## 3. Repeat Prior-Art Searches for Exact Results (BRIEF.md Section 4)

All queries executed after theorems were proved:
- `python3 -I ops/prior.py 'multicolour size Ramsey' 'size-Ramsey bounded degree trees' 'DeBiasio size-Ramsey' 'Beke Sahasrabudhe'`:
  DataCite returned `2511.16656`, `2608.30481`, `2612.26211`, `1806.08885`, `2406.04260`, etc. (OpenAlex hit HTTP 429 rate limit.) No paper proves $\widehat{R}_r(P_k) = \Theta(r^2 k \min(k, \log r))$ for $k < 200 \log r$, nor $\widehat{R}_r(H) = \Omega(r^2 n_1(H) \min(n_1(H), \log r))$ for connected bipartite $H$, nor answers DeBiasio's April 2026 bounded-degree tree question.
- `python3 -I ops/dcs.py 'descriptions.description:"size-Ramsey"' 'descriptions.description:"size Ramsey"' 'creators.name:Beke' 'creators.name:DeBiasio' 'creators.name:Sahasrabudhe'`:
  Checked all 2024–2026 combinatorics records; surfaced `2612.15401` and `2602.21453` (both checked above), plus unrelated star-forest / Erdős #560 / #561 Zenodo notes.
- `python3 -I ops/dcs.py 'descriptions.description:"multicolour size Ramsey"' 'descriptions.description:"multicolor size-Ramsey"' 'descriptions.description:"size-Ramsey" AND descriptions.description:"bipartite"' 'descriptions.description:"size-Ramsey" AND descriptions.description:"trees"'`:
  0, 0, 8, 5 hits respectively; all 2024–2026 hits checked (`2404.05856`, `2406.04260`, `2602.21453`, `2404.04432`, `2410.18223`, `zenodo.24701790`). No overlap.
- `sh ops/ghname.sh 'size ramsey' 'Beke Sahasrabudhe' 'DeBiasio ramsey' 'size ramsey path' 'size ramsey tree' 'size ramsey bipartite'`:
  Checked `roiterst/Size-Ramsey-Number-of-a-Path` (empty repository, HTTP 404 on contents), `skj-pixel/jsp-588-size-ramsey` (two-colour Lean formalization), `gdahia/BddDegreeSizeRamseyViaContainers` (Campos et al. containers). No overlap.
- `sh ops/ghname.sh 'Beke Li' 'DeBiasio tree' 'multicolor size ramsey' 'multicolour size ramsey' 'vertex cover ramsey' 'bipartite ramsey path'`:
  0 relevant math hits for all queries except `schudriche1/Bipartite-size-and-online-Ramsey-numbers-of-some-cycles-and-paths` (2021 MS thesis, two-colour).
- `gh api` branch checks on `vibemathing/problem-erdosproblems-720`, `roiterst/Size-Ramsey-Number-of-a-Path`, `skj-pixel/jsp-588-size-ramsey`, `gdahia/BddDegreeSizeRamseyViaContainers`:
  All have only `main` (or empty).
- `gh api -X GET search/issues` queries:
  - `'size ramsey path'`: returned `We-Solve/research#1265` (inspected: literature report summarizing known fixed-$q$ asymptotics, explicitly states "No new mathematics"), plus unrelated formalization PRs.
  - `'Beke Sahasrabudhe'`: only `We-Solve/research#1265`.
  - `'DeBiasio ramsey'`: `We-Solve/research#1265` and unrelated fan Ramsey PRs.
  - `'bipartite size ramsey'` and `'bounded degree tree ramsey'`: no matching results.
  - `'repo:1337isnot1337/solved-conjectures 720'`, `'... size ramsey'`, `'... DeBiasio'`, `'... Beke'`: no overlap (DeBiasio hit is `#3185` on cocktail party covers; Beke hit is `#44` on Merino–Welsh).
- Web searches (`search_web`) for 2024–2026 arXiv papers citing `2511.16656`, `2404.05856`, short-path multicolour size-Ramsey numbers, and bounded-degree tree lower bounds: confirmed no prior publication of our results.

## 4. Subtleties Caught and Resolved During Proof Development

1. **Initial peeling threshold mismatch ($i = 0$):** Peeling vertices of fixed degree $> \beta_0 r L$ leaves $e(G_0) = c_0^{\mathrm{eff}} r^2 L n_1 < c_0 r^2 L n_1$, which might violate $\Delta(G_0) \le \beta_0 (c_0^{\mathrm{eff}}/c_0)^\alpha r L$. Resolved cleanly by using the dynamic degree threshold $\beta_0 (e(F_{-1,j}) / (c_0 r^2 L n_1))^\alpha r L$ right from the start ($V_{-1}$), which also makes the integral bound on $|V_{-1}| + \sum |V_i|$ telescope in a single line.
2. **Connectedness necessity:** Tested disconnected matching $H = a K_2$ ($\tau = a$, yet $\widehat{R}_r(a K_2) = r(a-1) + 1$). Confirmed why connectedness of $H$ is essential: $H_i$ is a vertex-disjoint union of small-part bipartite components, so a disconnected graph can spread across components while a connected graph must lie in one component.
3. **Upgrading $\tau(H)$ to $n_1(H)$ via 3-piece residual colouring:** Standard vertex-cover colouring of $R$ only forbids graphs with $\tau(H) > s$. Splitting $E(R)$ into $R[C, V\setminus C]$, $\bigcup R[C_a]$, and $R[C_a, C_b]$ coloured by the explicit modular proper $p$-edge-colouring $c(a,b) = (a+b) \bmod p$ of $K_p$ upgrades the parameter from $\tau(H)$ to $n_1(H)$ (e.g., for balanced caterpillars, $n_1 = n/2 \gg \tau = n/\Delta$), while costing only $2p + 1$ colours instead of $p$.
4. **Off-by-one in round count $t$:** When $e(G_t) = 0$, $\beta_t = 0$ is allowed; only $\beta_{t-1} > 0$ holds, giving $t \le \lfloor r/8 \rfloor + 1$ (not $t \le r/8$).
5. **Exact path factor at $k = 5$:** At $k = 5$, $n_1(P_5) = 2 = \frac{2}{5} k$, so $n_1 \min(n_1, \log r) / (k \min(k, \log r)) = \frac{4}{25} = 0.16 < \frac{1}{4}$. Fixed Theorem 2's constant to $\frac{4 c_1}{25}$ and added a check + negative control in `verify_analytic.py`.
6. **Small-$r$ regime ($2 \le r < R_0 = 10^{55}$):** Since $R_0 \log R_0 < 1.27 \times 10^{57} < 4.5 \times 10^{62} = 1/c_0$, the trivial edge-count lower bound $\widehat{R}_r(H) > r n_1(H)$ (and $> r \tau(H)$ for Corollary 3(3), using $e(H) \ge \tau(H) + 1$ for every connected graph with $\tau(H) \ge 2$) already yields the exact same explicit constant $c_1 = c_0 = 10^{-60}/450$ for all $2 \le r < R_0$.
7. **Uniform upper bound constant at $r = 2, k = 4$:** Using $A = 112, B = 1, M = 10$ gives $N \ge 896$, $(1 - 1/N) \frac{3}{8} A > 41.9 > 4 M$, $\rho(2) < 0.037$, and $e(G) \le 7840 r^2 (\log r) k$ uniformly for ALL $r \ge 2, k \ge \log r$, matching the elementary $K_{2r(k-2)+2}$ bound ($< 2 r^2 k^2$) for $4 \le k < \log r$.

## 5. Remaining Doubts / Open Directions

- **Weakest point (explicit constant size):** The explicit lower-bound constant $c_1 = 10^{-60}/450$ and threshold $R_0 = 10^{55}$ are deliberately loose to make every analytic inequality trivial to verify by hand; tighter optimization of $\lambda_0$ and exponents would improve the constant substantially without changing the proof idea or asymptotic order.
- **Dependence on $\Delta$ for unbalanced trees:** Corollary 3(1) gives $\widehat{R}_r(T) = \Omega(r^2 \frac{n}{\Delta+1} \min(\frac{n}{\Delta+1}, \log r))$, which is tight in $(r, n)$ for fixed $\Delta$ (and independent of $\Delta$ for balanced trees) but loses a factor of $\Delta$ for highly unbalanced trees; DeBiasio's Appendix question on the exact dependence on $\Delta$ in both upper and lower bounds remains open.
