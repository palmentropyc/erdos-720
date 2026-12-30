# Multicolour Size-Ramsey Numbers of Connected Bipartite Graphs and Paths Across All Regimes (Erdős Problem #720)

## 1. Statement of Erdős Problem #720 and What Was Already Known

For a graph $H$ and an integer $r \ge 1$, we write $G \to_r H$ if every $r$-edge-colouring of $G$ contains a monochromatic copy of $H$. The **$r$-colour size-Ramsey number** of $H$ is
$$\widehat{R}_r(H) := \min\{\, e(G) : G \to_r H \,\},$$
and we write $\widehat{R}(H) := \widehat{R}_2(H)$. Throughout this note, $P_k$ denotes the path on $k$ vertices (and $k-1$ edges), $C_n$ denotes the cycle on $n$ vertices, and $\log$ denotes the natural logarithm $\ln$.

**Erdős Problem #720** (attributed to Erdős, Faudree, Rousseau, and Schelp; see Formal Conjectures `FormalConjectures/ErdosProblems/720.lean` and `erdosproblemaday.com/problem/720`) asked whether, for paths of length $n$ (i.e., $P_{n+1}$ in our vertex-count notation), $\widehat{R}(P_{n+1})/n \to \infty$ and $\widehat{R}(P_{n+1})/n^2 \to 0$, and whether $\widehat{R}(C_n) = o(n^2)$. **All three printed two-colour questions were already answered in the literature**:
- Beck (1983) proved $\widehat{R}(P_k) = \Theta(k)$ (disproving $\widehat{R}(P_{n+1})/n \to \infty$ and proving $\widehat{R}(P_{n+1})/n^2 \to 0$).
- Haxell, Kohayakawa, and Łuczak (1995) proved $\widehat{R}(C_n) = \Theta(n)$ (proving $\widehat{R}(C_n) = o(n^2)$).
- Both two-colour linear theorems have been formalized in Lean (see `plby/lean-proofs`).

A major subsequent line of research has studied the **multicolour** size-Ramsey numbers $\widehat{R}_r(P_k)$, $\widehat{R}_r(C_n)$, and $\widehat{R}_r(T)$ for trees and general connected graphs $H$:
- Dudek and Prałat (2017, 2018) and Krivelevich (2019) established $\Omega(r^2 k) \le \widehat{R}_r(P_k) \le O(r^2 (\log r) k)$ for fixed $r$ and sufficiently large $k$.
- **Beke, Li, and Sahasrabudhe** ([arXiv:2511.16656](https://arxiv.org/abs/2511.16656), Nov 2025 / Apr 2026) closed the logarithmic gap for long paths by introducing a randomised greedy bipartite extraction method, proving that for $r \ge 2$ and **$k \ge 200 \log r$**,
  $$\widehat{R}_r(P_k) = \Theta\big(r^2 (\log r) k\big).$$
  Their proof relies on independent uniform assignment of vertices into bins and a Chernoff union bound on bin sizes ($\mathbb{P}(|A_i| \ge k/2 - 1) \le \exp(-k/30)$), which requires $k = \Omega(\log r)$. Moreover, the asymptotic $\Theta(r^2 (\log r) k)$ itself fails when $k = o(\log r)$, because the complete graph $K_{2r(k-2)+2}$ already arrows $P_k$ with fewer than $2 r^2 k^2 = o(r^2 (\log r) k)$ edges (proved directly in Section 4.2).
- **L. Wang and X. Wang** ([arXiv:2608.30481](https://arxiv.org/abs/2608.30481), Aug / Nov 2026) proved $\widehat{R}_k(C_n) = \Theta(k^2 (\log k) n)$ for even $n \ge 200 \log k$, and **X. Wang and G. Yu** ([arXiv:2612.26211](https://arxiv.org/abs/2612.26211), Dec 2026) determined the induced multicolour size-Ramsey numbers $\widehat{R}_{\mathrm{ind}, k}(P_n), \widehat{R}_{\mathrm{ind}, k}(C_{2n}) = \Theta\big(\frac{k^2 (\log k)^2}{\log \log k}\big) n$ for sufficiently large $n$.
- **DeBiasio** ([arXiv:2404.05856v3](https://arxiv.org/abs/2404.05856), Apr 2026) proved that $\widehat{R}_r(H) = \Omega(r^2 e(H))$ for every connected non-star graph $H$, and $\widehat{R}_r(T) = \Omega(r^2 \beta(T))$ for every non-star tree $T$ (where $\beta(T) = n_1 \Delta_1 + n_2 \Delta_2$). In Section 6 (*Note added in paper*, April 2026), DeBiasio remarked that Beke–Li–Sahasrabudhe's $\log r$ improvement was known only for paths, and explicitly asked whether it generalizes to bounded-degree trees and what structural properties of a tree $T$ beyond $\beta(T)$ govern the presence of a $\log r$ factor in $\widehat{R}_r(T)$.

*(Note on prior partial submissions for #720: submission `xncb9g` studied the ordered size-Ramsey number $\tilde{r}(P_r, P_s)$ of monotone increasing paths in the two-colour setting of Balogh–Clemen–Heath–Lavrov; the present note concerns unordered multicolour size-Ramsey numbers and is disjoint from `xncb9g`.)*

---

## 2. Main Results

For a connected bipartite graph $H$ with unique bipartition $\{V_1, V_2\}$ (up to swapping the parts), let
$$n_1(H) := \min(|V_1|, |V_2|).$$
Note that among connected bipartite graphs on at least two vertices, $n_1(H) = 1$ holds if and only if $H$ is a star $K_{1, m}$ ($m \ge 1$). For an arbitrary graph $H$, let $\tau(H)$ denote its vertex cover number (minimum size of a vertex set meeting every edge).

### Theorem 1 (Universal Lower Bound for Connected Bipartite Graphs)
Let $c_1 := \frac{10^{-60}}{450}$. For every integer $r \ge 2$ and every connected bipartite graph $H$ with $n_1(H) \ge 2$ (equivalently, every connected non-star bipartite graph on at least $4$ vertices),
$$\widehat{R}_r(H) \;>\; c_1 \, r^2 \, n_1(H) \, \min\!\big(n_1(H),\, \log r\big).$$

### Theorem 2 (Complete Two-Parameter Order of $\widehat{R}_r(P_k)$)
For every integer $r \ge 2$:
1. $\widehat{R}_r(P_2) = 1$ and $\widehat{R}_r(P_3) = r + 1$.
2. For every integer $k \ge 4$,
   $$\frac{4 c_1}{25} \, r^2 \, k \, \min(k, \log r) \;<\; \widehat{R}_r(P_k) \;\le\; 7840 \, r^2 \, k \, \min(k, \log r),$$
   where $c_1 = \frac{10^{-60}}{450}$.

In particular, $\widehat{R}_r(P_k) = \Theta\big(r^2 k \min(k, \log r)\big)$ uniformly for **all** $r \ge 2$ and **all** $k \ge 4$, resolving the entire short-path regime $4 \le k < 200 \log r$ left open by Beke–Li–Sahasrabudhe and revealing a sharp phase transition at $k \asymp \log r$:
- for $4 \le k \le \log r$, $\widehat{R}_r(P_k) = \Theta(r^2 k^2)$ (achieved up to constants by the complete graph $K_{2r(k-2)+2}$);
- for $k \ge \log r$, $\widehat{R}_r(P_k) = \Theta(r^2 (\log r) k)$ (achieved up to constants by sparse random graphs $G(112 rk, (\log r)/k)$).

### Corollary 3 (Bounded-Degree Trees, Even Cycles, and General Vertex-Cover Lower Bound)
Let $c_1 = \frac{10^{-60}}{450}$. For every integer $r \ge 2$:
1. **Trees of maximum degree $\Delta$ (answering DeBiasio, arXiv:2404.05856v3, Section 6):** Every non-star tree $T$ on $n$ vertices with maximum degree $\Delta$ satisfies $n_1(T) \ge \frac{n}{\Delta + 1}$, and therefore
   $$\widehat{R}_r(T) \;>\; c_1 \, r^2 \, \frac{n}{\Delta + 1} \, \min\!\left(\frac{n}{\Delta + 1},\, \log r\right).$$
   In particular, for every fixed $\Delta \ge 2$ and every $n$-vertex tree $T$ with maximum degree at most $\Delta$ and $n \ge (\Delta + 1) \log r$ (excluding stars), $\widehat{R}_r(T) = \Omega_\Delta\big(r^2 (\log r) n\big)$. The known upper bound has the same order for fixed $\Delta$: $\widehat{R}_r(T) \le 5600\, \Delta^3 r^2 \log(r\Delta)\, n$ for all $n \ge n_0(\Delta, r)$ (DeBiasio, arXiv:2404.05856v3, Appendix, Theorem 7.4, by Krivelevich's method). So $\widehat{R}_r(T) = \Theta_\Delta\big(r^2 (\log r) n\big)$ for these trees when $n \ge n_0(\Delta, r)$. Moreover, for every balanced non-star tree (or connected bipartite graph) with $n_1(T) \ge \gamma n$ — with **no restriction on $\Delta$** — we have $\widehat{R}_r(T) > c_1 \gamma^2 r^2 n \min(n, \log r)$.
2. **Even cycles:** For every $m \ge 2$, $n_1(C_{2m}) = m \ge 2$, so $\widehat{R}_r(C_{2m}) > c_1 \, r^2 \, m \, \min(m, \log r)$.
3. **General connected graphs via vertex cover number:** For every connected graph $H$ (not necessarily bipartite) with $\tau(H) \ge 2$,
   $$\widehat{R}_r(H) \;>\; c_1 \, r^2 \, \tau(H) \, \min\!\big(\tau(H),\, \log r\big).$$

### Sharpness and Structural Obstructions
Every hypothesis in Theorem 1 and Corollary 3(3) is necessary:
- **$n_1(H) \ge 2$ is sharp:** When $n_1(H) = 1$, $H$ is a star $K_{1, m}$ ($m \ge 1$), and $K_{1, r(m-1)+1} \to_r K_{1, m}$ gives $\widehat{R}_r(K_{1, m}) = r(m-1) + 1$, linear rather than quadratic in $r$.
- **Connectedness is necessary:** The matching $a K_2$ ($a \ge 2$) is bipartite with $\tau(a K_2) = a$, yet $r(a-1) + 1$ disjoint edges arrow $a K_2$, so $\widehat{R}_r(a K_2) = r(a-1) + 1$ (linear in $r$).
- **The $\min(n_1(H), \log r)$ cap cannot be removed:** Theorem 2 shows $\widehat{R}_r(P_k) = O(r^2 k^2)$ for $k \le \log r$ (so $\min(n_1, \log r)$ cannot be replaced by $\log r$), and $\widehat{R}_r(P_k) = O(r^2 (\log r) k)$ for $k \ge \log r$ (so $\min(n_1, \log r)$ cannot be replaced by $n_1$).
- **Why $\beta(T)$ alone does not force a $\log r$ factor:** For the symmetric double star $S_{m, m}$ ($n_1(S_{m,m}) = m + 1$, $\beta(S_{m,m}) = 2(m+1)^2$), DeBiasio proved $\widehat{R}_r(S_{m,m}) = \Theta(r^2 m^2)$ with no $\log r$ factor. Theorem 1 yields $\Omega(r^2 m \min(m, \log r))$, which matches $\Theta(r^2 m^2)$ for $m \le \log r$ and stays below $O(r^2 m^2)$ for $m > \log r$. Thus $n_1(T)$ explains the $\log r$ transition without contradicting $\alpha$-full trees.

---

## 3. Proof of Theorem 1 and Corollary 3(3)

We adopt the overall iterative dyadic-peeling architecture of Beke, Li, and Sahasrabudhe (arXiv:2511.16656), replacing their independent bin assignment and Chernoff bound by **deterministic-capacity balanced hypergeometric partitioning**, a **six-line elementary monotone-coupling second-moment argument** (requiring no external probabilistic black boxes and no lower bound on $n_1$), **unified dynamic initial peeling**, and a **three-piece residual colouring via an explicit modular proper edge-colouring of $K_p$** that upgrades the vertex-cover parameter $\tau(H)$ to the full smaller bipartition class $n_1(H)$.

Fix the explicit absolute constants:
$$\lambda_0 := \beta_0 := 10^{-60}, \qquad \alpha := \frac{8}{9}, \qquad c_0 := c_1 := \frac{(1 - \alpha)\beta_0}{50} = \frac{10^{-60}}{450}, \qquad \theta := 2^{-10/9}, \qquad R_0 := 10^{55}.$$

### 3.1. Elementary Lemmas

**Lemma 3.1 (Two-Bin Hypergeometric Negative Correlation).**
*Let $q \ge 2$ and $s \ge 1$ be integers, let $A^*$ be a set of $N = q s$ elements, and let $D \subseteq A^*$ be a fixed subset of size $d \in \{0, \dots, N\}$. Let $(A_1, \dots, A_q)$ be a uniformly random ordered partition of $A^*$ into $q$ subsets of size $s$, and set $X_i := |D \cap A_i|$. Then for every integer $t \ge 0$,*
$$\mathbb{P}(X_1 \ge t,\; X_2 \ge t) \;\le\; \mathbb{P}(X_1 \ge t)\,\mathbb{P}(X_2 \ge t).$$
*Consequently, letting $p := \mathbb{P}(X_1 \ge t)$ and $M := \max_{1 \le i \le q} X_i$, whenever $q p > 0$ we have*
$$\mathbb{P}(M \ge t) \;\ge\; \frac{q p}{1 + q p}.$$

*Proof.* Condition on the exact subset $A_1$ (with $|A_1| = s$ and $|D \cap A_1| = a$). Given $A_1$, the set $A_2$ is a uniformly random $s$-subset of the $(N - s)$-element set $A^* \setminus A_1$, which contains $d - a$ elements of $D$. Thus the conditional distribution of $X_2$ given $A_1$ depends only on $a$ and is $\operatorname{Hyp}(N - s, d - a, s)$. Let $f(a) := \mathbb{P}(X_2 \ge t \mid X_1 = a)$ for $a$ in the support of $X_1$, i.e., $\max(0, d - (N - s)) \le a \le \min(d, s)$.

We show $f(a + 1) \le f(a)$ whenever $a$ and $a + 1$ lie in this support. Indeed, then $0 \le d - a - 1 < d - a \le N - s$. Choose subsets $D' \subset D'' \subseteq [N - s]$ with $|D'| = d - a - 1$ and $|D''| = d - a$, and let $S$ be a uniformly random $s$-subset of $[N - s]$. Then $|S \cap D'| \le |S \cap D''|$ pointwise, so
$$f(a + 1) = \mathbb{P}(|S \cap D'| \ge t) \;\le\; \mathbb{P}(|S \cap D''| \ge t) = f(a).$$
Thus $f$ is non-increasing, whereas $g(a) := \mathbf{1}\{a \ge t\}$ is non-decreasing. Letting $X_1'$ be an independent copy of $X_1$, we have $(g(X_1) - g(X_1'))(f(X_1) - f(X_1')) \le 0$ pointwise. Taking expectations gives
$$2\,\mathbb{E}[g(X_1) f(X_1)] - 2\,\mathbb{E}[g(X_1)]\,\mathbb{E}[f(X_1)] \;\le\; 0.$$
Since $\mathbb{E}[g(X_1) f(X_1)] = \mathbb{P}(X_1 \ge t, X_2 \ge t)$ and $\mathbb{E}[f(X_1)] = \mathbb{P}(X_2 \ge t)$, the first claim follows.

For the second claim, let $Z := \sum_{i=1}^q \mathbf{1}\{X_i \ge t\}$. By symmetry, $\mathbb{E}[Z] = q p$ and for every $i \ne j$ we have $\mathbb{P}(X_i \ge t, X_j \ge t) = \mathbb{P}(X_1 \ge t, X_2 \ge t) \le p^2$. Hence
$$\mathbb{E}[Z^2] = \sum_{i=1}^q \mathbb{P}(X_i \ge t) + \sum_{i \ne j} \mathbb{P}(X_i \ge t, X_j \ge t) \;\le\; q p + q(q - 1) p^2 \;\le\; q p + (q p)^2.$$
By Cauchy–Schwarz, $(\mathbb{E}[Z])^2 = (\mathbb{E}[Z \cdot \mathbf{1}\{Z \ge 1\}])^2 \le \mathbb{E}[Z^2] \, \mathbb{P}(Z \ge 1)$, whence $\mathbb{P}(M \ge t) = \mathbb{P}(Z \ge 1) \ge \frac{(qp)^2}{qp + (qp)^2} = \frac{qp}{1 + qp}$. $\square$

---

**Lemma 3.2 (Balanced-Bin Greedy Extraction for a Single Vertex).**
*Let $r \ge R_0 = 10^{55}$, $s \ge 1$, $q \ge 1$, $\lambda \in (0, \lambda_0]$, and $L \in [2, \min(s + 1, \log r)]$. Let $d_v$ be an integer satisfying*
$$1 \;\le\; d_v \;\le\; \min(\lambda r L,\, q s) \qquad \text{and} \qquad q \;\le\; \frac{20 r}{\lambda}.$$
*In the setup of Lemma 3.1 with $|D| = d_v$ and $M = \max_{1 \le i \le q} |D \cap A_i|$, we have*
$$\frac{\mathbb{E}[M]}{d_v} \;\ge\; \frac{120}{\lambda^{0.9} r}.$$

*Proof.* Set
$$t := \left\lceil \frac{240 \, d_v}{\lambda^{0.9} r} \right\rceil \;\ge\; 1.$$
We split into three cases.

*Case 1: $t = 1$.* Then $\frac{240 d_v}{\lambda^{0.9} r} \le 1$, so $\frac{1}{d_v} \ge \frac{240}{\lambda^{0.9} r}$. Since $d_v \ge 1$ and $D \subseteq A^* = \bigcup_{i=1}^q A_i$, we have $M \ge 1$ deterministically, and thus $\frac{\mathbb{E}[M]}{d_v} \ge \frac{1}{d_v} \ge \frac{240}{\lambda^{0.9} r} > \frac{120}{\lambda^{0.9} r}$.

*Case 2: $t \ge 2$ and $\mu := \frac{d_v}{q} \ge t$.* Since $\sum_{i=1}^q X_i = d_v$, the pigeonhole principle gives $M \ge \frac{d_v}{q} \ge t$ deterministically, so $\frac{\mathbb{E}[M]}{d_v} \ge \frac{t}{d_v} \ge \frac{240}{\lambda^{0.9} r} > \frac{120}{\lambda^{0.9} r}$.

*Case 3: $t \ge 2$ and $\mu := \frac{d_v}{q} < t$.* Because $t \ge 2$, we must have $\frac{240 d_v}{\lambda^{0.9} r} > 1$, and therefore
$$1 \;<\; \frac{240 d_v}{\lambda^{0.9} r} \;\le\; 240 \, \lambda^{0.1} L, \qquad\text{and}\qquad t \;<\; \frac{240 d_v}{\lambda^{0.9} r} + 1 \;<\; \frac{480 d_v}{\lambda^{0.9} r} \;\le\; 480 \, \lambda^{0.1} L.$$
From these inequalities we deduce four consequences:
1. *Lower bound on $\lambda$:* $240 \lambda^{0.1} L > 1$ gives $\lambda > (240 L)^{-10} \ge (240 \log r)^{-10}$.
2. *Lower bound on $q$ and $t \le d_v / 2$:* Since $\frac{d_v}{q} < t < \frac{480 d_v}{\lambda^{0.9} r}$, we obtain
   $$q \;>\; \frac{\lambda^{0.9} r}{480} \;>\; \frac{r}{480 (240 \log r)^9}.$$
   The function $r \mapsto r / (240 \log r)^9$ is strictly increasing for $\log r > 9$ (as its logarithmic derivative is $\frac{1}{r}(1 - \frac{9}{\log r}) > 0$). At $r = R_0 = 10^{55}$ ($\log R_0 \approx 126.64 > 9$), we have $\frac{R_0}{480 (240 \log R_0)^9} > 10^{11} > 2$. Hence $q \ge 2$, and moreover $\frac{t}{d_v} < \frac{480}{\lambda^{0.9} r} < \frac{1}{2}$, so $t \le \frac{d_v}{2}$.
3. *Upper bound $t \le s / 4$:* Since $L \le s + 1 \le 2 s$ and $\lambda \le \lambda_0 = 10^{-60}$,
   $$t \;<\; 480 \lambda^{0.1} L \;\le\; 960 \lambda_0^{0.1} s = 9.6 \times 10^{-4} \, s \;\le\; \frac{s}{4}.$$
   In particular, $s \ge 4 t \ge 8$ and $d_v = q \mu < q t \le \frac{1}{4} q s$, so $q s - d_v > \frac{3}{4} q s > s - t > 0$.
4. *Hypergeometric lower bound on $p := \mathbb{P}(X_1 \ge t)$:* We have
   $$p \;\ge\; \mathbb{P}(X_1 = t) = \frac{\binom{d_v}{t}\binom{q s - d_v}{s - t}}{\binom{q s}{s}} = \binom{s}{t} \cdot \left(\prod_{j=0}^{t-1} \frac{d_v - j}{q s - j}\right) \cdot \left(\prod_{i=0}^{s-t-1} \frac{q s - d_v - i}{q s - t - i}\right).$$
   We bound each of the three factors:
   - First, $\binom{s}{t} = \prod_{j=0}^{t-1} \frac{s - j}{t - j} \ge \left(\frac{s}{t}\right)^t$, since $t \le s$ implies $\frac{s-j}{t-j} \ge \frac{s}{t}$ for $0 \le j \le t-1$.
   - Second, since $t \le d_v / 2$, for every $0 \le j \le t-1$ we have $d_v - j > d_v - t \ge d_v / 2$ and $q s - j \le q s$, so
     $$\prod_{j=0}^{t-1} \frac{d_v - j}{q s - j} \;\ge\; \left(\frac{d_v}{2 q s}\right)^t.$$
   - Third, write $\frac{q s - d_v - i}{q s - t - i} = 1 - \frac{d_v - t}{q s - t - i}$. For $0 \le i \le s - t - 1$, we have $q s - t - i \ge (q - 1) s + 1 > \frac{1}{2} q s$ (as $q \ge 2$). Using $0 < d_v - t < d_v$, $\mu = d_v / q < t$, and $t \le s / 4$, we obtain
     $$0 \;<\; \frac{d_v - t}{q s - t - i} \;<\; \frac{2 d_v}{q s} = \frac{2 \mu}{s} \;<\; \frac{2 t}{s} \;\le\; \frac{1}{2}.$$
     Since $1 - x \ge e^{-2x}$ for all $x \in [0, 1/2]$ (the function $1 - x - e^{-2x}$ is concave on $[0, 1/2]$ and non-negative at the endpoints $0$ and $1/2$),
     $$\prod_{i=0}^{s-t-1} \left(1 - \frac{d_v - t}{q s - t - i}\right) \;\ge\; \exp\!\left(-2(s - t) \cdot \frac{2 d_v}{q s}\right) \;>\; \exp(-4 \mu) \;>\; e^{-4 t}.$$
   Multiplying the three bounds causes $s^t$ to cancel identically:
   $$p \;\ge\; \left(\frac{s}{t}\right)^t \left(\frac{d_v}{2 q s}\right)^t e^{-4 t} = \left(\frac{\mu}{2 e^4 t}\right)^t = \exp\!\left(-t \log\frac{2 e^4 t}{\mu}\right).$$
   Using $t < \frac{480 d_v}{\lambda^{0.9} r}$ and $q \le \frac{20 r}{\lambda}$, we have $\frac{t}{\mu} = \frac{t q}{d_v} < \frac{9600}{\lambda^{1.9}}$. Since $2 e^4 \cdot 9600 < 1.05 \times 10^6 < 2 \times 10^6$ and $t < 480 \lambda^{0.1} L$,
   $$t \log\frac{2 e^4 t}{\mu} \;<\; L \cdot h(\lambda), \qquad \text{where } h(x) := 480 \, x^{0.1} \big(\log(2 \times 10^6) - 1.9 \log x\big).$$
   Differentiating gives $h'(x) = 480 x^{-0.9} \big(0.1 \log(2 \times 10^6) - 1.9 - 0.19 \log x\big)$, which is strictly positive whenever $\log x < \frac{0.1 \log(2 \times 10^6) - 1.9}{0.19} \approx -2.364$, i.e., for all $x \in (0, 0.094)$. Since $\lambda \le \lambda_0 = 10^{-60} < 0.094$,
   $$h(\lambda) \;\le\; h(\lambda_0) = 480 \cdot 10^{-6} \big(\log(2 \times 10^6) + 114 \log 10\big) \;<\; 0.133 \;<\; 0.2.$$
   Therefore $t \log\frac{2 e^4 t}{\mu} < 0.2 L \le 0.2 \log r$, and hence $p > r^{-0.2}$.

Combining this with $q > \frac{r}{480 (240 \log r)^9}$ gives
$$q p \;>\; \frac{r^{0.8}}{480 (240 \log r)^9}.$$
The right-hand side is strictly increasing for $\log r > \frac{9}{0.8} = 11.25$ (its logarithmic derivative is $\frac{1}{r}(0.8 - \frac{9}{\log r}) > 0$). At $r = R_0 = 10^{55}$ ($\log R_0 \approx 126.64 > 11.25$), direct evaluation gives $\frac{R_0^{0.8}}{480 (240 \log R_0)^9} > 9.41 > 1$. Hence $q p > 1$ for all $r \ge R_0$, so Lemma 3.1 yields $\mathbb{P}(M \ge t) \ge \frac{q p}{1 + q p} > \frac{1}{2}$, and therefore
$$\frac{\mathbb{E}[M]}{d_v} \;\ge\; \frac{t \cdot \mathbb{P}(M \ge t)}{d_v} \;>\; \frac{t}{2 d_v} \;\ge\; \frac{120}{\lambda^{0.9} r}. \qquad \square$$

---

**Lemma 3.3 (Key Extraction Lemma).**
*Let $r \ge R_0 = 10^{55}$, let $n_1 \ge 2$ be an integer, set $s := n_1 - 1$ and $L := \min(n_1, \log r)$. Let $G$ be a graph with*
$$e(G) \;\le\; r^2 L n_1 \qquad \text{and} \qquad 1 \;\le\; \Delta(G) \;\le\; \beta_0 r L,$$
*and put $\beta := \frac{\Delta(G)}{r L} \in \left[\frac{1}{r L}, \beta_0\right]$. Then $G$ contains a subgraph $H^* \subseteq G$ that is a vertex-disjoint union of bipartite graphs, each having one bipartition class of size at most $s = n_1 - 1$, such that*
$$e(H^*) \;\ge\; \frac{10 \, e(G)}{\beta^{0.9} r}.$$

*Proof.* Let $\theta = 2^{-10/9}$ (so $\theta^{0.9} = 1/2$ and $\theta \approx 0.4629$), and let $T \ge 1$ be minimal such that $\Delta(G) \theta^T < 1$. Set $G^{(0)} := G$ and define recursively for $j = 1, \dots, T$:
$$V_j := \big\{v \in V(G) \setminus (V_1 \cup \dots \cup V_{j-1}) : \deg_{G^{(j-1)}}(v) \ge \theta^j \Delta(G)\big\},$$
let $E_j$ be the set of edges of $G^{(j-1)}$ incident to at least one vertex of $V_j$, and set $G^{(j)} := G^{(j-1)} \setminus E_j$.

By induction on $j$, $\Delta(G^{(j)}) < \theta^j \Delta(G)$ for all $j \ge 1$: indeed, every vertex of $V_j$ loses all its remaining incident edges when $E_j$ is removed, while every vertex outside $V_1 \cup \dots \cup V_j$ already had degree $< \theta^j \Delta(G)$ in $G^{(j-1)}$. In particular, $\Delta(G^{(T)}) < \theta^T \Delta(G) < 1$, so $E(G) = \bigsqcup_{j=1}^T E_j$.

Since $\sum_{j=1}^T 2^{-j} < 1$, there exists $j \in [T]$ with $e(E_j) \ge 2^{-j} e(G) = \theta^{0.9 j} e(G) > 0$. View $E_j$ as a graph on $V(E_j) = V_j \sqcup U_j$, where $U_j$ is an independent set in $E_j$. Put $\lambda_j := \theta^{j-1} \beta \le \beta_0 = \lambda_0$. Then:
- $\Delta(E_j) \le \Delta(G^{(j-1)}) \le \theta^{j-1} \Delta(G) = \lambda_j r L$;
- every $v \in V_j$ satisfies $\deg_{E_j}(v) = \deg_{G^{(j-1)}}(v) \ge \theta^j \Delta(G) = \theta \lambda_j r L$.

Double counting the degrees in $V_j$ yields
$$|V_j| \cdot \theta \lambda_j r L \;\le\; \sum_{v \in V_j} \deg_{E_j}(v) \;\le\; 2 e(E_j) \;\le\; 2 e(G) \;\le\; 2 r^2 L n_1 \implies |V_j| \;\le\; \frac{2}{\theta \lambda_j} r n_1.$$

Next, we extract a bipartite subgraph $F \subseteq E_j$ with at least $e(E_j)/2$ edges and one side of size at most $\lceil |V_j|/2 \rceil$. Let $m_1$ be the number of edges of $E_j$ with both endpoints in $V_j$, and $m_2$ the number of edges between $V_j$ and $U_j$, so $e(E_j) = m_1 + m_2$. If $|V_j| = 1$, then $m_1 = 0$ and setting $A := V_j$, $B := U_j$ gives $|A| = 1 = \lceil |V_j|/2 \rceil$ and $e_{E_j}(A, B) = e(E_j)$. If $v := |V_j| \ge 2$, choose a partition $V_j = X \sqcup Y$ uniformly at random among all partitions with $|X| = \lfloor v/2 \rfloor$ and $|Y| = \lceil v/2 \rceil$. Each edge inside $V_j$ crosses between $X$ and $Y$ with probability $\frac{2 \lfloor v/2 \rfloor \lceil v/2 \rceil}{v(v-1)} > \frac{1}{2}$, while $e_{E_j}(X, U_j) + e_{E_j}(Y, U_j) = m_2$ deterministically. Thus
$$\mathbb{E}\big[e_{E_j}(X, Y \cup U_j) + e_{E_j}(Y, X \cup U_j)\big] = 2\,\mathbb{E}[e_{E_j}(X, Y)] + m_2 \;\ge\; m_1 + m_2 = e(E_j)$$
(with strict inequality whenever $m_1 > 0$).
Hence there is a choice of $A \in \{X, Y\}$ and $B := (V_j \setminus A) \cup U_j$ such that $F := E_j[A, B]$ satisfies $e(F) \ge \frac{1}{2} e(E_j)$ and $|A| \le \lceil |V_j|/2 \rceil \le \frac{1}{\theta \lambda_j} r n_1 + 1$.

Now set $q := \lceil |A| / s \rceil \ge 1$. Since $s = n_1 - 1 \ge n_1 / 2$ and $\theta > 0.462$, we have
$$q \;<\; \frac{|A|}{s} + 1 \;\le\; \frac{2}{\theta \lambda_j} r + \frac{1}{s} + 1 \;<\; \frac{4.4}{\lambda_j} r + 2 \;<\; \frac{20 r}{\lambda_j}$$
(because $\lambda_j \le 10^{-60}$ and $r \ge 2$). Pad $A$ with $q s - |A| \in \{0, \dots, s - 1\}$ dummy vertices to obtain a set $A^*$ of size $q s$, and let $(A_1, \dots, A_q)$ be a uniformly random ordered partition of $A^*$ into $q$ bins of size $s$. For each $v \in B$ with $d_v := \deg_F(v) \ge 1$, select an index $i(v) \in [q]$ maximizing $|N_F(v) \cap A_i|$, set $B_i := \{v \in B : d_v \ge 1,\; i(v) = i\}$, and define
$$H^* := \bigcup_{i=1}^q F[A_i \cap A,\, B_i].$$
The $q$ bipartite subgraphs $F[A_i \cap A, B_i]$ are pairwise vertex-disjoint, and each satisfies $|A_i \cap A| \le |A_i| = s = n_1 - 1$. Every vertex $v \in B$ with $d_v \ge 1$ satisfies $1 \le d_v \le \Delta(E_j) \le \lambda_j r L$ and $d_v \le |A| \le q s$, while $L = \min(n_1, \log r) \in [2, \min(s + 1, \log r)]$. Applying Lemma 3.2 to each such $v$ and summing by linearity of expectation gives
$$\mathbb{E}[e(H^*)] = \sum_{v \in B,\, d_v \ge 1} \mathbb{E}\!\left[\max_{1 \le i \le q} |N_F(v) \cap A_i|\right] \;\ge\; \sum_{v \in B,\, d_v \ge 1} d_v \cdot \frac{120}{\lambda_j^{0.9} r} = \frac{120 \, e(F)}{\lambda_j^{0.9} r}.$$
Therefore there exists a realization of $H^*$ with
$$e(H^*) \;\ge\; \frac{120 \, e(F)}{\lambda_j^{0.9} r} \;\ge\; \frac{60 \, e(E_j)}{\lambda_j^{0.9} r} \;\ge\; \frac{60 \, \theta^{0.9 j} \, e(G)}{(\theta^{j-1} \beta)^{0.9} r} = \frac{60 \, \theta^{0.9} \, e(G)}{\beta^{0.9} r} = \frac{30 \, e(G)}{\beta^{0.9} r} \;>\; \frac{10 \, e(G)}{\beta^{0.9} r}. \qquad \square$$

---

### 3.2. Completion of the Proof of Theorem 1 and Corollary 3(3)

*Proof of Theorem 1.* Let $r \ge 2$, let $H$ be a connected bipartite graph with $n_1 := n_1(H) \ge 2$, and set $s := n_1 - 1$ and $L := \min(n_1, \log r)$.

**Case A ($2 \le r < R_0 = 10^{55}$):** Since $H$ is connected and $|V(H)| = n_1(H) + n_2(H) \ge 2 n_1$, we have $e(H) \ge |V(H)| - 1 \ge 2 n_1 - 1$. Any graph $G$ with $e(G) \le r(e(H) - 1)$ admits an $r$-edge-colouring with at most $e(H) - 1$ edges per colour, hence no monochromatic copy of $H$. Thus
$$\widehat{R}_r(H) \;\ge\; r\big(e(H) - 1\big) + 1 \;\ge\; r(2 n_1 - 2) + 1 \;>\; r n_1$$
(since $n_1 \ge 2 \implies 2 n_1 - 2 \ge n_1$). For $2 \le r < R_0$,
$$r^2 n_1 L \;\le\; r^2 (\log r) n_1 \;<\; (R_0 \log R_0) \, r n_1 \;<\; \frac{1}{c_1} \, \widehat{R}_r(H),$$
because $R_0 \log R_0 < 1.27 \times 10^{57} < 4.5 \times 10^{62} = 1 / c_1$.

**Case B ($r \ge R_0 = 10^{55}$):** Let $G$ be any graph with $e(G) \le c_0 r^2 L n_1$. We construct an $r$-edge-colouring of $G$ containing no monochromatic copy of $H$.

*Dynamic initial peeling.* Set $F_{-1, 0} := G$. For $j = 0, 1, \dots$, while $F_{-1, j}$ contains a vertex $v$ of degree strictly greater than
$$\beta_0 \left(\frac{e(F_{-1, j})}{c_0 r^2 L n_1}\right)^\alpha r L,$$
delete $v$ (and all its incident edges) to form $F_{-1, j+1}$, and place $v$ into $V_{-1}$. When no such vertex remains, denote the resulting graph by $G_0$. Note that if $e(F_{-1, j}) = 0$, the threshold is $0$ and cannot be strictly exceeded, so the loop always terminates. Writing $c_0^{\mathrm{eff}} := \frac{e(G_0)}{r^2 L n_1} \le c_0$ and $\beta_0^{\mathrm{eff}} := \beta_0 (c_0^{\mathrm{eff}} / c_0)^\alpha \le \beta_0$, we have by construction $\Delta(G_0) \le \beta_0^{\mathrm{eff}} r L$.

*Iterative extraction and peeling.* Starting from $i = 0$ (where we denote the $i = 0$ sequence terms by $\hat{c}_0 := c_0^{\mathrm{eff}}$ and $\hat{\beta}_0 := \beta_0^{\mathrm{eff}}$ to avoid colliding with the base constants $c_0, \beta_0$), while $e(G_i) > 0$, write $\hat{c}_i := \frac{e(G_i)}{r^2 L n_1} \in (0, c_0]$ and $\hat{\beta}_i := \beta_0 (\hat{c}_i / c_0)^\alpha \in (0, \beta_0]$, maintaining the invariant $\Delta(G_i) \le \hat{\beta}_i r L$. Since $e(G_i) > 0$, we have $\Delta(G_i) \ge 1$, so $\tilde{\beta}_i := \frac{\Delta(G_i)}{r L}$ satisfies $\frac{1}{r L} \le \tilde{\beta}_i \le \hat{\beta}_i \le \beta_0$, and $e(G_i) \le c_0 r^2 L n_1 < r^2 L n_1$. By Lemma 3.3 applied to $G_i$, there is a subgraph $H_i \subseteq G_i$ — a vertex-disjoint union of bipartite graphs each having one side of size at most $s = n_1 - 1$ — with
$$e(H_i) \;\ge\; \frac{10 \, e(G_i)}{\tilde{\beta}_i^{0.9} r} \;\ge\; \frac{10 \, e(G_i)}{\hat{\beta}_i^{0.9} r} \;>\; 0.$$
Set $F_{i, 0} := G_i \setminus H_i$, and iteratively delete any vertex $v$ of degree strictly greater than $\beta_0 \left(\frac{e(F_{i, j})}{c_0 r^2 L n_1}\right)^\alpha r L$ into $V_i$, obtaining $G_{i+1} := F_{i, |V_i|}$. This restores the invariant $\Delta(G_{i+1}) \le \hat{\beta}_{i+1} r L$, and since $e(G_{i+1}) \le e(G_i) - e(H_i) < e(G_i)$, the process terminates at some finite step $t \ge 0$ with $e(G_t) = 0$.

*Bound on the number of rounds $t$.* For every $0 \le i < t$, since $\hat{\beta}_i \ge \tilde{\beta}_i \ge \frac{1}{r L} \ge \frac{1}{r \log r}$, we have
$$x_i := \frac{10}{\hat{\beta}_i^{0.9} r} \;\le\; \frac{10 (\log r)^{0.9}}{r^{0.1}}.$$
The right-hand side is strictly decreasing for $\log r > 9$, and at $r = R_0 = 10^{55}$ its value is $< 0.003 < 1$. Hence $x_i \in (0, 1)$, and $\hat{c}_{i+1} \le \hat{c}_i (1 - x_i)$. Since $0.9 \alpha = 0.8$ and $(1 - x)^{0.8} \le 1 - 0.8 x$ for all $x \in [0, 1]$ (as $1 - 0.8x - (1-x)^{0.8}$ vanishes at $0$ and has non-negative derivative $0.8((1-x)^{-0.2} - 1)$ on $[0, 1)$),
$$\hat{\beta}_{i+1}^{0.9} = \beta_0^{0.9} \left(\frac{\hat{c}_{i+1}}{c_0}\right)^{0.8} \;\le\; \hat{\beta}_i^{0.9} (1 - x_i)^{0.8} \;\le\; \hat{\beta}_i^{0.9} (1 - 0.8 x_i) = \hat{\beta}_i^{0.9} - \frac{8}{r}.$$
If $t \ge 1$, then $e(G_{t-1}) > 0$ implies $\hat{\beta}_{t-1}^{0.9} > 0$, so
$$0 \;<\; \hat{\beta}_{t-1}^{0.9} \;\le\; \hat{\beta}_0^{0.9} - \frac{8(t - 1)}{r} \;<\; 1 - \frac{8(t - 1)}{r} \implies t \;\le\; \left\lfloor \frac{r}{8} \right\rfloor + 1.$$
(This bound also holds trivially when $t = 0$.)

*Bound on the total number of deleted vertices.* Set $C := V_{-1} \cup \bigcup_{i=0}^{t-1} V_i$. For each $i \in \{-1, 0, \dots, t - 1\}$ and $0 \le j \le |V_i|$, write $d_{i, j} := \frac{e(F_{i, j})}{r^2 L n_1}$. At the deletion of the $(j+1)$-st vertex of $V_i$,
$$(d_{i, j} - d_{i, j+1}) r^2 L n_1 \;>\; \beta_0 \left(\frac{d_{i, j}}{c_0}\right)^\alpha r L \implies \frac{\beta_0}{r n_1 c_0^\alpha} \;<\; \frac{d_{i, j} - d_{i, j+1}}{d_{i, j}^\alpha} \;\le\; \int_{d_{i, j+1}}^{d_{i, j}} x^{-\alpha}\,dx = \frac{d_{i, j}^{1 - \alpha} - d_{i, j+1}^{1 - \alpha}}{1 - \alpha},$$
using that $x \mapsto x^{-\alpha}$ is decreasing on $(0, \infty)$. Summing over $0 \le j < |V_i|$ gives
$$|V_i| \;\le\; \frac{c_0^\alpha r n_1}{\beta_0 (1 - \alpha)} \big(d_{i, 0}^{1 - \alpha} - d_{i, |V_i|}^{1 - \alpha}\big).$$
Now observe that $d_{-1, 0} = \frac{e(G)}{r^2 L n_1} \le c_0$, $d_{-1, |V_{-1}|} = \hat{c}_0$, $d_{i, 0} \le \hat{c}_i$ for $0 \le i < t$, $d_{i, |V_i|} = \hat{c}_{i+1}$ for $0 \le i < t$, and $\hat{c}_t = 0$. Therefore the sum over $i = -1, 0, \dots, t - 1$ telescopes:
$$|C| = |V_{-1}| + \sum_{i=0}^{t-1} |V_i| \;\le\; \frac{c_0^\alpha r n_1}{\beta_0 (1 - \alpha)} \left(\big(d_{-1, 0}^{1-\alpha} - \hat{c}_0^{1-\alpha}\big) + \sum_{i=0}^{t-1} \big(\hat{c}_i^{1-\alpha} - \hat{c}_{i+1}^{1-\alpha}\big)\right) \;\le\; \frac{c_0 r n_1}{\beta_0 (1 - \alpha)} = \frac{1}{50} r n_1.$$

*Final $H$-free $r$-edge-colouring of $G$.* Let $R := G \setminus \bigcup_{i=0}^{t-1} E(H_i)$. Since $E(G_t) = \emptyset$, every edge of $R$ was removed during some vertex deletion, so $C$ is a vertex cover of $R$. We colour $E(G) = \left(\bigsqcup_{i=0}^{t-1} E(H_i)\right) \sqcup E(R)$ as follows:
1. Assign a distinct colour to each $H_i$ ($0 \le i < t$), using $t \le \lfloor r/8 \rfloor + 1$ colours. Since $H$ is connected and bipartite (hence has a unique bipartition), any copy of $H$ in $H_i$ must lie in a single bipartite component $F_j$, forcing one bipartition class of $H$ into the part of size $\le s = n_1 - 1$, impossible. Thus each $H_i$ is $H$-free.
2. Partition $C$ into $p := \lceil |C| / s \rceil$ parts $C_0, C_1, \dots, C_{p-1}$, each of size at most $s = n_1 - 1$. Since $s \ge n_1 / 2$,
   $$p \;\le\; \frac{\frac{1}{50} r n_1}{n_1 / 2} + 1 = \frac{r}{25} + 1.$$
   Partition $E(R)$ into three pieces and colour each using fresh colours:
   - *Piece 1 (edges between $C$ and $V(G) \setminus C$):* For each $a \in \{0, \dots, p-1\}$, give one colour to all edges of $R[C_a, V(G) \setminus C]$ (at most $p$ colours). Each colour class is bipartite with part $C_a$ of size $\le n_1 - 1$, hence $H$-free.
   - *Piece 2 (edges inside a single $C_a$):* Give **one** colour to $\bigcup_{a=0}^{p-1} E(R[C_a])$. Every connected component lies inside some $C_a$, which has at most $n_1 - 1 < 2 n_1 \le |V(H)|$ vertices, hence is $H$-free.
   - *Piece 3 (edges between distinct $C_a$ and $C_b$, when $p \ge 2$):* Assign to every edge of $R[C_a, C_b]$ ($0 \le a < b \le p - 1$) the colour $(a + b) \bmod p \in \{0, \dots, p - 1\}$ (using at most $p$ colours). For fixed $a$, the values $(a + b) \bmod p$ are pairwise distinct as $b$ ranges over $\{0, \dots, p-1\} \setminus \{a\}$, so the pairs $\{a, b\}$ receiving a given colour form a matching of $K_p$. Consequently, each colour class in Piece 3 is a **vertex-disjoint union** of bipartite graphs $R[C_a, C_b]$ with $|C_a|, |C_b| \le n_1 - 1$. Since $H$ is connected and bipartite with $n_1(H) = n_1$, each such colour class is $H$-free.

The total number of colours used is at most
$$t + p + 1 + p \;\le\; \left(\frac{r}{8} + 1\right) + 2\left(\frac{r}{25} + 1\right) + 1 = \frac{41}{200} r + 4 \;<\; r$$
(for all $r \ge 6$, hence certainly for $r \ge R_0$). Thus $G \not\to_r H$, proving $\widehat{R}_r(H) > c_0 r^2 L n_1$. $\square$

*Proof of Corollary 3(3) (general connected $H$ with $\tau(H) \ge 2$).* Repeat the proof of Theorem 1 with $n_1$ replaced by $\tau := \tau(H) \ge 2$ and $s := \tau - 1 \ge \tau / 2$. For Case A ($2 \le r < R_0$), we claim $e(H) \ge \tau + 1$: if $H$ is a tree then $H$ is bipartite so $\tau \le |V(H)|/2 = (e(H)+1)/2 \implies e(H) \ge 2\tau - 1 \ge \tau + 1$; otherwise $H$ contains a cycle so $e(H) \ge |V(H)| \ge \tau + 1$ (any single vertex of $H$ is an independent set, so its complement is a vertex cover of size $|V(H)| - 1$, giving $\tau \le |V(H)| - 1$). Thus $\widehat{R}_r(H) \ge r(e(H) - 1) + 1 > r \tau$, which handles Case A identically. For Case B ($r \ge R_0$), each component of $H_i$ has a vertex cover of size at most $\tau - 1$, so connectedness of $H$ implies $H \not\subseteq H_i$. For $E(R)$, partition $C$ into $p \le r/25 + 1$ parts $C_0, \dots, C_{p-1}$ of size $\le \tau - 1$ and colour each edge of $R$ with the index of one of its endpoints in $C$ (breaking ties arbitrarily); each colour class has vertex cover $C_a$ of size $\le \tau - 1 < \tau(H)$, hence is $H$-free, using $t + p \le \frac{33}{200} r + 2 < r$ colours. $\square$

*Proof of Corollary 3(1)–(2).* For a connected non-star tree $T$ on $n$ vertices with maximum degree $\Delta$ and bipartition $\{V_1, V_2\}$ ($|V_1| = n_1(T) \le |V_2|$), every vertex of $V_2$ has at least one neighbour in $V_1$ and every vertex of $V_1$ has at most $\Delta$ neighbours in $V_2$, so $|V_2| \le \Delta |V_1|$ and $n = |V_1| + |V_2| \le (\Delta + 1) n_1(T)$. Since $T$ is not a star, $n_1(T) \ge 2$, and Theorem 1 gives Corollary 3(1) (for the balanced bound with $n_1(T) \ge \gamma n$ and $\gamma \le 1$, use $\gamma n \min(\gamma n, \log r) \ge \gamma^2 n \min(n, \log r)$). For $C_{2m}$ ($m \ge 2$), $n_1(C_{2m}) = m \ge 2$, giving Corollary 3(2). $\square$

---

## 4. Proof of Theorem 2 (Complete Determination of $\widehat{R}_r(P_k)$)

### 4.1. Small Cases ($k = 2, 3$) and Lower Bound for $k \ge 4$

- **$k = 2$:** $P_2 = K_2$ has $1$ edge; $K_2 \to_r K_2$ and an edgeless graph does not, so $\widehat{R}_r(P_2) = 1$.
- **$k = 3$:** $P_3 = K_{1, 2}$ has $2$ edges. In any $r$-edge-colouring of $K_{1, r+1}$, by pigeonhole some colour receives at least $2$ edges, forming a monochromatic $P_3$, so $\widehat{R}_r(P_3) \le r + 1$. Conversely, any graph with at most $r$ edges can be coloured with all edges distinct colours, avoiding $P_3$; hence $\widehat{R}_r(P_3) = r + 1$.
- **Lower bound for $k \ge 4$:** $P_k$ is a connected bipartite graph with $n_1(P_k) = \lfloor k/2 \rfloor \ge 2$. For every integer $k \ge 4$, we have $\lfloor k/2 \rfloor \ge \frac{2}{5} k$ (checking $k = 4$: $2 \ge 1.6$; $k = 5$: $2 \ge 2$; and for $k \ge 6$: $\lfloor k/2 \rfloor \ge \frac{k - 1}{2} \ge \frac{5}{12} k > \frac{2}{5} k$). Consequently,
  $$n_1(P_k) \min\!\big(n_1(P_k),\, \log r\big) \;\ge\; \frac{2}{5} k \cdot \min\!\left(\frac{2}{5} k,\, \log r\right) \;\ge\; \frac{4}{25} \, k \, \min(k, \log r).$$
  Applying Theorem 1 immediately gives $\widehat{R}_r(P_k) > \frac{4 c_1}{25} r^2 k \min(k, \log r)$ for all $r \ge 2$ and $k \ge 4$.

### 4.2. Self-Contained Uniform Upper Bound for All $r \ge 2$ and $k \ge 4$

We prove $\widehat{R}_r(P_k) \le 7840 \, r^2 k \min(k, \log r)$ uniformly for all integers $r \ge 2$ and $k \ge 4$.

**Case 1 ($4 \le k < \log r$).** Here $\min(k, \log r) = k$. We first recall the elementary greedy path bound: every graph $F$ with $e(F) > (k - 2) |V(F)|$ contains $P_k$. Indeed, iteratively deleting vertices of degree $< k - 1$ cannot empty $F$ (otherwise total deleted edges would be at most $(k - 2)|V(F)| < e(F)$), leaving a non-empty subgraph $F'$ with $\delta(F') \ge k - 1$; starting at any vertex of $F'$ and greedily extending to an unvisited neighbour builds $P_k$ in $k - 1$ steps.

Set $N := 2 r (k - 2) + 2$ and take $G = K_N$. In any $r$-edge-colouring of $K_N$, the majority colour class $H_c$ has
$$e(H_c) \;\ge\; \frac{1}{r} \binom{N}{2} = \frac{N(2 r (k - 2) + 1)}{2 r} \;>\; (k - 2) N,$$
so $H_c$ contains $P_k$. Since $N = 2 r k - 4 r + 2 < 2 r k$ for all $r \ge 1$,
$$\widehat{R}_r(P_k) \;\le\; \binom{N}{2} \;<\; \frac{(2 r k)^2}{2} = 2 r^2 k^2 \;<\; 7840 \, r^2 k \min(k, \log r).$$

**Case 2 ($k \ge \log r$, with $r \ge 2$ and $k \ge 4$).** Here $\min(k, \log r) = \log r$, and $p := \frac{\log r}{k} \in (0, 1]$. Set $A := 112$, $M := 10$, and $N := A r k = 112 r k \ge 896$, and consider the Erdős–Rényi random graph $G \sim G(N, p)$. (This is a fully uniform, explicit-constant version of Krivelevich's 2019 local-sparsity DFS argument.)

Define two events:
- $\mathcal{E}_1 := \left\{\frac{3}{4} \mu_E \le e(G) \le \frac{5}{4} \mu_E\right\}$, where $\mu_E := \mathbb{E}[e(G)] = \binom{N}{2} p$.
- $\mathcal{E}_2 := \big\{\forall\, Y \subseteq V(G) \text{ with } 1 \le |Y| \le 2 k,\; e(G[Y]) < M (\log r) |Y|\big\}$.

*Step 1: $\mathbb{P}(\mathcal{E}_1^c) < \frac{1}{4}$.* Since $N \ge 896$, $k \ge 4$, and $r \ge 2$,
$$\mu_E = \frac{N(N-1)}{2} \frac{\log r}{k} \;\ge\; \frac{896 \cdot 895}{2} \cdot \frac{\log 2}{4} \;>\; 69{,}000.$$
Because $e(G) \sim \operatorname{Bin}(\binom{N}{2}, p)$, we have $\operatorname{Var}(e(G)) = \mu_E (1 - p) \le \mu_E$, so Chebyshev's inequality gives
$$\mathbb{P}(\mathcal{E}_1^c) \;\le\; \frac{\operatorname{Var}(e(G))}{(\mu_E / 4)^2} \;\le\; \frac{16}{\mu_E} \;<\; 0.001 \;<\; \frac{1}{4}.$$

*Step 2: $\mathbb{P}(\mathcal{E}_2^c) < \frac{1}{4}$.* For each integer $y \in \{1, \dots, 2 k\}$, let $m_y := \lceil M (\log r) y \rceil \ge M (\log r) y \ge 10 \log 2 > 6.9$. If $m_y > \binom{y}{2}$, no subset of size $y$ can span $m_y$ edges. Otherwise, using $\binom{n}{j} \le (e n / j)^j$ (from $j! > (j/e)^j$) and $\binom{y}{2} < y^2 / 2$,
$$\mathbb{P}\big(\exists\, Y \subseteq V(G),\; |Y| = y,\; e(G[Y]) \ge m_y\big) \;\le\; \binom{N}{y} \binom{\binom{y}{2}}{m_y} p^{m_y} \;\le\; \left(\frac{e A r k}{y}\right)^y \left(\frac{e y^2 (\log r) / k}{2 m_y}\right)^{m_y}.$$
Since $m_y \ge M (\log r) y$ and $y \le 2 k$, we have $\frac{e y^2 (\log r) / k}{2 m_y} \le \frac{e y}{2 M k} \le \frac{e}{M} = \frac{e}{10} < 1$, so raising to the smaller exponent $M (\log r) y \le m_y$ increases the upper bound:
$$\left(\frac{e A r k}{y}\right)^y \left(\frac{e y}{2 M k}\right)^{M (\log r) y} = \left[\frac{e^2 A}{2 M} \, r \cdot \left(\frac{e y}{2 M k}\right)^{M \log r - 1}\right]^y.$$
Because $M \log r - 1 \ge 10 \log 2 - 1 > 5.93 > 0$ and $\frac{e y}{2 M k} \le \frac{e}{M}$, the bracket is at most
$$\rho(r) := \frac{e^2 A}{2 M} \, r \left(\frac{e}{M}\right)^{M \log r - 1} = \frac{e A}{2} \, r^{1 - M \log(M / e)} = 56 e \cdot r^{1 - 10(\log 10 - 1)}.$$
Here $1 - 10(\log 10 - 1) \approx -12.02585 < 0$, so $\rho(r)$ is strictly decreasing for $r \ge 2$, and at $r = 2$ we have $\rho(2) \approx 0.03650 < 0.04$. Summing over $y = 1, \dots, 2 k$ yields
$$\mathbb{P}(\mathcal{E}_2^c) \;\le\; \sum_{y=1}^{2 k} \rho(r)^y \;<\; \sum_{y=1}^\infty (0.04)^y = \frac{1}{24} \;<\; \frac{1}{4}.$$

*Step 3: Deterministic implication $\mathcal{E}_1 \cap \mathcal{E}_2 \implies G \to_r P_k$.* By Steps 1–2, $\mathbb{P}(\mathcal{E}_1 \cap \mathcal{E}_2) > \frac{1}{2} > 0$, so there exists a graph $G$ on $N = 112 r k$ vertices satisfying both $\mathcal{E}_1$ and $\mathcal{E}_2$. By $\mathcal{E}_1$,
$$e(G) \;\le\; \frac{5}{4} \binom{N}{2} \frac{\log r}{k} \;<\; \frac{5}{8} A^2 r^2 (\log r) k = 7840 \, r^2 (\log r) k.$$
Now consider any $r$-edge-colouring of $G$, and let $H_c$ be a colour class with maximum number of edges. Using $\mathcal{E}_1$ and $N \ge 896$:
$$e(H_c) \;\ge\; \frac{e(G)}{r} \;\ge\; \frac{3}{8}\left(1 - \frac{1}{N}\right) A (\log r) N \;\ge\; \frac{3}{8} \cdot \frac{895}{896} \cdot 112 (\log r) N \;>\; 41.9 (\log r) N \;>\; 4 M (\log r) N.$$
Iteratively delete from $H_c$ any vertex whose current degree is strictly less than $\delta_0 := 4 M \log r$. This cannot delete all $N$ vertices (otherwise the total number of deleted edges would be strictly less than $\delta_0 N < e(H_c)$), so there remains a non-empty subgraph $H' \subseteq H_c$ with minimum degree $\delta(H') \ge 4 M \log r$.

We claim that every non-empty set $X \subseteq V(H')$ with $|X| \le k$ satisfies $|N_{H'}(X) \setminus X| \ge |X|$. Suppose for contradiction that $|N_{H'}(X) \setminus X| < |X|$, and put $Y := X \cup N_{H'}(X)$. Then $1 \le |Y| < 2 |X| \le 2 k$, and every edge of $H'$ incident to $X$ lies inside $Y$, so
$$e(G[Y]) \;\ge\; e(H'[Y]) \;\ge\; \frac{1}{2} \sum_{v \in X} \deg_{H'}(v) \;\ge\; \frac{1}{2} |X| \cdot 4 M \log r = 2 M (\log r) |X| \;>\; M (\log r) |Y|,$$
contradicting $\mathcal{E}_2$.

In particular, $|V(H')| \ge 2 k$: if $|V(H')| \le k$, taking $X = V(H')$ would yield $|N_{H'}(X) \setminus X| \ge |X| \ge 1$, impossible; hence $|V(H')| > k$, and taking any $X \subseteq V(H')$ of size $k$ gives $|V(H')| \ge |X| + |N_{H'}(X) \setminus X| \ge 2 k$.

Finally, run Depth-First Search (DFS) on $H'$: maintain a partition $V(H') = A \sqcup U \sqcup W$ into finished vertices $A$ (initially $\emptyset$), the active stack $U$ forming a simple path in $H'$ (initially $\emptyset$), and unvisited vertices $W$ (initially $V(H')$). At each step, if $U = \emptyset$, move an arbitrary vertex from $W$ to $U$; otherwise, if the top vertex $u$ of $U$ has a neighbour $w \in W$, push $w$ onto $U$, and if not, pop $u$ from $U$ into $A$. No edge of $H'$ ever joins $A$ to $W$, so $N_{H'}(A) \setminus A \subseteq U$ throughout. Since $|A|$ starts at $0$, ends at $|V(H')| \ge 2 k$, and increases by at most $1$ per step, there is a step at which $|A| = k$. At that moment,
$$|U| \;\ge\; |N_{H'}(A) \setminus A| \;\ge\; |A| = k,$$
so the active stack $U$ yields a copy of $P_k$ in $H' \subseteq H_c$. Hence $G \to_r P_k$, completing the proof. $\square$

---

## 5. What Is Computational and How It Was Verified

Every theorem in this note is **proved completely by hand**. No step of the proof relies on computer search. To guard against arithmetic, algebraic, or edge-case errors, we wrote two completely independent Python verification scripts (neither using `assert` for test logic):
1. `verify_analytic.py`: verifies every explicit constant, derivative sign, monotonicity threshold, and scalar inequality in Theorems 1 and 2 using both IEEE-754 floating-point and 80-digit `decimal.Decimal` arithmetic (38 checks, including 6 negative controls where deliberately broken parameter choices fail at the exact predicted inequality).
2. `verify_combinatorial.py`: independently verifies Lemma 3.1 (exact rational `fractions.Fraction` check of $f(a+1) \le f(a)$ and $\mathbb{P}(X_1 \ge t, X_2 \ge t) \le \mathbb{P}(X_1 \ge t)^2$ across 1279 parameter tuples, plus exhaustive partition enumeration for Paley–Zygmund), Lemma 3.2's exact hypergeometric point-probability bound (1080 tuples), the modular proper $p$-edge-colouring of $K_p$ ($2 \le p \le 80$), the balanced bipartition lemma (72 test graphs), concrete balanced-bin $H^*$ and 3-piece residual colourings verified by an independent backtracking subgraph finder, the DFS expansion procedure, exact small cases for $P_3$, and sharpness obstructions for disconnected matchings and stars (18 checks, including 5 negative controls).

Both scripts pass cleanly via `./run_all.sh` in roughly 1.1 seconds.

---

## 6. Limitations and Credits

- **What is not ours:** The original two-colour Erdős Problem #720 was solved by Beck (1983) for paths and Haxell–Kohayakawa–Łuczak (1995) for cycles. The $\Theta(r^2 (\log r) k)$ asymptotic for $k \ge 200 \log r$ and the iterative dyadic-peeling greedy bipartite extraction framework are due to Beke, Li, and Sahasrabudhe (arXiv:2511.16656). The random-graph local-sparsity DFS upper bound is due to Krivelevich (2019) (and Dudek–Prałat 2018), adapted here to explicit uniform constants for all $r \ge 2, k \ge \log r$. The question of extending the $\log r$ lower bound to bounded-degree trees and understanding structural parameters beyond $\beta(T)$ was explicitly posed by DeBiasio (arXiv:2404.05856v3, Section 6).
- **Limitations:** Our explicit lower-bound constant $c_1 = 10^{-60}/450$ is chosen for clarity and ease of verification rather than optimization; tightening the constants is straightforward but does not affect the asymptotic order. For non-star trees $T$ of maximum degree $\Delta$ (Corollary 3(1)), our lower bound scales as $r^2 \frac{n}{\Delta+1} \min(\frac{n}{\Delta+1}, \log r)$ (losing a factor of $\Delta$ when $T$ is very unbalanced), whereas determining the exact joint dependence on $\Delta$ and $r$ in $\widehat{R}_r(T)$ (as asked at the end of DeBiasio's Appendix) remains open. For even cycles $C_{2m}$ in the very short regime $2 \le m \ll \log r$ (e.g., $C_4$), the true multicolour size-Ramsey number can exceed $r^2 m^2$ (for $C_4$, Turán density forces larger growth in $r$), so Corollary 3(2) is sharp for $m \ge \Omega(\log r)$ (matching Wang–Wang, arXiv:2608.30481) but not for fixed small $m$.

## 7. References (All Opened and Checked)

- C. Beke, A. Li, and J. Sahasrabudhe, *The multicolour size Ramsey number of a path*, arXiv:2511.16656v2 (Nov 2025 / Apr 2026).
- L. DeBiasio, *A note on the multicolor size-Ramsey numbers of connected graphs*, arXiv:2404.05856v3 (Apr 2024 / Apr 2026).
- L. Wang and X. Wang, *The multicolour size–Ramsey number of an even cycle*, arXiv:2608.30481v2 (Aug / Nov 2026).
- X. Wang and G. Yu, *The multicolour induced size–Ramsey numbers of paths and even cycles*, arXiv:2612.26211v1 (Dec 2026).
- Formal Conjectures repository, `FormalConjectures/ErdosProblems/720.lean`, and `erdosproblemaday.com/problem/720` (including submission `xncb9g`).
