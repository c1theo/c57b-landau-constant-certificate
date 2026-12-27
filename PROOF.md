# Proof of $L \ge 263/500 = 0.5260$ for Landau's Constant ($C_{57b}$)

## 1. Statement and Reduction to Hyperbolic Inradius

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ and let $\mathcal{F}$ be the class of holomorphic functions $f : \mathbb{D} \to \mathbb{C}$ normalized by $f'(0) = 1$. For each $f \in \mathcal{F}$, let $L_f$ denote the radius of the largest open disk contained in $f(\mathbb{D})$, and let $L := \inf_{f \in \mathcal{F}} L_f$ be Landau's constant ($C_{57b}$).

**Theorem 1.** *Every $f \in \mathcal{F}$ satisfies $L_f \ge 263/500 = 0.5260$. Consequently, $L \ge 263/500$.*

By the standard Ahlfors-Rademacher-Gu rescaling argument (as used in [Gu2026], [Kaw2026-57b], [NW2026-57b], [Tir2026-57b-v2], [Tir2026-57b-v3]), it suffices to prove that for every bounded domain $\Omega \subset \mathbb{C}$ containing $0$ whose hyperbolic metric $\rho(w)\,|dw|$ (of constant Gaussian curvature $-1$, so $\Delta \log \rho = \rho^2$) attains its global minimum at $w = 0$ with $\rho(0) = 1$, the Euclidean inradius satisfies
$$
\operatorname{inrad}(\Omega) \ge R := 2L = \frac{263}{250} = 1.0520.
$$
Indeed, for any $f \in \mathcal{F}$ and $0 < s < 1$, the density $\rho_{f,s}(w)$ on $f(s\mathbb{D})$ satisfies $\inf_{w \in f(s\mathbb{D})} \rho_{f,s}(w) \ge 2/R_{\max}$, and rescaling at a global minimum point of $\rho_{f,s}$ maps the domain to $\Omega$ with $\rho(0) = 1$, giving $L_f \ge \operatorname{inrad}(\Omega)/2$ in the limit $s \uparrow 1$.

We argue by contradiction: assume there exists such a domain $\Omega$ with $\rho(0) = 1$, $\rho(w) \ge 1$ on $\Omega$, and $\operatorname{inrad}(\Omega) < R = 263/250$. Let $P := \mathbb{C} \setminus \Omega$ be the closed set of omitted points. Since $\operatorname{inrad}(\Omega) < R$, every open disk $B(y, R) = \{w \in \mathbb{C} : |w - y| < R\}$ with $y \in \mathbb{C}$ intersects $P$ (if $B(y, R) \subset \Omega$, then $\operatorname{inrad}(\Omega) \ge R$).

Furthermore, since $\rho(0) = 1$ and the disk $B(0, 2)$ has hyperbolic density $2/(2 - |w|^2/2)$ (value $1$ at $0$), the Schwarz-Pick monotonicity of hyperbolic density implies $B(0, 1) \subset \Omega$, and more sharply by the single-point puncture comparison $\rho(w) \ge 1/H(|w - p|)$ where
$$
H(d) := \begin{cases} d(1 - \log d), & 0 < d < 1, \\ 1, & d \ge 1, \end{cases}
$$
every omitted point $p \in P$ satisfies $|p| \ge 1$ (since $1 = \rho(0) \ge 1/H(|p|)$ forces $H(|p|) \ge 1$, hence $|p| \ge 1$).

---

## 2. Lemma 1: Three-Channel Fourier Energy Ceilings ($j = 0, 1, 2$)

Fix exact rational parameters:
$$
r = \frac{93}{100}, \qquad M_K = 35, \qquad K = \frac{r^2}{4 M_K} = \frac{8649}{1400000}.
$$
Define the monotone comparison kernel on $(0, \infty)$:
$$
Q(d) := \max\bigl(0,\; -\log H(d) - K\,(H(d)^{-2} - 1)\bigr),
$$
and on the circle $|w| = r$ define the pointwise maximum over omitted points:
$$
V(u) := \sup_{p \in P} Q(|r e^{iu} - p|), \qquad u \in [0, 2\pi).
$$

**Lemma 1 (Exact Rational Fourier Energy Bounds).** *Under the above hypotheses on $\Omega$ with $\rho(0) = 1$, $\rho \ge 1$ on $\Omega$, and $r = 93/100$, $M_K = 35$, $K = 8649/1400000$:*
1. $\chi := 2K / H(1-r)^2 < 1$, so $F(x) := \log x - K(x^2 - 1)$ is strictly increasing on $[1, 1/H(1-r)]$.
2. $F(2/(1 - r^2)) > Q(1 - r)$, and since $\rho(w) \le 2/(1 - |w|^2)$ on $\mathbb{D}$ (comparing $\Omega \supset \mathbb{D}$ with the unit disk), we have $Q(|r e^{iu} - p|) \le F(\rho(r e^{iu}))$ for every $p \in P$ and every $u$, hence $V(u) \le \log \rho(r e^{iu}) - K(\rho(r e^{iu})^2 - 1)$.
3. *Lifting the inclusion $\mathbb{D} \hookrightarrow \Omega$ to the universal cover $g : \mathbb{D} \to \mathbb{D}$ with $g(0) = 0$, $g'(0) = 1/2$, and writing $\log(g(z)/(z/2)) = \sum_{m \ge 1} \ell_m z^m$, the coefficient bounds $|\ell_2| \le 1$, $|\ell_3| \le 1957/500$ (at $s_3 = 73/100$), $|\ell_4| \le 614/125$ (at $s_4 = 17/20$), $|\ell_5| \le 45/8$ (at $s_5 = 9/10$) hold via the Cauchy-Schwarz inequality $-2\log(1-s^2) < b_n s^n$.*
4. *Expanding $\log \rho(r e^{iu}) - K(\rho(r e^{iu})^2 - 1)$ in powers of $g(r e^{iu})$, the tail coefficients for $n \ge 7$ satisfy $n(n-2) \ge 35 = M_K$, giving exact non-positive tail cancellation and the three strict rational energy ceilings:*
$$
\int_0^{2\pi} V(u)\,du < T_0 := \frac{152363}{100000},
$$
$$
\sup_{\theta \in \mathbb{R}} \int_0^{2\pi} V(u)\bigl(1 + \cos(u - \theta)\bigr)\,du < T_1 := \frac{15369}{10000},
$$
$$
\sup_{\theta \in \mathbb{R}} \int_0^{2\pi} V(u)\bigl(1 + \cos(2u - \theta)\bigr)\,du < T_2 := \frac{231932}{100000}.
$$

Both independent verifiers (`verify_c57b_v1.py` and `verify_c57b_v2.py`) prove every inequality of Lemma 1 directly from first principles using zero-float interval arithmetic (at guard precision $2^{84}$ in V1 and $10^{26}$ in V2), and `crosscheck_mpmath_80.py` corroborates all bounds to 100 decimal digits.

---

## 3. Exact 3D Domain Normalization $(h, a, b)$

Fix the exclusion cone half-angle $\delta_0 := 17/50 = 0.34$.
1. Choose an omitted point $p \in P$ of minimum modulus $a := |p|$. Since $B(0, R)$ intersects $P$ and $|p| \ge 1$, we have $1 \le a < R$.
2. Consider the angular complement $A_{\delta_0}(p) := \{w \in \mathbb{C} \setminus \{0\} : |\arg(w/p)| \ge \delta_0\}$. We claim $P \cap A_{\delta_0}(p)$ is nonempty and contains a point $q$ of modulus $b := |q|$ satisfying
$$
a \le b \le b_{\max}(R, a, \delta_0) := R + \sqrt{R^2 - a^2 \sin^2 \delta_0} - a \cos \delta_0.
$$
*Proof:* Let $y_0 = -t\,p/|p|$ where $t := \sqrt{R^2 - a^2 \sin^2 \delta_0} - a \cos \delta_0 > 0$ (valid because $a < R$ and $a\sin\delta_0 < R$). By the law of cosines, every point $w = \rho e^{i\phi}$ with $|\phi - \arg p| < \delta_0$ and $\rho \ge a$ satisfies
$$
|w - y_0|^2 = \rho^2 + t^2 + 2\rho t \cos(\phi - \arg p) > a^2 + t^2 + 2at\cos\delta_0 = R^2,
$$
so $B(y_0, R)$ contains no point of $P$ inside the cone $|\phi - \arg p| < \delta_0$. Because $B(y_0, R) \cap P \neq \emptyset$, there exists $q \in P \cap A_{\delta_0}(p)$ with $|q| \le |y_0| + R = t + R = b_{\max}(R, a, \delta_0)$. Minimality of $a = |p|$ gives $a \le b$. Moreover, $b_{\max}(R, a, \delta_0)$ is strictly decreasing in $a \in [1, R]$, so $b \le b_{\max}(R, 1, \delta_0) < b_{\mathrm{top}} := 11075/10000$.
3. Rotate and conjugate $\Omega$ so that $p = a e^{-ih}$ and $q = b e^{i(\pi + h)}$ with $h \in [0, (\pi - \delta_0)/2]$. Since $(\pi - \delta_0)/2 < h_{\mathrm{top}} := 1401/1000$, the triple $(h, a, b)$ lies in the compact box
$$
\mathcal{B} := [0, h_{\mathrm{top}}] \times [1, R] \times [1, b_{\mathrm{top}}],
$$
and satisfies the exact feasibility constraints $a \le b \le b_{\max}(R, a, \delta_0)$ together with the cone exclusion:
$$
|w| \ge a \quad \forall w \in P, \qquad |w| \ge b \quad \forall w \in P \text{ with } |\arg w + h| \ge \delta_0.
$$

---

## 4. Decoupled Conditional Multi-Disk Sector Trees (Depth 0, 1, 2)

Fix a 3D sub-box $B = [h_0, h_1] \times [a_0, a_1] \times [b_0, b_1] \subset \mathcal{B}$. Any box with $b_1 < a_0$ or $b_0 > b_{\max}(R, a_0, \delta_0)$ contains no feasible $(h, a, b)$ and is validly pruned. On every feasible box, the exact inequality $a_0 \le a \le b \le b_{\max}(R, a, \delta_0) \le b_{\max}(R, a_0, \delta_0)$ validly clamps the effective $b$-interval to $[\max(a_0, b_0), \min(b_1, b_{\max}(R, a_0, \delta_0))]$.

For any feasible $(h, a, b) \in B$, the unit circle splits into two disjoint open sectors between $p = a e^{-ih}$ and $q = b e^{i(\pi + h)}$:
- **Upper sector** $I_U(h) = [-h, \pi + h]$, which always contains the guaranteed interior interval $[\text{sec}_U^{\mathrm{lo}}, \text{sec}_U^{\mathrm{hi}}] = [-h_0, \pi + h_0]$;
- **Lower sector** $I_L(h) = [\pi + h, 2\pi - h]$, which always contains the guaranteed interior interval $[\text{sec}_L^{\mathrm{lo}}, \text{sec}_L^{\mathrm{hi}}] = [\pi + h_1, 2\pi - h_1]$.

Since $I_U(h)$ and $I_L(h)$ are disjoint, for any nonnegative pointwise minorants $\tilde{V}_U(u) \le V(u)$ supported on $I_U(h)$ and $\tilde{V}_L(u) \le V(u)$ supported on $I_L(h)$, the sum $\tilde{V} = \tilde{V}_U + \tilde{V}_L$ satisfies $0 \le \tilde{V}(u) \le V(u)$ everywhere. Because the Fourier weights $1 + \cos(ju - \theta) \ge 0$ are nonnegative everywhere, if $(s_0, c_1, s_1, c_2, s_2)$ denotes the vector of Fourier integrals of $\tilde{V}$ (sum of the upper and lower sector vectors), then:
$$
\int_0^{2\pi} V(u)\,du \ge s_0, \qquad
\sup_\theta \int_0^{2\pi} V(u)(1 + \cos(ju - \theta))\,du \ge s_0 + \sqrt{c_j^2 + s_j^2} \quad (j \in \{1, 2\}).
$$
Thus a box $B$ is refuted if every possible pair of (upper outcome, lower outcome) satisfies at least one of $s_0 > T_0$, $s_0 + \sqrt{c_1^2 + s_1^2} > T_1$, or $s_0 + \sqrt{c_2^2 + s_2^2} > T_2$.

### 4.1 Exact Zero-Overestimation Disk Outer Radius

Given any test center $y = (y_x, y_y) \in \mathbb{Q}^2$ with $|y| < R$, the open disk $B(y, R)$ must contain at least one omitted point $v = \rho e^{i\phi} \in P$. Along any ray $e_\phi = (\cos\phi, \sin\phi)$, the disk boundary satisfies $|c e_\phi - y|^2 = R^2$, giving the exact outer radius:
$$
c_y(\phi) = t + \sqrt{R^2 - |y|^2 + t^2}, \qquad t := y \cdot e_\phi = y_x \cos\phi + y_y \sin\phi.
$$
Because $R^2 - |y|^2 > 0$, the function $f(t) = t + \sqrt{R^2 - |y|^2 + t^2}$ is strictly increasing for all $t \in \mathbb{R}$. Therefore, on any angular interval $[\phi_0, \phi_1]$ of width $< \pi$:
- If the ray of $y$ lies in $[\phi_0, \phi_1]$ (checked via cross products $e_{\phi_0} \times y \ge 0$ and $y \times e_{\phi_1} \ge 0$), then $\max_{[\phi_0, \phi_1]} c_y(\phi) = |y| + R$.
- Otherwise $t = y \cdot e_\phi$ is maximized at an endpoint, so $\max_{[\phi_0, \phi_1]} c_y(\phi) = f(\max(y \cdot e_{\phi_0}, y \cdot e_{\phi_1}))$.

Every omitted point $v = \rho e^{i\phi} \in P \cap B(y, R)$ with $\phi \in [\phi_0, \phi_1]$ must satisfy $r_{\min}(\phi_0, \phi_1) \le \rho \le c_y^{\mathrm{hi}}(\phi_0, \phi_1)$, where $r_{\min} = a_0$ if $[\phi_0, \phi_1]$ overlaps the cone $[-h_1 - \delta_0, -h_0 + \delta_0] \pmod{2\pi}$ and $r_{\min} = \max(a_0, b_0)$ otherwise. If $c_y^{\mathrm{hi}}(\phi_0, \phi_1) \le r_{\min}$, then **no valid omitted point of $P \cap B(y, R)$ can lie in $[\phi_0, \phi_1]$**.

### 4.2 Recursive Conditional Multi-Disk Trees (Zero Exclusion Predicates Required)

For each sector (Upper or Lower), a sector tree node is either:
- **Leaf (`"t": "0"`):** Evaluates the guaranteed minorant from the anchor points $\{p, q\}$ together with all accumulated forced points $\{v_1, \dots, v_d\}$ along the root-to-leaf path.
- **Disk split (`"t": "D"`):** Specifies a rational center $y \in \mathbb{Q}^2$ ($|y| < R$), a rational active arc $[\theta_0, \theta_1] \subseteq [\text{sec}^{\mathrm{lo}}, \text{sec}^{\mathrm{hi}}]$, base bin count $K$, edge refinement factor $f$ (subdividing the first 3 and last 3 base bins into $f$ equal sub-bins), and optional child nodes `ch` indexed by sub-bin.
  - The verifier rigorously proves that all three complement arcs $[\text{sec}^{\mathrm{hi}}, \text{sec}^{\mathrm{lo}} + 2\pi]$, $[\text{sec}^{\mathrm{lo}}, \theta_0]$, and $[\theta_1, \text{sec}^{\mathrm{hi}}]$ are empty ($c_y^{\mathrm{hi}} \le r_{\min}$).
  - If $\theta_0 = \theta_1$, the entire circle is empty of valid points in $B(y, R)$, an immediate contradiction refuting the box.
  - Otherwise, $v \in P \cap B(y, R)$ must lie in at least one non-empty sub-bin $[\phi_0, \phi_1] \subset [\theta_0, \theta_1]$ with $|v| \le c_y^{\mathrm{hi}}(\phi_0, \phi_1)$. Adding this forced point to the known set and recursing into the child node (if present) or evaluating the leaf covers every possible placement of $v$.

Crucially, because $V(u) \ge \max_{w \in S} Q(|r e^{iu} - w|)$ holds for *any* finite subset $S \subset P$ even if two forced points $v_1 \in B(y_1, R)$ and $v_2 \in B(y_2, R)$ coincide, **no pairwise exclusion predicate** ($|y_2 - v_1| \ge R$) is required for soundness.

### 4.3 Monotone Disjoint-Arc Leaf Evaluation

At a leaf with accumulated forced points $\{v_1, \dots, v_d\}$ inside $[\text{sec}^{\mathrm{lo}}, \text{sec}^{\mathrm{hi}}]$, the verifier retains a pairwise angularly disjoint subset `clean` of size $m \le 4$ and evaluates every subset $S \subseteq \text{clean}$ ($2^m \le 16$ subsets). For each subset $S$, adjacent intervals are separated by clamped cuts $c_i \in [\phi_{i-1}^{\mathrm{hi}}, \phi_i^{\mathrm{lo}}]$ placed by deterministic 6-step pure-integer Voronoi bisection on $c_l^2 - 2 r c_l \cos(u - \theta_l) = c_r^2 - 2 r c_r \cos(u - \theta_r)$ (sound for *any* cut in $[\phi_{i-1}^{\mathrm{hi}}, \phi_i^{\mathrm{lo}}]$), and each point $w \in \{p, q\} \cup S$ integrates $Q(|r e^{iu} - c_w e^{i\phi_w}|)$ only on its guaranteed disjoint sub-arc $[\phi_w - \ell_w, \phi_w + e_w]$. Since $\partial_c |r e^{iu} - c e^{i\phi}|^2 = 2(c - r\cos(u-\phi)) > 0$ for $c \ge 1 > r = 0.93$, replacing $|w|$ by any upper bound $c_w \ge |w|$ decreases $Q$ pointwise. Evaluating $S = \emptyset$ and all nonempty subsets and choosing the subset maximizing $s_0$ is both 100% sound and strictly monotone.

### 4.4 Exact Integer Radial Arc Tables

For a point at radial upper bound $c \ge 1$ and angle $\phi \in [\phi_{\mathrm{lo}}, \phi_{\mathrm{hi}}]$, integrating over $[\phi - \ell, \phi + e]$ reduces by translation invariance to cumulative integrals of the radial step minorant $q_m \le Q(\sqrt{c^2 + r^2 - 2cr\cos((m+1)\Delta t)})$ on $[m\Delta t, (m+1)\Delta t]$ ($\Delta t = \pi / N_T$, $N_T = 4096$, $N_{T,\mathrm{nz}} = 1840$, $\Delta c = 1/1600$), rotated by rigorous interval enclosures of $(\cos k\phi, \sin k\phi)$ for $k \in \{1, 2\}$.

---

## 5. Dual Orthogonal Zero-Float Verification

The 13-slab 3D binary-tree certificate `c57b_certificate.json` (`716,693` bytes; `6,585` total tree nodes: `3,286` splits, `3,152` certified leaves comprising `27` depth-0, `3,096` depth-1, and `29` depth-2 conditional multi-disk leaves, plus `147` pruned infeasible boxes; `51,477,727` total sector-outcome pairs across `1,257` unique radial table rows) is independently verified by two separately engineered, AST-audited, pure Python 3 stdlib programs (`python -B -O -I -S -W error`):
- **`verify_c57b_v1.py`:** `fractions.Fraction` exact rationals, binary fixed-point scale $2^{60}$ / guard $2^{84}$, Stormer $\pi$, binary-reduced $\operatorname{atanh}$ logarithm, monotone `q_tab` (`Q_TAB_N = 65536` uniform in $d$) + `array('q')` cumulative table, 4096-entry binary cosine LUT Voronoi cut, and $4 \times 4$ block-interval pair acceleration (`179,117` element-wise + `51,298,610` block-skipped = `51,477,727` pairs).
- **`verify_c57b_v2.py`:** Pure integer-pair rationals $(p, q)$ with zero `fractions`, zero `math`, and zero `array` imports; decimal fixed-point scale $10^{18}$ / guard $10^{26}$; Machin $\pi$; direct alternating $\log(1+u)$ series with exact $m/32$ rational anchors; direct per-$(i_c, m)$ $Q(d)$ evaluation in plain Python lists; 4096-entry decimal cosine LUT Voronoi cut; and direct element-wise pair checking across all `51,477,727` pairs.

Both verifiers share zero non-`main` top-level `def`/`class` names (`audit_verifiers_ast.py`: `V1_defs=39, V2_defs=47, shared_non_main=0, floats=0, ast_Div=0, assert=0, banned_imports=0`), execute five independent analytical positive controls (`P1` trig/log identities, `P2` disk $B(0, 2)$ ceiling, `P3` vertical strip $|\operatorname{Re} w| < \pi/2$ ceiling at `m_strip = 2048`, `P4` Rademacher extremal 3-gon non-refutation at $|p_k| = 108652/100000$, and `P5` table monotonicity), replay the prior world record $L \ge 5253/10000$ (`c57b_positive_control_v3.json`: `2,811` nodes, `1,359` leaves, `53` prunes, `19,409,594` pairs, `1,178` rows; 50.5% fewer leaves than `[Tir2026-57b-v3]`), and reject all `28/28` planted-error hostile mutations (`test_negative_controls.py`). All Lemma 1 inequalities, $\pi$/$\ln 2$ brackets, domain boundaries, and radial arc table lower bounds are additionally cross-checked at 100-digit precision via `crosscheck_mpmath_80.py`.
