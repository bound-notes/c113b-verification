# Conditional Step-2 Increment Proof for the 3D Longest-Internal-Edge Term

> **Status**: **Unrefereed Conditional Computer-Assisted Candidate**.  
> **Scope**: This note proves **only** (i) the uniform cellwise cosine lower bounds $(u_{\mathrm{ex}}, v_{\mathrm{ex}})$ in physical real units on the fixed 3D longest-internal-edge grid of public submission `#1691` (commit `1c5c59b`, catalogue problem `113b`), and (ii) their unique same-cell replacement of the baseline longest-edge numerator `GAIN[3]`. All other analytic reductions and non-long-edge layers are cited directly from `#1691` (`1c5c59b`); computational outcomes are cited strictly from recorded runs of the three frozen zero-float Python scripts (`verify_matching_lower.py`, `crosscheck_matching_lower.py`, `ledger_check.py`). No script was modified.

---

## 1. Upstream Interface, Physical Cell Weight, and Main Replacement Theorem

In the geometric formulas, $D$ denotes a radial distance. A cell label $c$ in a subscript or function argument is distinct from the fixed parameter $c=33/50$. See also the [numerical checks](AUDIT.md).

Fix dimension $d = 3$ and real parameters $(a, c) = (3/4, 33/50)$ (integer percentages `a_pct = 75`, `c_pct = 66`), fixed-point scale $U = 10^8$, and common ledger denominator $10^{17}$. We adopt from `#1691` (`1c5c59b`, `LONG_EDGE.md` §§1–5, `TRIANGLE.md`, `gain.py`, `verify.py`) the grid of boxes ($1 \le ri < n$, $0 \le ti < n$; omitting $t > 2$ and $\rho \in [0, \lfloor U/n \rfloor / U)$) with exact floored integer-quotient endpoints (`gain.py:106-108`):
$$r = \frac{\lfloor ri\,U/n \rfloor}{U}, \quad R = \frac{\lfloor (ri + 1)U/n \rfloor}{U}, \quad t_0 = \frac{\lfloor 2U\,ti^2/n^2 \rfloor}{U}, \quad T = \frac{\lfloor 2U\,(ti + 1)^2/n^2 \rfloor}{U},$$
and radial subcells $D \in [l, h]$ partitioned by `radius_cells(B_{x,-}, C_{x,-}, j)` into core bins $[1, C_{x,-}]$ and shell bins $[C_{x,-}, B_{x,-}]$ whenever $B_{x,-} > 1$.

**Upstream Premise U1 (Cellwise Continuous-to-Uniform Reduction, `LONG_EDGE.md` §§1–5, `TRIANGLE.md`)**: On each non-degenerate subcell $c = (ri, ti, \text{is\_core}, \text{idx})$ spanning $[r, R] \times [t_0, T] \times [l, h]$, bounding the continuous orientation factor pointwise by uniform cellwise lower bounds $(A_c^{\mathrm{phys}}, u_c^{\mathrm{phys}}, v_c^{\mathrm{phys}})$ and integrating against the dimensionally exact physical cell weight (cost per point, dimensionless: downward-rounded unit-ball factor $v_3^{-1/3} = (3/(4\pi))^{1/3}$ times normalized $d(\rho^3)\,dt\,d(D^3)$ times the dimensionless shape-3 Gamma/exponential rate bound $q_{\mathrm{rate},c} \ge 0$ of `LONG_EDGE.md` §4) yields
$$\mathrm{GAIN}(u^{\mathrm{phys}}, v^{\mathrm{phys}}) := \sum_{c} w_{\mathrm{phys},c}\, K_{3\mathrm{D}}\!\left(A_c^{\mathrm{phys}},\, u_c^{\mathrm{phys}},\, v_c^{\mathrm{phys}}\right), \qquad w_{\mathrm{phys},c} := \left(\frac{3}{4\pi}\right)^{1/3}(R^3 - r^3)(T - t_0)(h^3 - l^3)\, q_{\mathrm{rate},c},$$
where $K_{3\mathrm{D}}(s, t, u) := \mathbb{P}(Y\cdot Z \le s,\; Y\cdot e \le t,\; Z\cdot e \le u)$ for i.i.d. uniform $Y, Z, e \in \mathbb{S}^2$. The baseline choice (`gain.py`, `gain3.json`) uses $(u_{\mathrm{gast},c}/U, v_{\mathrm{gast},c}/U)$ and `fp_angular_3d`, giving the integer numerator `GAIN[3] = 11402912939705` over denominator $D = 10^{17}$ (i.e., `GAIN[3] / 10^17`, with `52,471` positive cells on `72x44x24`).

**Upstream Premise U2 (Ledger Role of `GAIN[3]`, `verify.py:table()`, `LONG_EDGE.md` §3)**: In `1c5c59b`, `COVER[3] = 320580205232090` (over $10^{17}$) bounds the first term $e^{-\lambda\Psi}$ while `GAIN[3] = 11402912939705` (over $10^{17}$) bounds the distinct second term $\lambda e^{-\lambda\Psi}\int_S e^{-\lambda q(p)}\,dp$ of $P_{\mathrm{new}} \ge e^{-\lambda\Psi} + \lambda e^{-\lambda\Psi}\int_S e^{-\lambda q(p)}\,dp$ (without claiming event disjointness between `COVER[3]` and `GAIN[3]`). In `verify.py:table()`, `COVER[3]` is retained and combined with `GAIN[3]` once as $(\mathrm{COVER}[3] + \mathrm{GAIN}[3]) / 10^{17}$ inside
$$S_{\mathrm{dir}}^{\mathrm{old}} = v + \mathrm{pair} + \frac{\mathrm{COVER}[3]}{10^{17}} + \frac{\mathrm{GAIN}[3]}{10^{17}}.$$
Step 0 (`GAIN[3] / 10^17`) and Step 2 (`GAIN_step2 / 10^17`) are **old and new lower-bound choices for that same longest-edge summand**, while `COVER[3]` is retained untouched as its own distinct term. Thus replacing `GAIN[3]` **uniquely once** by `GAIN_step2` gives
$$S_{\mathrm{dir}}^{\mathrm{new}} = S_{\mathrm{dir}}^{\mathrm{old}} - \frac{\mathrm{GAIN}[3]}{10^{17}} + \frac{\mathrm{GAIN}_{\mathrm{step2}}}{10^{17}}.$$

---

## 2. Proof of the Uniform Cellwise Cosine Lower Bounds (Real Units)

On a box $\rho \in [r, R]$, $t \in [t_0, T]$ ($0 < r \le R \le 1$, $0 \le t_0 \le T$) and subcell $D \in [l, h]$ ($1 \le l < h \le B_{x,-}$), `LONG_EDGE.md` §2 defines in physical real units:
$$Y(\rho) = \min\!\left(c,\, \frac{1 + a - a\rho}{2}\right), \quad \sigma(\rho) = 1 - \frac{\rho}{2} - Y(\rho), \quad m_x = \frac{\rho}{2} + [t - \sigma(\rho)]_+, \quad m_z = Y(\rho) + t,$$
$$b_i = 2 m_i - a r_i, \quad C_i = \max(1, 2 m_i), \quad B_i = \max\!\left(C_i,\, \min\!\left(\frac{m_i}{1 - c},\, \frac{b_i}{1 - a}\right)\right),$$
$$A_i(D) = \min\!\big(B_i,\, \max(C_i,\, \min(m_i + cD,\, b_i + aD))\big) \qquad (r_x = \rho,\; r_z = 1).$$

### 2.1 Box Corner Monotonicity and Integer Encoding Match

Because $1 - \rho/2 - Y(\rho) = \max(1 - c - \rho/2,\; (1 - a)(1 - \rho)/2)$ is strictly decreasing in $\rho$:
- $m_x(\rho, t)$ and $b_x(\rho, t) = (1 - a)\rho + 2[t - \sigma(\rho)]_+$ are continuous, strictly increasing in $\rho$, and nondecreasing in $t$.
- $m_z(\rho, t) = Y(\rho) + t$ and $b_z(\rho, t) = 2 Y(\rho) - a + 2t$ are continuous, **nonincreasing** in $\rho$ (strictly decreasing only for $\rho > (1 + a - 2c)/a = 43/75$), and increasing in $t$.

Hence, over $[r, R] \times [t_0, T]$, $m_x, b_x, C_x, B_x$ attain their lower/upper extrema at $(r, t_0)$ and $(R, T)$, whereas $m_z, b_z, C_z, B_z$ attain their lower/upper extrema at $(R, t_0)$ and $(r, T)$ (`LONG_EDGE.md` §5, `TRIANGLE.md`). Writing subscript $+$ for these upper-corner bounds gives, for all $(\rho, t) \in [r, R] \times [t_0, T]$:
$$C_{i,-} \le C_i(\rho, t) \le C_{i,+}, \qquad B_{i,-} \le B_i(\rho, t) \le B_{i,+}, \qquad A_i(\rho, t, D) \le R_{\mathrm{ex},i}(D),$$
where the $\rho, t$-independent continuous outer envelope is
$$R_{\mathrm{ex},i}(D) := \max\!\Big(D,\; \min\!\big(B_{i,+},\, \max(C_{i,+},\, \min(m_{i,+} + cD,\, b_{i,+} + aD))\big)\Big). \tag{1}$$

*(Fixed-point alignment with `gain.py:56-69`)*: Keeping integer percentage parameters `a_pct = 75, c_pct = 66` distinct from real $(a, c) = (3/4, 33/50)$, and integer side lengths $h_i$ at scale $U$ ($h_i = R_i$ for physical $r_x = \rho$, $h_i = U$ for physical $r_z = 1$) distinct from physical $r_x, r_z$:
- `v` encodes $m \in \{m_x, m_z\}$ at scale $200 U$, so $m = v / (200 U)$;
- `e = v - a_pct * h_i` satisfies $200 U\cdot m - (100 a)\cdot (U r_i) = 100 U\cdot(2m - a r_i) = 100 U\cdot b_i$, so $b = e / (100 U)$;
- `C = max(U, div(v, 100))` and `B = max(C, min(div(v, 200 - 2*c_pct), div(e, 100 - a_pct)))` encode $C_i$ and $B_i$ at scale $U$.
Using upper-corner inputs with upward integer rounding (`ceil_div`) yields valid real upper-corner parameters $(m_{i,+}, b_{i,+}, C_{i,+}, B_{i,+})$.

### 2.2 Uniform Reduction of $(u_{\mathrm{true}}, v_{\mathrm{true}})$ and $A_{\mathrm{true}}$ to 1D Functions of $D$

**Proposition 1 (Uniform Cellwise Domination).** *For all $(\rho, t, D) \in [r, R] \times [t_0, T] \times [l, h]$:*
1. $u_{\mathrm{true}}(\rho, t, D) := \dfrac{\rho^2 + D^2 - A_x(\rho, t, D)^2}{2\rho D} \;\ge\; f(D) := \dfrac{r^2 + D^2 - R_{\mathrm{ex},x}(D)^2}{2 r D}$,
2. $v_{\mathrm{true}}(\rho, t, D) := \dfrac{1 + D^2 - A_z(\rho, t, D)^2}{2 D} \;\ge\; g(D) := \dfrac{1 + D^2 - R_{\mathrm{ex},z}(D)^2}{2 D}$,
3. $A_{\mathrm{true}}(\rho, D) := \dfrac{1 + \rho^2 - L(\rho, t, D)^2}{2\rho} \;\ge\; \dfrac{1 + r^2 - L_{\max}^2}{2 r} \;\ge\; \dfrac{A_c}{U}$, where $L(\rho, t, D) = 1 + [m_x(\rho, t) - M(\rho, D)]_+$, $M(\rho, D) = \max\!\big((1 - c)D,\, ((1 - a)D + a\rho)/2\big)$, and
   $$L_{\max} := 1 + \left[m_{x,+} - \max\!\left((1 - c)l,\; \frac{(1 - a)l + a r}{2}\right)\right]_+ \;\ge\; 1.$$

*Proof.*
- **(2)**: Since $2 D$ is independent of $(\rho, t)$ and $A_z(\rho, t, D) \le R_{\mathrm{ex},z}(D)$, (2) follows immediately.
- **(1)** (two-step envelope argument; does **not** assert monotonicity of $u_{\mathrm{true}}$ in $\rho$): Write $\Phi(\rho, R; D) := (\rho^2 + D^2 - R^2)/(2\rho D)$. First, at fixed $(\rho, D)$, $0 < A_x(\rho, t, D) \le R_{\mathrm{ex},x}(D) \implies \Phi(\rho, A_x(\rho, t, D); D) \ge \Phi(\rho, R_{\mathrm{ex},x}(D); D)$. Second, because $R_{\mathrm{ex},x}(D)$ is **independent of $\rho$** and satisfies $R_{\mathrm{ex},x}(D) \ge D$ by the outer $\max(D, \cdot)$ in (1),
  $$\frac{d}{d\rho}\,\Phi\!\big(\rho, R_{\mathrm{ex},x}(D); D\big) = \frac{\rho^2 + R_{\mathrm{ex},x}(D)^2 - D^2}{2\rho^2 D} \;\ge\; \frac{\rho^2}{2\rho^2 D} = \frac{1}{2D} \;>\; 0,$$
  so $\Phi(\rho, R_{\mathrm{ex},x}(D); D) \ge \Phi(r, R_{\mathrm{ex},x}(D); D) = f(D)$.
- **(3)**: On $[r, R] \times [t_0, T] \times [l, h]$, $m_x(\rho, t) \le m_{x,+}$ and $M(\rho, D) \ge \max((1 - c)l,\; ((1 - a)l + ar)/2)$ (both arguments of $\max$ increase in $D$ and the second increases in $\rho$). Since $x \mapsto [x]_+$ is nondecreasing and nonnegative,
  $$0 \;\le\; [m_x(\rho, t) - M(\rho, D)]_+ \;\le\; \left[m_{x,+} - \max\!\left((1 - c)l,\; \frac{(1 - a)l + a r}{2}\right)\right]_+,$$
  so $1 \le L(\rho, t, D) \le L_{\max}$. Matching `gain.py:125` verbatim at scales $U$ and $200 U$ (with $X_i = 200 U\, m_{x,+}$, $l_i = U l$, $r_i = U r$),
  $$\mathrm{req}_i := U + \max\!\left(0,\; \left\lceil \frac{X_i - \max((200 - 2 c_{\mathrm{pct}})l_i,\; (100 - a_{\mathrm{pct}})l_i + a_{\mathrm{pct}} r_i)}{200} \right\rceil\right) \;\ge\; U \cdot L_{\max} \;\ge\; U.$$
  Since $(1 + \rho^2 - L^2)/(2\rho)$ decreases in $L > 0$, setting $L_{\mathrm{req}} := \mathrm{req}_i / U \ge L_{\max} \ge 1$ gives $A_{\mathrm{true}}(\rho, D) \ge (1 - L_{\mathrm{req}}^2 + \rho^2)/(2\rho)$; because $L_{\mathrm{req}} \ge 1$, its $\rho$-derivative $(\rho^2 + L_{\mathrm{req}}^2 - 1)/(2\rho^2) > 0$, so the minimum over $\rho \in [r, R]$ is at $\rho = r = r_i / U$. Exact floor division at `gain.py:126`,
  $$\frac{A_c}{U} := \frac{1}{U}\left\lfloor \frac{r_i^2 + U^2 - \mathrm{req}_i^2}{2 r_i} \right\rfloor \;\le\; \frac{r_i^2 + U^2 - \mathrm{req}_i^2}{2 r_i U} = \frac{1 + r^2 - L_{\mathrm{req}}^2}{2 r} \;\le\; \frac{1 + r^2 - L_{\max}^2}{2 r} \;\le\; A_{\mathrm{true}}(\rho, D),$$
  rounds toward $-\infty$ for both positive and negative numerators $r_i^2 + U^2 - \mathrm{req}_i^2$. $\square$

### 2.3 Exact Continuous Minimization Over $D \in [l, h]$ and Conservative Rounding

**Proposition 2 (All Internal Breakpoints, Interior Extrema, and Conservative Rounding).** *For $L \in \{r, 1\}$ ($\rho_{\mathrm{den},i} = L U \in \{r_i, U\}$) and $F(D) := (L^2 + D^2 - R_{\mathrm{ex}}(D)^2)/(2 L D)$ on $[l, h]$ ($0 < l \le h$):*
1. *$R_{\mathrm{ex}}$ in (1) is continuous, strictly positive, nondecreasing, and piecewise affine with slopes in $\{0, \frac{33}{50}, \frac{3}{4}, 1\} \subset [0, 1]$. Every slope discontinuity in $(l, h)$ is one of the $\binom{5}{2} - 1 = 9$ pairwise intersections of $\{C, B, D, m + cD, b + aD\}$:*
   $$\mathcal{K} = \left\{C,\; B,\; \frac{m}{1 - c},\; \frac{b}{1 - a},\; \frac{C - m}{c},\; \frac{B - m}{c},\; \frac{C - b}{a},\; \frac{B - b}{a},\; \frac{m - b}{a - c}\right\}.$$
   *Sorting the deduplicated set $\{l, h\} \cup (\mathcal{K} \cap (l, h))$ into $x_0 < x_1 < \dots < x_q$ partitions $[l, h]$ into closed pieces $[x_k, x_{k+1}]$ (with $\{x_0\} = \{l\}$ if $l = h$) on each of which $R_{\mathrm{ex}}(D) \equiv \alpha + \beta D$.*
2. *On each piece $[x_0, x_1]$, $F'(D) = \frac{(1 - \beta^2) - (L^2 - \alpha^2)/D^2}{2L}$ and $F''(D) = \frac{L^2 - \alpha^2}{L D^3}$, giving **three** exhaustive exact-rational cases:*
   - *(i) $L^2 - \alpha^2 \le 0$: $F'(D) > 0$ on $(x_0, x_1)$, min at $x_0$;*
   - *(ii) $\beta = 1$ and $L^2 - \alpha^2 > 0$: $F(D) = (L^2 - \alpha^2)/(2 L D)$ is strictly decreasing, min at $x_1$;*
   - *(iii) $0 \le \beta < 1$, $\Delta := L^2 - \alpha^2 > 0$, $\omega := 1 - \beta^2 > 0$: min at $x_0$ if $x_0^2 \omega \ge \Delta$, min at $x_1$ if $x_1^2 \omega \le \Delta$, and otherwise unique strict interior minimum at $d_0^* = \sqrt{\Delta/\omega} \in (x_0, x_1)$ with exact value $F(d_0^*) = (\sqrt{\Delta\omega} - \alpha\beta)/L$.*
3. ***Conservative outward integer rounding at scale $U = 10^8$***:
   - *At every exact rational endpoint $x \in \{x_0, \dots, x_q\}$, $F(x) \in \mathbb{Q}$ is evaluated in exact rational arithmetic and rounded **downward** via exact integer floor division $c_x := \lfloor U\cdot F(x) \rfloor \le U \cdot F(x)$ (valid for both positive and negative values).*
   - *In case (iii) with $x_0^2 \omega < \Delta < x_1^2 \omega$, every real grid cell satisfies $\alpha\beta \ge 0$ (trivially for $\beta = 0$; for $\beta \in \{c, a\}$, $m_x \ge \rho/2 > 0$, $m_z \ge 1/2 > 0$, $b_x \ge (1 - a)\rho > 0$, $b_z \ge 1 - a > 0$, also asserted at runtime in `verify_matching_lower.py`). Rounding the square root **down** via $s := \operatorname{isqrt}(\lfloor U^4 \Delta\omega \rfloor) \le U^2\sqrt{\Delta\omega}$, rounding the subtracted nonnegative product $\alpha\beta$ **up** via $p_{\mathrm{hi}} := \lceil U^2\alpha\beta \rceil \ge U^2\alpha\beta$, and flooring the quotient by $\rho_{\mathrm{den},i} = L U > 0$ gives*
     $$c_{\mathrm{int}} := \left\lfloor \frac{s - p_{\mathrm{hi}}}{\rho_{\mathrm{den},i}} \right\rfloor \;\le\; \frac{U^2(\sqrt{\Delta\omega} - \alpha\beta)}{L U} = U \cdot F(d_0^*),$$
     *which is conservative for both positive and negative numerators $s - p_{\mathrm{hi}}$ because integer floor division rounds toward $-\infty$.*
   - *Taking $(u_{\mathrm{ex},c}, v_{\mathrm{ex},c})$ as the minimum of $\{c_x\} \cup \{c_{\mathrm{int}}\}$ yields $u_{\mathrm{true}} \ge u_{\mathrm{ex},c}/U$ and $v_{\mathrm{true}} \ge v_{\mathrm{ex},c}/U$ on the entire cell. Because $R_{\mathrm{ex}}(D) \ge D$, $L \le 1$, and $D \ge 1$, $F(D) \le L/(2D) \le 1/2 < 1$, so $(u_{\mathrm{ex},c}, v_{\mathrm{ex},c}) \le U$ (also checked at runtime).*

The baseline bounds $(u_{\mathrm{gast},c}, v_{\mathrm{gast},c})$ are inherited directly from upstream `#1691` (`1c5c59b`, `gain.py:122-124`, `LONG_EDGE.md` §5). Both $(u_{\mathrm{gast},c}/U, v_{\mathrm{gast},c}/U)$ and $(u_{\mathrm{ex},c}/U, v_{\mathrm{ex},c}/U)$ are valid cellwise lower bounds on the same cell's continuous cosines.

**Numerical Cross-Check of Candidate Targets (Route 2C, `crosscheck_matching_lower.py`)**: As a numerical cross-check of the kink-enumeration + `isqrt` candidate generator, `verify_cos_min_bnb_int` checks $\min_{D\in[l,h]} F(D) \ge \mathrm{target}/U$ via pure-integer monotone interval branch-and-bound with exact rational splitting at the 9 breakpoints $\mathcal{K}$ and rational quadratic discriminant $B_q^2 \le A_q C_q$ on breakpoint-free leaves (homogeneous evaluation over $200 U q$; zero derivatives, zero `sqrt`/`isqrt`). In the recorded runs, Route 2C returned `True` on 100% of subcells (`5,355/5,355` on `24x18x12`, `101,466/101,466` on `72x44x24`) and rejected inflated `+1-ULP` targets across all 16 standalone B&B controls.

---

## 3. Pointwise-Maximum Angular Replacement, Unit Constant Rounding, and $10^{94}$ Origin

1. **Validity of the pointwise maximum**: The fixed-point lower-bound evaluator `fp_angular_3d` (`gain.py:13-30`, `triple.py:38-56`) is not guaranteed to be monotone in $(u, v)$, and the recorded runs log `step_dip_cells = 1` on `24x18x12` and `step_dip_cells = 31` on `72x44x24` where `f_new < f_pub`. Because **both** $f_{\mathrm{pub}}(c)/U$ (evaluated at $(A_c/U, u_{\mathrm{gast},c}/U, v_{\mathrm{gast},c}/U)$) and $f_{\mathrm{new}}(c)/U$ (evaluated at $(A_c/U, u_{\mathrm{ex},c}/U, v_{\mathrm{ex},c}/U)$) are valid lower bounds on $K_{3\mathrm{D}}(A_{\mathrm{true}}, u_{\mathrm{true}}, v_{\mathrm{true}})$ over the **same** cell $c$, their maximum
   $$f_{\mathrm{step2}}(c) := \max\!\big(f_{\mathrm{pub}}(c),\; f_{\mathrm{new}}(c)\big)$$
   is unconditionally a valid lower bound on the same cell $c$ and never falls below $f_{\mathrm{pub}}(c)$.
2. **Same-cell 4-class partition**: On the exact same subcell $c$ and weight $w_{\mathrm{phys},c}$, each checked subcell enters **exactly one** of four disjoint classes:
   - `zero` ($f_{\mathrm{pub}} = f_{\mathrm{step2}} = 0$): contributes $(0, 0)$. *(The frozen scripts compute $q_{\mathrm{rate},c}$ and assert positivity only when $f_{\mathrm{pub}} > 0$ or $f_{\mathrm{step2}} > 0$; on zero-contribution cells, $q_{\mathrm{rate},c} \ge 0$ holds analytically and multiplies `0`.)*
   - `non_rescued_pos` ($f_{\mathrm{pub}} > 0 \implies f_{\mathrm{step2}} \ge f_{\mathrm{pub}} > 0$): replaces the old credit $w_{\mathrm{phys},c} f_{\mathrm{pub}}(c)/U$ **once** by $w_{\mathrm{phys},c} f_{\mathrm{step2}}(c)/U$.
   - `rescued_fp_ver` ($f_{\mathrm{pub}} = 0 < f_{\mathrm{step2}}$, certified by the primary zero-float $K_{3\mathrm{D}}$ audit): contributes $(0, w_{\mathrm{phys},c} f_{\mathrm{step2}}(c)/U)$.
   - `rescued_fp_unp` ($f_{\mathrm{pub}} = 0 < f_{\mathrm{step2}}$, uncertified by the primary audit): strictly reverts to `0` in `FP_ONLY`.
   The `35` cells tracked in `diff3pt_list` on `72x44x24` are **not** zeroed out; each remains in its normal class above with its full Step-2 credit $f_{\mathrm{step2}}(c)$, while only the extra diagnostic 3-point increment $\max(0, f_{\mathrm{env}} - f_{\mathrm{step2}})$ is omitted (`0` extra credit) from `FP_ONLY`.
3. **Downward rounding of the unit-ball constant and origin of $\mathrm{DEN\_RAW} = 10^{94}$**: In `gain.py:102`, the constant $v_3^{-1/3} = (3/(4\pi))^{1/3}$ is rounded **downward** at scale $U = 10^8$ via the integer cube root
   $$\frac{\mathrm{UNIT\_3D}}{U} := \frac{\operatorname{icbrt}\!\big(\lfloor 3 U^4 / (4\cdot PH) \rfloor\big)}{U} \;\le\; \left(\frac{3}{4\pi}\right)^{1/3} \qquad (PH = 314159266 > \pi U).$$
   Multiplying the five fixed-point integer factors for each cell—`UNIT_3D` (scale $U$), `rt_mass` $= (R_i^3 - r_i^3)(T_i - t_i)$ (scale $U^4$), `dvol` $= h_i^3 - l_i^3$ (scale $U^3$), `f` (scale $U$), and `w_i` (scale $S = 10^{22}$)—produces raw integers at exact scale $U \cdot U^4 \cdot U^3 \cdot U \cdot S = S \cdot U^9 = 10^{22} \cdot 10^{72} = 10^{94} = \mathrm{DEN\_RAW}$. For each bucket (`core`, `shell`), the unrounded raw integer totals satisfy $\mathcal{T}_{\mathrm{FP}} = \mathcal{T}_0 + \Delta_{\mathrm{nr}} + M_{\mathrm{ver}}$ identically, with `core_floor` and `shell_floor` floored separately via $\lfloor \mathcal{T}_{\mathrm{FP}} \cdot 10^{17} / 10^{94} \rfloor$ and `increment_floor` floored once after summing both raw totals.

---

## 4. Recorded Computational Summary, Numerical Cross-Check, and Open Boundaries

- **Small control grid `24x18x12`** (`5,355` subcells, `2,188` Step-0 cells, `1` dip, `15` rescued): Primary verifies `14/15` rescued cells; on `(23, 21, False, 7)` ($l_i, h_i = 463950162, 479677286$, $r_i, R_i = 95833333, 100000000$, $t_i, T_i = 153125000, 168055555$, $f_{\mathrm{new}} = 570$), primary's `FP_TABLE` Riemann $Q_2(z)$ audit ($N = 32{,}768$) yields **lower bound** `fp_lo = 568 < 570` (strictly a Riemann lower bound, not the true value; the secondary cross-check's $W = 10^{16}$ spherical-triangle and 1D lens routes both return $\ge 570$). Primary excludes this cell from `FP_ONLY` (`2,202` cells, `4836383359981 / 10^17`); the secondary cross-check checks `2,203` (`4836383362499 / 10^17` = primary `step2_full`).
- **Target grid `72x44x24`** (`101,466` subcells; secondary cross-check combined across 3 disjoint slices `[1, 33) [33, 54) [54, 72)`): Aggregate counts (`48,828` zero, `52,471` non-rescued positive, `167/167` rescued verified by primary at max $N = 2{,}048$ and checked by secondary Routes 2A and 2B, `0` unproved, `31` dips protected), Step-0 floors (`2116329999716` core, `9286582939989` shell, `11402912939705` inc matching `gain3.json`), Step-2 `FP_ONLY` = `full` floors (`2195164869860` core, `9378705003849` shell, `11573869873710` inc $/10^{17}$), and all unrounded raw partition sums (stored under different JSON field names: `raw_tot_step0`, `raw_delta_nonresc`, `raw_mass_fp_ver`, `raw_mass_fp_unp`, `raw_tot_step2_fp_only` in primary vs. `raw_tot0`, `raw_delta_nr`, `raw_mass_fpv`, `raw_mass_fpu`, `raw_tot_fp` in secondary) match identically.
- **Ledger reconciliation (`ledger_check.py`, arithmetic reconciliation only)**: Single replacement of `GAIN[3] = 11402912939705` by `GAIN_step2 = 11573869873710` (over $10^{17}$) in `verify.py:table()` gives $S_{\mathrm{dir}}^{\mathrm{new}} = 29974830952487399554509321008401169 / 10^{35}$, 12-decimal floor **`0.299748309524`** (vs. `0.299746599955`).

**Role of the Secondary Script and Shared Assumptions**: `crosscheck_matching_lower.py` is a standalone **numerical cross-check** (not an external review or formal mechanization) sharing the following assumptions and specification elements with `verify_matching_lower.py`: (1) all upstream analytic and computational premises of `#1691` (`1c5c59b`, Premises U1–U2); (2) the mathematical specification of `gain.py`'s box, subcell, shell/rate, $q_i$, $\mathrm{req}_i$, and $A_i$ formulas; (3) the `fp_angular_3d` / `FP_TABLE` reproduction used for $f_{\mathrm{pub}}$ and $f_{\mathrm{new}}$; (4) the candidate cosine target formula (`exact_min_cos_continuous_int` / `_compute_exact_cos_indep`, cross-checked by Route 2C); and (5) aggregate count and pre-rounding sum reconciliation rather than an automated cell-by-cell diff of all `101,466` tuples. Independent external peer review remains required.
