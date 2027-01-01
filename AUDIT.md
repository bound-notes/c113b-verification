# Numerical checks for the three-dimensional matching bound

This addendum supplements the conditional three-dimensional ($d=3$, $a=3/4$, $c=33/50$; integer percentages $a_{\mathrm{pct}}=75$, $c_{\mathrm{pct}}=66$) Step-2 longest-internal-edge proof note. All upstream analytic reductions and non-long-edge ledger constants remain unrefereed upstream premises and are not re-certified here.

## 1. Angular Definitions and Fixed-Point Units

For i.i.d. uniform $Y,Z,e\in\mathbb{S}^2$, define
$$K_{3\mathrm{D}}(s,t,u):=\mathbb{P}(Y\cdot Z\le s,\,Y\cdot e\le t,\,Z\cdot e\le u)=\tfrac{1}{2}\!\int_{-1}^s Q_2(z;t,u)\,dz,$$
where $Q_2(z;u,t):=\mathbb{P}(c\cdot a\le u,\,c\cdot b\le t\mid a\cdot b=z)$ for uniform $c\in\mathbb{S}^2$, and acute cap overlap $\operatorname{ov}(p,q;w):=\mathbb{P}(c\cdot x_1\ge p,\,c\cdot x_2\ge q\mid x_1\cdot x_2=w)$ for $p,q\in[0,1]$ (zero when $p=1$, $q=1$, or $\arccos w\ge\arccos p+\arccos q$). Here $a,b,c$ inside the dot products denote unit vectors. The upstream reduction already incorporates the length weights in the triple term.

Lengths and cosines use scale $U=10^8$, exponential/prefix rates use $S=10^{22}$, the ledger uses denominator $10^{17}$, and raw cell products have scale $\mathrm{DEN\_RAW}=SU^9=10^{94}$.

## 2. Opposite-Sign Subtraction Fix and Post-Fix Records

In a mixed-sign subtraction only one pole is negated, so the dot product becomes $-z$. The overlap subtracted from the smaller cap gives
$$Q_2(z;u,t)=\begin{cases}\frac{1+u}{2}-\operatorname{ov}(-u,t;-z), & u<0\le t\;\;(\text{poles }-a,\,b),\\[3pt] \frac{1+t}{2}-\operatorname{ov}(u,-t;-z), & u\ge 0>t\;\;(\text{poles }a,\,-b).\end{cases}$$
Because $\operatorname{ov}\in[\mathrm{ov}_{\mathrm{lo}}/U,\mathrm{ov}_{\mathrm{hi}}/U]$, any valid lower bound must subtract the **upper** bound $\mathrm{ov}_{\mathrm{hi}}/U$ in both cases. An earlier verifier passed a lower-only flag in these branches, which could overestimate $Q_2$—for example at $(z,u,t)=(0,0,-1/2)$ and its swap $(0,-1/2,0)$, where exact $Q_2=1/8$ was strictly exceeded. The final primary verifier computes two-sided bounds in both branches and rejects the erroneous values on all six counterexamples. The lower-only and two-sided calculations agree on the lower endpoint for all $567$ test triples.

Re-execution of the final verifier on $72\times 44\times 24$ ($101{,}466$ subcells) records zero status flips: all $167$ rescued cells pass with zero unproved cells and zero lower-only mismatches. Only two rescued shell cells invoke the opposite-sign branches ($255$ calls each, $N=256$, scale $U=10^8$):
- **Credited `(24, 34, False, 22)`:** $(A,u,v)=(1{,}673{,}848,-1{,}771{,}039,-99{,}542{,}134)$, target $1{,}808$, post-fix bound $2{,}260\ge 1{,}808$ (pre-fix $2{,}264$).
- **Credited `(25, 33, False, 20)`:** $(A,u,v)=(1{,}298{,}781,-1{,}688{,}123,-99{,}609{,}012)$, target $1{,}126$, post-fix bound $1{,}642\ge 1{,}126$ (pre-fix $1{,}646$).
- **Non-credited diagnostic:** cell `(25, 33, False, 20)` at intermediate three-point envelope $(-1{,}810{,}056,-99{,}610{,}554)$ (target $1{,}168$, post-fix $1{,}577$, pre-fix $1{,}580$). All $35$ diagnostic increments (floored sum $3{,}803/10^{17}$, not exact) are excluded.

## 3. Digamma Constant, Ledger Accounting, and Scope

The primary verifier certifies $\psi(3)=\frac{3}{2}-\gamma\in(0.922784335,0.922784336)$ via two Euler–Maclaurin series ($N=1024,2048$) with separate $\ln 2$ series, proving $\psi(3)>0.922784$. Since the secondary cross-check imports $922{,}784{,}000/10^9$ as a shared constant, $\psi(3)$ certification rests on the primary verifier.

Replacing the published baseline ledger contribution $11{,}402{,}912{,}939{,}705/10^{17}$ once by $11{,}573{,}869{,}873{,}710/10^{17}$ adds $170{,}956{,}934{,}005/10^{17}$, yielding directed total $29{,}974{,}830{,}952{,}487{,}399{,}554{,}509{,}321{,}008{,}401{,}169/10^{35}$ (12-decimal floor $0.299748309524$). Against the baseline interval check, $11{,}573{,}869{,}873{,}710-11{,}403{,}213{,}355{,}194=170{,}656{,}518{,}516$ equals the gap to its integer upper ceiling, while exceeding its unrounded real upper endpoint by strictly more than $170{,}656{,}518{,}516/10^{17}$. For this claim, the ledger was run with the newly computed primary JSON, after checking that every rescued cell on the target grid passed. Always supply that file explicitly.

Finally, matching aggregate counts and raw sums between primary and secondary logs is distinct from cell-by-cell equivalence: the secondary implementation checks all $101{,}466$ cosine targets (interval branch and bound), all $52{,}638$ positive cells ($W=10^{16}$ spherical-triangle check against $\max(f_{\mathrm{pub}},f_{\mathrm{new}})$), and all $167$ rescued cells (1D spherical-lens integration), whereas cross-script reconciliation compares aggregate totals rather than an indexed diff of all $101{,}466$ tuples and shares the grid/rate specification and baseline angular evaluator on non-rescued cells.
