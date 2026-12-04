# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v2.4`, December 4, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex) | **Lean 4.36.0 (`506` audited pure-kernel theorems across 25 modules, CI GREEN):** [`lean/`](lean/)

---

## Main Results (`v2.4` — 506 Pure-Kernel Lean 4 Theorems Across 25 Modules, Wave-15 $\mu = \delta_0$ S+ Endgame, $\theta$-Complete Wall-A $[0.928, 1]$ Closure, Cesàro-$(C, 2)$ Weighted-Fejér, & $n = 11$ Compression!)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

We prove the **fully effective, compactness-free, Dini-free asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**—with explicit polynomial-in-$R_0$ threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** ($R_0 = 1.001\cdot 4^{1/\eta}/\delta$; **$N_0(0.5, 0.5) = 7.85 \times 10^{10}$**, beating $10^{75}$ by **64+ orders of magnitude**!)—compress the remaining origin-collapsing corner $\mu = \delta_0$ via **universal $O(K\log K)$/$O(K)$ trapping and a complete local exterior-angle trichotomy** (zero symmetry!), establish **100%-sharp zero-mean ($a_2 = 0$) inequalities**, prove a **5-line Conformal-Eikonal Convex Univalence Theorem** ($98.74\%$ sharp), a **3-line Fejér–GWS $60^\circ$-Cone Theorem** (with radial-modulated sectors up to $180^\circ$), and an **All-$n$ Cesàro-$(C, 2)$ Weighted-Fejér Theorem**, push unconditional Beat-Goel ($M_n > 2/5$) closures through **ALL $n \le 10$** (+ 9/10 slices & 88.6% of Slice C rim for $n = 11$), **$\theta$-complete ALL-$n$ $\lambda \in [0.928, 1]$** (zero $\alpha_{\mathrm{in}}$ assumption!), **ALL-$n$ $|K_{\mathrm{in}}| \le 4$ globally ($\ge 6$ on $\lambda \le 0.64$, $\ge 7$ on $\lambda \le 0.256$)**, and **parabolic Wall-B $S_2 \le 3.030\lambda^2$**, and machine-verify **506 pure-kernel Lean 4.36.0 theorems across 25 modules** (100% GREEN on CI, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

- **Main Theorem 1 (100% Effective, Compactness-Free Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta \in (0, 1]$, with $R_0 = 1.001\cdot 4^{1/\eta}/\delta$ and explicit threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** (**$N_0(0.5, 0.5) = 7.85 \times 10^{10}$** — **$1.56 \times 10^{28}\times$ smaller** than `v1.6`!), every non-extremal $P \in \mathcal{P}_n$ ($n \ge N_0(\delta, \eta)$) with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$ satisfies $M_n(P) > 1$ strictly. Powered by **Exact-Exponential Rouché Lock 3** ($c_0 = 1.001$), **15-Tier Cantelli–Parseval Zero-Log 2D ACF**, **4-Band $(m_2, m_3)$ Valley Bridge Theorem** ($O(R_0^4 \log R_0)$ exponential lock), **2-Tier AM–GM Linear Containment & Disjoint-Max Case B**, and **Chebyshev-Free $V_{\mathrm{cut}} = 0.55$ Lock 2**.
- **Main Theorem 2 (Universal Subharmonic Gradient Contraction, Conjecture P1 & UHRC):** A self-contained 15-line **2D Alt–Caffarelli–Friedman (ACF) monotonicity proof** establishes $|\nabla g| < 1$ strictly on $\{g < 0\}$ for *arbitrary* compactly supported measures (arbitrary connectivity/topology), unconditionally proving Conjecture (P1) via two-step balayage and weighted logarithmic equilibrium duality, plus the universal harmonic ratio contraction $G_\Omega|\nabla(P_\Omega/G_\Omega)| \le 1$ on arbitrary planar domains $\Omega \ni \infty$.
- **Main Theorem 3 (Uniform Punctured-Disk Dirac Exclusion, $0 < |z_*| \le 1$):** Quantitative $W_2 < 1$ stability (backed by a self-contained all-$n$ centered local ball at $\rho = 1/4$) paired with a rescaled-max $W_1$ stability theorem closes every nonzero Dirac limit $\mu = \delta_{z_*}$ with arbitrary $o(n)$ outliers and zero constant blowup along the critical lens boundary $\{|1 - z_*| = 1\} \setminus \{0\}$.
- **Main Theorem 4 & Twin Sharp Zero-Mean ($a_2 = 0$) Theorems (New in `v2.0`):**
  - Explicit finite-$n$ Lock 3 capacity lower bound $M_n(P) \ge 4^{-\frac{n}{K+1}} \bigl(\frac{\delta\,n}{10(n-1)}\min(|m_1^{(n)}|^{-1},\,\sqrt{6(n-1)})\bigr)^{\frac{K}{K+1}}$ closing all $m_1(\mu) = 0, \mu \neq \delta_0$.
  - **Twin 100%-Sharp Zero-Mean ($a_2 = 0$) Bounds on $\mathbb{D}$:** For every $n \ge 3$ and $a_2 = 0$, $|P'(z)| \ge (1 - |z|^2)^{(n-1)/2}$ and $|\arg P'(z)| \le \frac{n-1}{2}\arcsin(|z|^2)$ (both sharp at $P'(z) = (1 - z^2)^{(n-1)/2}$ for every odd $n \ge 3$), yielding $n r_n \ge U_n := n\int_0^{\sqrt{\sin(\pi/(n-1))}}(1 - t^2)^{(n-1)/2}\,dt \ge U_3 = 2$ ($U_n/\sqrt{n} \to 1.157662$, $+41.4\%$ over `v1.5`), closing **100% of equal-modulus zero-mean polynomials ($M_n \ge U_n \ge 2$) for ALL $n \ge 3$**, dropping the Master Lock 3 benchmark crossing to **$n = 15$** ($n = 6$ via Carathéodory on $S^1$), plus an elementary 3-line induction $|e_{m-1} + e_m| \le 1 - |e_m|^2$ closing unconstrained all-$P$ zero-mean for **$n = 3, 4, 5, 6, 7$** ($M_7 \ge \frac{178}{105} > 1$).
- **Origin-Corner $\mu = \delta_0$ `v2.4` S+ Endgame (7 New Pure-Analysis Theorems):**
  1. **Universal $W_{\max}$-Independent $O(K\log K)$ / $O(K)$ Trapping for `(R2-final)` (Zero Symmetry!):** Exact 3-line ratio identity + logarithmic good-circle pigeonhole + Local 2D ACF (`C_loc < 30`) closes **100%** of non-real $360^\circ$ flat ACF-Q ($c_* \in (0, \frac{1}{2}]$) with $|S_1^{(K)}| \le C K/\log K$ (and **all** $|S_1^{(K)}| = o(K)$ on $S^1$/annulus clouds + $O(K/\log K)$ arbitrary escaping outliers; $(\log K)^{1/3}$ on uniform disk!), **100%** of $\sigma = \delta_0$ opposing drift with $\widetilde\Lambda_w \le c/\log K$, plus the exact $S^1$-balayage envelope $d\hat\sigma(\theta) = (1 - 2c_*\cos\theta)\frac{d\theta}{2\pi}$.
  2. **Complete Local Exterior-Angle Trichotomy for `(R3-final)` (Zero Global Symmetry!):**
     - **10-line $360^\circ$ Minimal-Type Entire 2D ACF Rigidity:** Closes all $D_n = O(1), L_n/n \to \infty$ branches (patching the $D_n = O(1)$ V-shape/arc-tip regime).
     - **$\beta_{\max} > \pi$:** Closes **100%** of ALL equilibrium clouds $\omega_E$ with local exterior reflex angle at $0$ (every curved Jordan arc, $240^\circ$–$359^\circ$ horseshoe/crescent/spiral hook, local half-plane asymmetric tree, and fractal dendrite — zero global half-plane assumption!).
     - **$\beta_{\max} < \pi$:** 3-line **Universal Zero-Inverse-Mean Law** ($\int_E \zeta^{-1}\,d\omega_E = 0$ identically for *every* regular compact $0 \in E$, zero symmetry!) closes **100%** of UI sequences on arbitrary $360^\circ$ asymmetric stars/trees/continua ($M_n \to +\infty$).
     - **$\beta_{\max} = \pi$:** Shifted-Chebyshev complex-drift non-vanishing for smooth curved non-real arcs through $0$.
- **All-$n$ Deep Case-2 Beat-Goel ($M_n > 2/5$) Compression (`v2.4` Breakthroughs):**
  - **$\theta$-Complete All-$n$ Wall-A Closure on $\lambda \in [0.928, 1.000]$ & $\theta$-Complete RHP Cone on $[0.750, 1.000]$ (Fixing Wave-14's $\theta \to 0$ Gap!):** Four new elementary all-$n$ lemmas (Modulus-Ordered Prefactor, Atomic-Jump, Exact-$w_0$-Factorization, Sign-Flip-Safe Two-Tier Signed Prefix Dichotomy) with genuine tail integration to $1/\theta$ (including $R_0 = \infty$ on $\theta \in (0, 0.08]$) prove **$M_n(P) > \frac{2}{5}$ unconditionally for ALL $n \ge 2$ and ALL $\lambda \in [0.928, 1.000]$** (`+89.5%` deeper than `[0.962, 1]`, zero $\alpha_{\mathrm{in}}$ assumption!), and certify the $\theta$-complete forbidden RHP cone $|\arg(w_0/c_1)| > 12.5^\circ..36.0^\circ$ across $[0.750, 1.000]$ (replacing Wave 14's fixed-$R_0$ truncation).
  - **Unconditional Degree $n \le 10$ Beat-Goel + $n = 11$ Compression (9/10 Slices + 88.6% Rim + Worst 6D Corner):** Multi-Point Linear-Combination GWS + 1D Affine-Reduction Rouché closes **ALL $n \le 10$ unconditionally** ($M_{10} \ge 0.402$), and for **$n = 11$** closes $K = 1..6$ globally (`>= 0.5428`), Slice A `(7,3)` (`>= 0.4050`, `0.75s`), Slice B `(8,2)` (`>= 0.4050`, `79.4s`), Slice C `(9,1)` for all $|w_3| \le 0.820$ (`>= 0.4020`, `39.3s`), plus `88.6%` of the 4-large-root rim and its worst 6D corner (`6,759` 6D leaves).
  - **Sharp Fejér–GWS Maximality, Radial-Modulated Sectors ($180^\circ$ Limit), & All-$n$ Cesàro-$(C, 2)$ Weighted-Fejér Theorem:** Proves $\overline{D(1,1)}$ is the unique maximal uniform disk for $n G_n$, extends $M_n \ge \frac{1}{2}$ to radial-modulated cones $2\arccos(r/2) \to 180^\circ$ (and centered $120^\circ$ sectors), and proves $\operatorname{Re}\!\left(n\int_0^1 (1-t)^2\prod(1-w_j t)\,dt\right) \ge \frac{1}{2} + \frac{1}{(n-1)(n-2)}$ for ALL $n \ge 3$!
  - **5-Line Conformal-Eikonal Univalence (98.74% Sharp), Full Confluent Hessians, Parabolic Wall-B Closure ($S_2 \le 3.030\lambda^2$), Rebalanced Radial-Lift Dominance, & Upgraded Banded GWS:** $F_{\mathrm{Eik}}(\frac{1}{4.31}, 1) \ge 0.801479$ (Case 1b $> 2.0037\,H$, $S_{\mathrm{in}} > 50.09\%$, Near-Boundary $> 0.5129$); exact full $2(n-2)$-DOF confluent Hessians + shifted operator $H_\gamma$ + outer-weight $L(0,2)$ bridges; non-asymptotic zero-mean $n r_n/H \ge \frac{n}{n-1}\frac{0.9487}{\sqrt{S_2}}$; 6-step parabolic Wall-B $S_2 \le 3.030\lambda^2$; rebalanced radial-lift dominance; and all-$n$ banded GWS closing $|K_{\mathrm{in}}| = 4$ globally, $|K_{\mathrm{in}}| = 5$ on $\lambda \le 0.64$, and $|K_{\mathrm{in}}| = 6$ on $\lambda \le 0.256$.
  - **Strictly Honest Surviving Residuals:** (a) Inside $\mu = \delta_0$: ultra-slow-cancellation $\frac{K}{\log K} \ll |S_1^{(K)}| \ll K$ dense flat ACF-Q + high-drift $\sigma = \delta_0$, and knife-edge $\beta_{\max} = \pi$ non-lattice smooth curved arcs / non-UI $\beta_{\max} < \pi$ / interior half-disk germ slivers; (b) For hypothesis-free all-$n$ Beat-Goel ($M_n > 0.40$): general arbitrary-multiplicity Deep Case 2 with **$n \ge 11$** (for $n = 11$, only $11.4\%$ of Slice C's 6D rim remains), $\theta < 1/4.31$, $n r_n/H > 0.8015$, $|K_{\mathrm{in}}| \ge 5$ globally ($\ge 6$ on $\lambda \le 0.64$, $\ge 7$ on $\lambda \le 0.256$), $S_{\mathrm{in}} > 0.5009\,S_1$, and either Wall B ($\lambda < 0.248$, $3.030\lambda^2 < S_2 \le \theta < 1/4.71$ when $\alpha_{\mathrm{in}} \le 0$) or Wall A ($\lambda \in [0.248, \mathbf{0.928}), \alpha_{\mathrm{in}} > 0$).

---

## Repository Structure

```text
dual-smale-asymptotic/
├── .github/workflows/ci.yml           # Pure-kernel Lean 4.36.0 CI + strict axiom gate
├── lean/                              # 506 pure-kernel Lean 4.36.0 theorems across 25 modules (CI GREEN)
│   ├── DualSmaleAsymptotic/
│   │   ├── Basic.lean                 # Dual Smale quotient, scale invariance, parallel-axis identity
│   │   ├── WeierstrassAndStability.lean # Weierstrass canonical factor, AM-GM tail, lens overlap
│   │   ├── OriginCornerAlgebra.lean   # Small l^1, 1-outlier Fejer identity, 2-outlier antipodal h_20
│   │   ├── CapacityTruncation.lean    # Built-in lemniscate truncation & Lock 3 capacity elimination
│   │   ├── ACFAlgebra.lean            # 2D ACF dead-zone strictness & Maria-split triangle inequality
│   │   ├── GoldenAndBernoulli.lean    # Exact Golden Inequality & Real-Positive Bernoulli Theorem
│   │   ├── CesaroFejerHalfDisk.lean   # Hockey-stick, Cesaro-Fejer & all-n/all-K half-disk theorem
│   │   ├── CenteredLocalBallCore.lean # Self-contained all-n >= 15 centered local ball (rho = 1/4)
│   │   ├── EffectiveLockCore.lean     # Upgraded W2 Lock 2 AM-GM tail, Mass-Term 2D ACF & univalence
│   │   ├── PerturbedACFCore.lean      # Perturbed 2D ACF Koebe identity, sharp K=1 & finite-radius J1+J2
│   │   ├── GraceHeawoodUnivalence.lean# 95.68% Grace-Heawood univalence & Beurling-Green > Dubinin 2019
│   │   ├── EffectiveThresholdAssembly.lean # Step-1 bounds, Maria-split elim & 3-regime Effective Main Thm 1
│   │   ├── N0CrusherCore.lean         # Tangent Lemma, Segment-2, Step 1, Decoupled Lock 2 & N0 < 4.4e18 cert
│   │   ├── RGCascadeAndU0Core.lean    # RG telescoping (21/13), saddle phi'(s_+)=0 & |zP'/P|<=sqrt(n) on U0
│   │   ├── SuperCrusherCore.lean      # Rouche Lock 3, 2sqrt(1+x)+x-2 AM-GM, cross-term-free & N0 < 4.7e12 cert
│   │   ├── FinalClosuresCore.lean     # Cartan-circle R2-i, radial balance, V-shape Shannon entropy & k-stars
│   │   ├── ValleyBridgeCore.lean      # 4-Band Valley Bridge, 15-tier Cantelli, Disjoint-Max & N0 = 7.85e10
│   │   ├── Case2AndMasterMeasureCore.lean # theta-exclusion, Master Measure, Wedge-Lune & pure-kernel n = 3
│   │   ├── RealAndKStarCore.lean      # All-n real-axis, cross-cloud, k-star B(k,m) & Chebyshev quadrupole
│   │   ├── LocalACFAndZeroMeanCore.lean # Degree-independent Local 2D ACF, twin sharp a_2=0, U_n>=2 & n=3..7
│   │   ├── DeepCase2Core.lean         # Golden M_2, Caratheodory-Toeplitz, Bootstrap (n=6,|K_in|<=2), I_1 & Gronwall
│   │   ├── Wave12GWSAndUnivalenceCore.lean # 5-line GWS n=7 sixth-root, Telescoped E_1, Sharp Univalence & Polya all-K
│   │   ├── Wave13ConformalEikonalCore.lean # Conformal-Eikonal pullback, S_2 algebra, banded GWS & Gronwall-Fekete-Szego
│   │   ├── Wave14FejerAndWallACore.lean # 3-line Fejer-GWS 60-deg cone, Prefix Dichotomy, Hessians, H_gamma & Parabolic Wall-B
│   │   ├── Wave15Delta0AndWallACore.lean # Two-tier signed prefix [0.928,1], Cesaro-(C,2) Fejer, O(K log K) trapping & exterior-angle trichotomy
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit (506 theorems)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
├── paper/
│   ├── main.tex                       # Complete self-contained LaTeX preprint (v2.4)
│   └── main.pdf                       # Compiled PDF (tectonic, 0 Overfull \hbox, 0 Undefined)
├── scripts/                           # 26 reproducible high-precision verification suites (100% PASS)
│   ├── verify_multiconn.py            # 2D ACF monotonicity, USGC, UHRC, M1 suites (Lock 1)
│   ├── verify_lock2.py                # 80-600-digit mpmath + SymPy verification (Lock 2)
│   ├── verify_lock3.py                # 160-digit mpmath verification, 9 suites (Lock 3)
│   ├── verify_steepest_descent.py     # 80-digit contour-descent & basin tests
│   ├── verify_entire_limit.py         # All-K Speiser 2D ACF, K=1..20 coinciding, K=2..6, window
│   ├── verify_multiscale_delta0.py    # 140-digit super-log & balanced power-law suites
│   ├── verify_wave4_r2.py             # 120-digit Golden Inequality, fixed-K/growing-K_n & Cesaro-Fejer
│   ├── verify_r3_multiscale.py        # 160-digit R3 univalence, Bernoulli, compactified 2D ACF & Chebyshev
│   ├── verify_finite_n_acf.py         # 50-digit finite-n 2D ACF, all-finite-n all-K, 4x Lock 3 (n=26) & Blaschke
│   ├── verify_wave5_acfq_r2.py        # 60-digit Stokes non-vanishing, R2-i, perturbed 2D ACF & Parseval/Green
│   ├── verify_effective_lock1.py      # 60-digit Quantitative USGC, Quantitative P1, Crofton & W2 Lock 2
│   ├── verify_wave6_all_n.py          # 50-digit 95.68% Grace-Heawood, theta-interp & Beurling-Green (566 polys)
│   ├── verify_n0_crusher.py           # 60-digit Dual-Regime 2D ACF, Circular-Descent Case B & N0 = 4.39e18
│   ├── verify_final_delta0.py         # 80-digit compactified 2D ACF, wide half-plane, Gaussian & genus-1
│   ├── verify_rn_zetastar_all_n.py    # 60-140-digit RG Cascade (0.1059), pinched wedges & |zP'/P|<=sqrt(n)
│   ├── verify_wave9_supercrusher.py   # 60-digit O(R0^6 log R0) N0 = 4.65e12, Cartan R2-i & V-shape/k-star R3
│   ├── verify_wave10_n0.py            # 50-digit Valley Bridge O(R0^4 log R0) exp / O(R0^5 log R0) N0 = 7.85e10
│   ├── verify_wave10_case2.py         # Interval theta-exclusion (n<=5, nr_n/H>0.72), Master Measure & C_5121>=4.72
│   ├── verify_wave11_delta0_v2.py     # 50-80-digit Local 2D ACF, R2-i/ACF-Q, Real/k-Star/V-Shape, Sharp a_2=0 (8 suites)
│   ├── verify_wave11_deep_case2.py    # mpmath.iv + outward-rounded 4D B&B: E_p, M_2, n=6, |K_in|<=2, LHP & Gronwall
│   ├── verify_wave12_deep_case2.py    # mpmath.iv + bidisk Shilov + 4D B&B: n<=9, |K_in|<=3..5, E_1 Rouche, F_sharp, LHP>=0.27 & Polya all-K
│   ├── verify_wave13_wall_breaker.py  # mpmath.iv + 2-zone 4D B&B + banded Shilov: Conformal-Eikonal (98.74% sharp), |K_in|<=4..6, LHP>=0.248 & Vieta-Blaschke
│   ├── verify_wave14_universal_wallb.py # mpmath.iv + sigma-free B&B: full confluent Hessians, H_gamma, zero-mean sqrt(S_2), Parabolic S_2<=3.030*lam^2 & radial-lift
│   ├── verify_wave14_walla_n10.py     # mpmath.iv + multi-point GWS + 1D affine Rouche: unconditional n=10 & 60-deg Fejer cone (Parts 3-4 superseded by Wave 15)
│   ├── verify_wave15_delta0_splus.py  # 60-digit mpmath/iv (6 suites): O(K log K)/O(K) trapping, S^1-balayage, D_n=O(1), beta_max trichotomy & shifted-Chebyshev
│   └── verify_wave15_n11_walla.py     # mpmath.iv + 2-tier signed prefix + multi-point GWS: theta-complete Wall-A [0.928,1] & RHP cone [0.75,1], Cesaro-(C,2) & n=11
├── LICENSE                            # MIT License
└── README.md
```

## Reproducing Numerical Checks

Requires Python 3 with `mpmath`, `sympy`, and `numpy`:

```bash
python3 scripts/verify_multiconn.py
python3 scripts/verify_lock2.py
python3 scripts/verify_lock3.py
python3 scripts/verify_steepest_descent.py
python3 scripts/verify_entire_limit.py
python3 scripts/verify_multiscale_delta0.py
python3 scripts/verify_wave4_r2.py
python3 scripts/verify_r3_multiscale.py
python3 scripts/verify_finite_n_acf.py
python3 scripts/verify_wave5_acfq_r2.py
python3 scripts/verify_effective_lock1.py
python3 scripts/verify_wave6_all_n.py
python3 scripts/verify_n0_crusher.py
python3 scripts/verify_final_delta0.py
python3 scripts/verify_rn_zetastar_all_n.py
python3 scripts/verify_wave9_supercrusher.py
python3 scripts/verify_wave10_n0.py
python3 scripts/verify_wave10_case2.py
python3 scripts/verify_wave11_delta0_v2.py
python3 scripts/verify_wave11_deep_case2.py
python3 scripts/verify_wave12_deep_case2.py
python3 scripts/verify_wave13_wall_breaker.py
python3 scripts/verify_wave14_universal_wallb.py
python3 scripts/verify_wave14_walla_n10.py
python3 scripts/verify_wave15_delta0_splus.py
python3 scripts/verify_wave15_n11_walla.py
```

## Roadmap & Version History

- **`v1`:** Complete self-contained proof of Main Theorems 1–4 (`mu != delta_0` completely closed).
- **`v1.1`:** All-$K$ Speiser entire-function closure via 2D ACF, complete fixed-$K$ all-scale closure, unconditional sub-exponential no-escape $L_n = e^{o(n)}$, and rescaled zero-excess compactness.
- **`v1.2`:** Literature context and citations to Goel (Nov. 2026) and prior finite-degree Lean 4 works ($n = 8, 9, 10$, $L^p$ transition, Stage-0 foundation).
- **`v1.3`:** Wave-4 R2 & R3 breakthroughs (Exact Golden Inequality, growing-$K_n$ window, Cesàro–Fejér half-disk, real-positive Bernoulli, Compactified 2D ACF).
- **`v1.4`:** First pure-kernel Lean 4.36.0 formalization layer (`lean/`, 55 audited theorems across 5 modules, CI GREEN).
- **`v1.5`:** Universal Finite-$n$ 2D ACF, all-finite-$n$ all-$K$ exact cancellation, 4× sharpened Lock 3 ($n = 26$), and sharp ramified Blaschke derivative inequalities.
- **`v1.6`:** 100% effective, compactness-free Main Theorem 1 ($N_0(0.5, 0.5) = 1.22 \times 10^{39}$) + Wave-5 R2-i / Perturbed 2D ACF + 88 Lean 4 theorems GREEN.
- **`v1.7`:** Crushed $O(R_0^{8}\log R_0)$ threshold ($N_0(0.5, 0.5) = 4.39 \times 10^{18}$) + 95.68% Grace–Heawood & Beurling–Green + Wave-7 origin-corner closures + 170 Lean 4 theorems GREEN.
- **`v1.8`:** Self-similar RG Cascade disproof of $n r_n/|\zeta_*| \ge c_* > 0$ + universal $|z P'/P| \le \sqrt{n}$ on $U_0(r_n)$ + 220 Lean 4 theorems GREEN.
- **`v1.9`:** Super-crushed $O(R_0^{6}\log R_0)$ threshold ($N_0(0.5, 0.5) = 4.65 \times 10^{12}$) + Cartan-circle R2-i + radial-balance / capacity–energy / $k$-star R3 + 275 Lean 4 theorems GREEN.
- **`v1.10`:** Valley-Bridge $O(R_0^{4}\log R_0)$ exponential lock & $O(R_0^{5}\log R_0)$ Main Theorem 1 ($N_0(0.5, 0.5) = 7.85 \times 10^{10}$) + All-$n$ Case-2 reduction ($n \le 5$, $\theta \ge 1/3.60$, $n r_n/H > 0.72005$) + Exact Master Measure Identity & Wedge-Lune $C_{5121} \ge 4.7181$.
- **`v2.0`:** **Definitive Milestone Release** — 409 audited pure-kernel Lean 4.36.0 theorems across 21 modules (CI GREEN) + Degree-Independent Local 2D ACF (`C_loc < 30`) closing 100% of $\sigma \neq \delta_0$ in `(R2-i)` and 100% of $c_* = 0$ in `ACF-Q` + 100% closure of all real-axis, cross-cloud opposing-quadrupole, $k$-star, complex $k$-fold ($k \ge 3$), and V-shape equilibrium clouds + Twin 100%-sharp zero-mean ($a_2 = 0$) bounds ($U_n \ge 2$, Lock 3 at $n = 15$ / $n = 6$, all-$P$ $a_2 = 0$ for $n = 3..7$) + Wave-11 Deep-Case-2 Beat-Goel compression closing $n = 6$, all $|K_{\mathrm{in}}| \le 2$, and all LHP ($\alpha_{\mathrm{in}} \le 0, \lambda \ge 0.35$).
- **`v2.1`:** **Wave-12 GWS, Sharp Univalence & Lean 431-Theorem Release** — 431 audited pure-kernel Lean 4.36.0 theorems across 22 modules (CI GREEN) + 5-line GWS full Dual Smale $M_n \ge 1$ ($n \le 7$) & $M_8 \ge 0.692$ + Bidisk Shilov Two-Cluster GWS closing $n = 9$ (all $n \le 9$!), all-$n$ $|K_{\mathrm{in}}| = 3$, $|K_{\mathrm{in}}| \in \{4, 5\}$ stratified + Telescoped-$E_1$ Rouché, sharp harmonic-mean univalence, LHP $\lambda \ge 0.27$, & Pólya All-$K$ RHP Theorem.
- **`v2.2`:** **Wave-13 Conformal-Eikonal Univalence, Banded All-$n$ $|K_{\mathrm{in}}| \le 6$ Closures & Lean 455-Theorem Release** — 455 audited pure-kernel Lean 4.36.0 theorems across 23 modules (CI GREEN) + 5-Line Conformal-Eikonal Convex Univalence ($F_{\mathrm{Eik}} \ge 0.8015$, $98.74\%$ sharp, Case 1b $> 2H$, $S_{\mathrm{in}} > 50\%$) + Banded Two-Cluster GWS closing ALL-$n$ $|K_{\mathrm{in}}| \in \{4, 5, 6\}$ + 2-zone $\lambda$-restricted $E_2$, LHP $\lambda \ge 0.248$, Vieta–Blaschke–Dirichlet, & Gronwall–Fekete–Szegő.
- **`v2.3`:** **Wave-14 Unconditional $n \le 10$, 3-Line Fejér–GWS $60^\circ$-Cone, Full Confluent Hessians, Parabolic Wall-B, & Lean 481-Theorem Release** — 481 audited pure-kernel Lean 4.36.0 theorems across 24 modules (CI GREEN) + Unconditional Degree $n = 10$ Beat-Goel ($M_{10} \ge 0.402 > 2/5$, closing ALL $n \le 10$!) + 3-Line Fejér–GWS $60^\circ$-Cone Theorem ($M_n \ge 1/2$, ALL $n \ge 2$) + Full $2(n-2)$-DOF Confluent Hessians, $H_\gamma$, Zero-Mean $\sqrt{S_2}$-Scaling, 6-Step Parabolic Wall-B ($S_2 \le 3.030\lambda^2$), & Rebalanced Radial-Lift Dominance.
- **`v2.4` (current):** **Wave-15 506-Theorem Lean Milestone, $\mu = \delta_0$ S+ Endgame, $\theta$-Complete Wall-A $[0.928, 1]$, Cesàro-$(C, 2)$ Weighted-Fejér, & $n = 11$ Compression** — **506 audited pure-kernel Lean 4.36.0 theorems across 25 modules (100% GREEN on CI!)** + **7 new pure-analysis $\mu = \delta_0$ S+ theorems** (Universal $O(K\log K)$/$O(K)$ trapping for `(R2-final)`, exact $S^1$-balayage envelope, 10-line $360^\circ$ minimal-type entire 2D ACF rigidity, and complete local exterior-angle trichotomy $\beta_{\max} > \pi$, 3-line universal $\tilde m_1(\omega_E) = 0$ for $\beta_{\max} < \pi$, and shifted-Chebyshev $\beta_{\max} = \pi$) + **$\theta$-complete Wall-A closure on $\lambda \in [0.928, 1.000]$ (`+89.5%` deeper) & $\theta$-complete RHP cone on $[0.750, 1.000]$** (resolving Wave-14's $\theta \to 0$ tail-truncation gap!) + **Sharp $\overline{D(1,1)}$ maximality, radial-modulated sectors ($180^\circ$ limit), & All-$n$ Cesàro-$(C, 2)$ Weighted-Fejér Theorem** + **$n = 11$ Beat-Goel closure of 9/10 slices ($K = 1..8$, Slice C $|w_3| \le 0.820$) + 88.6% of Slice C rim + worst 6D corner**.
