# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v2.3`, December 4, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex) | **Lean 4.36.0 (`481` audited pure-kernel theorems across 24 modules, CI GREEN):** [`lean/`](lean/)

---

## Main Results (`v2.3` — $N_0(0.5, 0.5) = 7.85 \times 10^{10}$, Unconditional $n \le 10$ Beat-Goel, 3-Line Fejér–GWS $60^\circ$-Cone, All-$n$ Wall-A $[0.962, 1]$ Closure, Parabolic Wall-B $S_2 \le 3.030\lambda^2$, & 481 Pure-Kernel Lean 4 Theorems!)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

We prove the **fully effective, compactness-free, Dini-free asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**—with explicit polynomial-in-$R_0$ threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** ($R_0 = 1.001\cdot 4^{1/\eta}/\delta$; **$N_0(0.5, 0.5) = 7.85 \times 10^{10}$**, beating $10^{75}$ by **64+ orders of magnitude**!)—compress the remaining origin-collapsing corner $\mu = \delta_0$ past every classical structured cloud, establish **100%-sharp zero-mean ($a_2 = 0$) inequalities**, prove a **5-line Conformal-Eikonal Convex Univalence Theorem** ($98.74\%$ sharp) and a **3-line Fejér–GWS $60^\circ$-Cone Theorem** ($M_n \ge \frac{1}{2}$ for all $n \ge 2$), push unconditional Beat-Goel ($M_n > 2/5$) closures through **ALL $n \le 10$**, **ALL-$n$ $\lambda \in [0.962, 1]$ (first-ever unconditional high-$\lambda$ Wall-A closure!)**, **ALL-$n$ $|K_{\mathrm{in}}| \le 4$ globally ($\ge 6$ on $\lambda \le 0.64$, $\ge 7$ on $\lambda \le 0.256$)**, and **parabolic Wall-B $S_2 \le 3.030\lambda^2$**, and machine-verify **481 pure-kernel Lean 4.36.0 theorems across 24 modules** (100% GREEN on CI, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

- **Main Theorem 1 (100% Effective, Compactness-Free Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta \in (0, 1]$, with $R_0 = 1.001\cdot 4^{1/\eta}/\delta$ and explicit threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** (**$N_0(0.5, 0.5) = 7.85 \times 10^{10}$** — **$1.56 \times 10^{28}\times$ smaller** than `v1.6`!), every non-extremal $P \in \mathcal{P}_n$ ($n \ge N_0(\delta, \eta)$) with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$ satisfies $M_n(P) > 1$ strictly. Powered by **Exact-Exponential Rouché Lock 3** ($c_0 = 1.001$), **15-Tier Cantelli–Parseval Zero-Log 2D ACF**, **4-Band $(m_2, m_3)$ Valley Bridge Theorem** ($O(R_0^4 \log R_0)$ exponential lock), **2-Tier AM–GM Linear Containment & Disjoint-Max Case B**, and **Chebyshev-Free $V_{\mathrm{cut}} = 0.55$ Lock 2**.
- **Main Theorem 2 (Universal Subharmonic Gradient Contraction, Conjecture P1 & UHRC):** A self-contained 15-line **2D Alt–Caffarelli–Friedman (ACF) monotonicity proof** establishes $|\nabla g| < 1$ strictly on $\{g < 0\}$ for *arbitrary* compactly supported measures (arbitrary connectivity/topology), unconditionally proving Conjecture (P1) via two-step balayage and weighted logarithmic equilibrium duality, plus the universal harmonic ratio contraction $G_\Omega|\nabla(P_\Omega/G_\Omega)| \le 1$ on arbitrary planar domains $\Omega \ni \infty$.
- **Main Theorem 3 (Uniform Punctured-Disk Dirac Exclusion, $0 < |z_*| \le 1$):** Quantitative $W_2 < 1$ stability (backed by a self-contained all-$n$ centered local ball at $\rho = 1/4$) paired with a rescaled-max $W_1$ stability theorem closes every nonzero Dirac limit $\mu = \delta_{z_*}$ with arbitrary $o(n)$ outliers and zero constant blowup along the critical lens boundary $\{|1 - z_*| = 1\} \setminus \{0\}$.
- **Main Theorem 4 & Twin Sharp Zero-Mean ($a_2 = 0$) Theorems (New in `v2.0`):**
  - Explicit finite-$n$ Lock 3 capacity lower bound $M_n(P) \ge 4^{-\frac{n}{K+1}} \bigl(\frac{\delta\,n}{10(n-1)}\min(|m_1^{(n)}|^{-1},\,\sqrt{6(n-1)})\bigr)^{\frac{K}{K+1}}$ closing all $m_1(\mu) = 0, \mu \neq \delta_0$.
  - **Twin 100%-Sharp Zero-Mean ($a_2 = 0$) Bounds on $\mathbb{D}$:** For every $n \ge 3$ and $a_2 = 0$, $|P'(z)| \ge (1 - |z|^2)^{(n-1)/2}$ and $|\arg P'(z)| \le \frac{n-1}{2}\arcsin(|z|^2)$ (both sharp at $P'(z) = (1 - z^2)^{(n-1)/2}$ for every odd $n \ge 3$), yielding $n r_n \ge U_n := n\int_0^{\sqrt{\sin(\pi/(n-1))}}(1 - t^2)^{(n-1)/2}\,dt \ge U_3 = 2$ ($U_n/\sqrt{n} \to 1.157662$, $+41.4\%$ over `v1.5`), closing **100% of equal-modulus zero-mean polynomials ($M_n \ge U_n \ge 2$) for ALL $n \ge 3$**, dropping the Master Lock 3 benchmark crossing to **$n = 15$** ($n = 6$ via Carathéodory on $S^1$), plus an elementary 3-line induction $|e_{m-1} + e_m| \le 1 - |e_m|^2$ closing unconstrained all-$P$ zero-mean for **$n = 3, 4, 5, 6, 7$** ($M_7 \ge \frac{178}{105} > 1$).
- **Origin-Corner $\mu = \delta_0$ `v2.0` Endgame (New in `v2.0`):**
  1. **6-Line Degree-Independent Universal Local 2D ACF Bound (`|z_0 P'(z_0)/r_P| ≤ 30 √M₂`):** Completely eliminates the $\liminf K_n/\log n > 0$ requirement from `(R2-i)` — closing **100% of ALL $\sigma \neq \delta_0$ in Residual `(R2-i)`** (any $K_n \to \infty$, including $o(\log n)$!) AND **100% of ALL $c_* = 0, \sigma \neq \delta_0$ in Conjecture `(ACF-Q)`**, plus Left-Half-Plane Trapping for $c_* > 0$, 4-line Half-Plane Flatness Impossibility (every closed half-plane, every angle), and Real-Coefficient LHP-Inner-Root Explosion ($K\mathcal{M}(g_K) > \frac{K}{K_- + 1} \ge \frac{1}{2}$).
  2. **100% Closure of All Structured `(R3-final)` Equilibrium Clouds:** All-$n \ge 2$ real-axis clouds ($M_n \ge 1$; $> \frac{2n}{n+1}$ whenever both rays nonempty), all real+imaginary opposing-quadrupole cross-clouds ($n \ge 2$, $\frac{\rho}{4}n^2$ Chebyshev+quadrupole law), all $k$-star real-ray clouds ($k \ge 2$, $M_n \ge B(k, m) \ge k$, exact $\liminf M_n/n \ge c_k$ on $\omega_{E_k}$), all complex $k$-fold symmetric clouds ($k \ge 3$), and **100% of ALL V-shape equilibrium clouds $\omega_{E_\theta}$ ($\forall\theta \in [0, \pi]$)**.
- **All-$n$ Deep Case-2 Beat-Goel ($M_n > 2/5$) Compression (`v2.3` Breakthroughs):**
  - **Unconditional Degree $n \le 10$ Beat-Goel ($M_n > 2/5$ for ALL $n \in \{2..10\}$!) & 3-Line Fejér–GWS $60^\circ$-Cone Theorem:** Multi-Point Linear-Combination GWS + Exact 1D Affine-Reduction Rouché ($M = 1$) closes **ALL $P \in \mathcal{P}_{10}$ unconditionally ($M_{10} \ge 0.40200 > 0.40$)** (alongside 5-line full Dual Smale $M_n \ge 1$ for $n \le 7$, $M_8 \ge 0.692$, $M_9 \ge 0.438$); and the exact Fejér kernel identity $2\operatorname{Re}(n G_n(1 - e^{i\theta})) - 1 = K_{n-2}(\theta) \ge 0$ proves **$M_n(P) \ge \frac{1}{2} > \frac{2}{5}$** whenever all critical points lie in ANY closed $60^\circ$ sector (arbitrary moduli, ALL $n \ge 2$!).
  - **First-Ever Unconditional All-$n$ High-$\lambda$ Wall-A Closure ($\lambda \in [0.962, 1.00]$) & Continuous Forbidden RHP Cone:** Step-Function Prefix Dichotomy + continuous 4-variable $(\lambda, u, \alpha, \phi_k)$ LP weak-duality Cauchy-path certification proves **$M_n(P) > \frac{2}{5}$ unconditionally for ALL $n \ge 2$ and ALL $\lambda \in [0.962, 1.00]$** (zero $\alpha_{\mathrm{in}}$ assumption!), alongside a continuous forbidden RHP cone $|\arg(w_0/c_1)| > 5.5^\circ..40.0^\circ$ across $[0.50, 1.00]$.
  - **5-Line Conformal-Eikonal Univalence (98.74% Sharp), Full Confluent Hessians, Parabolic Wall-B Closure ($S_2 \le 3.030\lambda^2$), Rebalanced Radial-Lift Dominance, & Upgraded Banded GWS:** $F_{\mathrm{Eik}}(\frac{1}{4.31}, 1) \ge 0.801479$ (Case 1b $> 2.0037\,H$, $S_{\mathrm{in}} > 50.09\%$, Near-Boundary $> 0.5129$); exact full $2(n-2)$-DOF confluent Hessians for $L(0,2)^2$, $L(1,2)^2$, $\Psi_1$ + shifted operator $H_\gamma$ (simple confluent zeros $\forall n \ge 3$) + outer-weight $L(0,2)$ bridges; non-asymptotic zero-mean $n r_n/H \ge \frac{n}{n-1}\frac{0.9487}{\sqrt{S_2}}$ ($S_2/\theta^2 > 4.70$) + 2-line Bieberbach; 6-step parabolic Wall-B closure $S_2 \le 3.030\lambda^2$ ($82.2\%$ of $S_2$ at $\lambda = 0.24$); rebalanced radial-lift $P/\widetilde{P}_{\mathrm{in}} = \int_0^1 B_{\mathrm{out}}(\widetilde{\gamma})\,ds$; and all-$n$ banded GWS closing $|K_{\mathrm{in}}| = 4$ globally ($> 1$), $|K_{\mathrm{in}}| = 5$ on $\lambda \le 0.64$, and $|K_{\mathrm{in}}| = 6$ past Wall B on $\lambda \le 0.256$.
  - **Strictly Honest Surviving Residuals:** (a) Inside $\mu = \delta_0$: genuinely non-real $360^\circ$ flat ACF-Q with $c_* \in (0, \frac{1}{2}]$ (trapped in LHP), non-half-plane $\sigma = \delta_0$ opposing drift, and genuinely non-real, non-symmetric low-capacity outer-heavy equilibrium-like clouds; (b) For hypothesis-free all-$n$ Beat-Goel ($M_n > 0.40$): general arbitrary-multiplicity Deep Case 2 with **$n \ge 11$**, $\theta < 1/4.31$, $n r_n/H > 0.8015$, $|K_{\mathrm{in}}| \ge 5$ globally ($\ge 6$ on $\lambda \le 0.64$, $\ge 7$ on $\lambda \le 0.256$), $S_{\mathrm{in}} > 0.5009\,S_1$, and either Wall B ($\lambda < 0.248$, $3.030\lambda^2 < S_2 \le \theta < 1/4.71$ when $\alpha_{\mathrm{in}} \le 0$) or Wall A ($\lambda \in [0.248, 0.962), \alpha_{\mathrm{in}} > 0$).

---

## Repository Structure

```text
dual-smale-asymptotic/
├── .github/workflows/ci.yml           # Pure-kernel Lean 4.36.0 CI + strict axiom gate
├── lean/                              # 481 pure-kernel Lean 4.36.0 theorems across 24 modules (CI GREEN)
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
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit (481 theorems)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
├── paper/
│   ├── main.tex                       # Complete self-contained LaTeX preprint (v2.3)
│   └── main.pdf                       # Compiled PDF (tectonic, 0 Overfull \hbox, 0 Undefined)
├── scripts/                           # 24 reproducible high-precision verification suites (100% PASS)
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
│   └── verify_wave14_walla_n10.py     # mpmath.iv + multi-point GWS + 1D affine Rouche + LP duality: unconditional n=10, 60-deg Fejer cone & Wall-A [0.962, 1]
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
- **`v2.3` (current):** **Wave-14 Unconditional $n \le 10$, 3-Line Fejér–GWS $60^\circ$-Cone, All-$n$ Wall-A $[0.962, 1]$ Closure, Parabolic Wall-B, & Lean 481-Theorem Release** — **481 audited pure-kernel Lean 4.36.0 theorems across 24 modules (100% GREEN on CI)** + **Unconditional Degree $n = 10$ Beat-Goel ($M_{10} \ge 0.402 > 2/5$, closing ALL $n \le 10$!) via Multi-Point Linear-Combination GWS & 1D Affine-Reduction Rouché** + **3-Line Fejér–GWS Disk & $60^\circ$-Cone Theorem ($M_n \ge 1/2$, ALL $n \ge 2$)** + **First-Ever Unconditional All-$n$ High-$\lambda$ Wall-A Closure ($\lambda \in [0.962, 1.00]$) & Continuous Forbidden RHP Cone on $[0.50, 1.00]$** + **Full $2(n-2)$-DOF Confluent Hessians, Shifted Operator $H_\gamma$, Non-Asymptotic Zero-Mean $\sqrt{S_2}$-Scaling ($0.9487/\sqrt{S_2}$), 6-Step Parabolic Wall-B Closure ($S_2 \le 3.030\lambda^2$), Exponentially-Rebalanced Radial-Lift Dominance, & $|K_{\mathrm{in}}| \in \{5, 6\}$ Upgrades ($\lambda \le 0.64 / 0.256$)**.
