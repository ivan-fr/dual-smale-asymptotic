# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v1.10`, December 3, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex) | **Lean 4.36.0 (`275` audited theorems, CI GREEN):** [`lean/`](lean/)

---

## Main Results (`v1.10` — $N_0(0.5, 0.5) = 7.85 \times 10^{10}$ ($O(R_0^5\log R_0)$) & 275 Pure-Kernel Lean 4 Theorems!)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

We prove the **fully effective, compactness-free, Dini-free asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**—with an explicit polynomial-in-$R_0$ threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** ($R_0 = 1.001\cdot 4^{1/\eta}/\delta$; e.g. **$N_0(0.5, 0.5) = 7.85 \times 10^{10}$**, beating $10^{75}$ by **64+ orders of magnitude**!)—and close nearly the entire origin-collapsing corner $\mu = \delta_0$:

- **Main Theorem 1 (100% Effective, Compactness-Free Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta \in (0, 1]$, with $R_0 = 1.001\cdot 4^{1/\eta}/\delta$ and explicit threshold **$N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** (Section 7; **$N_0(0.5, 0.5) = 7.85 \times 10^{10}$** — **$1.56 \times 10^{28}\times$ smaller** than `v1.6` and **$59.3\times$ smaller** than `v1.9`!), every non-extremal $P \in \mathcal{P}_n$ ($n \ge N_0(\delta, \eta)$) with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$ satisfies $M_n(P) > 1$ strictly. Powered by **Exact-Exponential Rouché Lock 3** ($c_0 = 1.001$), **15-Tier Cantelli–Parseval Zero-Log 2D ACF**, **4-Band $(m_2, m_3)$ Valley Bridge Theorem** (shattering $N_{\mathrm{Lock\,1}}^{\mathrm{exp}}$ to **$O(R_0^4 \log R_0)$**!), **2-Tier AM–GM Linear Containment & Disjoint-Max Case B**, and **Chebyshev-Free $V_{\mathrm{cut}} = 0.55$ Lock 2** ($N_{\mathrm{Lock\,2}} = \lceil 140 R^4 \rceil + 60000$).
- **Main Theorem 2 (Universal Subharmonic Gradient Contraction, Conjecture P1 & UHRC):** A self-contained 15-line **2D Alt–Caffarelli–Friedman (ACF) monotonicity proof** establishes $|\nabla g| < 1$ strictly on $\{g < 0\}$ for *arbitrary* compactly supported measures (arbitrary connectivity/topology), unconditionally proving Conjecture (P1) via two-step balayage and weighted logarithmic equilibrium duality, plus the universal harmonic ratio contraction $G_\Omega|\nabla(P_\Omega/G_\Omega)| \le 1$ on arbitrary planar domains $\Omega \ni \infty$.
- **Main Theorem 3 (Uniform Punctured-Disk Dirac Exclusion, $0 < |z_*| \le 1$):** Quantitative $W_2 < 1$ stability (backed by a self-contained all-$n$ centered local ball at $\rho = 1/4$) paired with a rescaled-max $W_1$ stability theorem closes every nonzero Dirac limit $\mu = \delta_{z_*}$ with arbitrary $o(n)$ outliers and zero constant blowup along the critical lens boundary $\{|1 - z_*| = 1\} \setminus \{0\}$.
- **Main Theorem 4 (Explicit Finite-$n$ Zero-Mean Capacity Lower Bound):** Built-in lemniscate-capacity truncation plus a finite-$n$ principal univalence bound yields
  $$M_n(P) \ge 4^{-\frac{n}{K+1}} \left(\frac{\delta\,n}{10(n-1)}\min\!\left(\frac{1}{|m_1^{(n)}|},\;\sqrt{6(n-1)}\right)\right)^{\frac{K}{K+1}}, \qquad K = \#\{k : |w_k| \ge \delta\},$$
  unconditionally closing all $m_1(\mu) = 0, \mu \neq \delta_0$ (including flat potentials $U_\mu \equiv 0$, $\mu(\{0\}) > 0$, and super-exponentially tiny inverse critical points).
- **Theorems 5–6 (Origin-Corner $\mu = \delta_0$ Breakthroughs — New in `v1.1`):**
  1. **All-$K$ Speiser Entire-Function Contraction via 2D ACF:** Applying our 2D ACF monotonicity engine to $G(u) = e^{-u} R(u)$ with dead zone $U_1$ proves $|B(0)| > 1$ strictly for **every** $K \ge 1$ (distinct or coinciding outliers), unifying Lock 1 and the $\delta_0$ scaling limit under a single 10-line free-boundary mechanism.
  2. **Complete Fixed-$K$ All-Scale Closure:** Every fixed-$K$ single-cluster family $P_n'(z) = \prod_{m=0}^{K-1}(1 - a_m z)(1 - z_n z)^{n-1-K}$ is unconditionally closed across **every** scale $0 < |z_n| \le 1$ ($n \ge N_0(K)$).
  3. **Unconditional Sub-Exponential No-Escape & Rescaled Zero-Excess Compactness:** Every Dual Smale counterexample ($M_n \le 1$) satisfies $L_n = e^{o(n)}$ and rescaled zero log-energy excess $I_* = I(\tilde\nu) \le \log 4$ ($\tilde\nu(\{0\}) = 0$, $\operatorname{supp}(\tilde\nu) \subset \mathcal{L}_{\tilde\nu}$), eliminating all super-logarithmic and balanced multi-scale power-law clouds ($M_n \ge e^{cn}$).

---

## Repository Structure

```text
dual-smale-asymptotic/
├── .github/workflows/ci.yml           # Pure-kernel Lean 4.36.0 CI + strict axiom gate
├── lean/                              # 275 pure-kernel Lean 4.36.0 theorems (CI GREEN, 0 sorry, 0 native_decide)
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
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit (275 theorems)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
├── paper/
│   ├── main.tex                       # Complete self-contained LaTeX preprint (v1.10)
│   └── main.pdf                       # Compiled PDF (tectonic, 0 Overfull \hbox)
├── scripts/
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
│   └── verify_wave10_case2.py         # Interval theta-exclusion (n<=5, nr_n/H>0.72), Master Measure & C_5121>=4.72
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
```

## Roadmap

- **`v1`:** Complete self-contained proof of Main Theorems 1–4 (`mu != delta_0` completely closed).
- **`v1.1`:** All-$K$ Speiser entire-function closure via 2D ACF, complete fixed-$K$ all-scale closure, unconditional sub-exponential no-escape $L_n = e^{o(n)}$, and rescaled zero-excess compactness.
- **`v1.2`:** Added literature context and citations to Goel (Nov. 2026) and our prior finite-degree Lean 4 works ($n = 8, 9, 10$, $L^p$ transition, Stage-0 foundation).
- **`v1.3`:** Complete Wave-4 R2 & R3 breakthroughs — Exact Golden Inequality & growing-$K_n$ window ($|z_n| \ge \sqrt{30 K_n/n}$ and $K_n = o(\sqrt{\log n})$), complete fixed-$K$ escaping-outlier closure across all compactly supported rescaled limits, high-scale growing-$K_n$ closure, All-$n$/All-$K$ Cesàro–Fejér half-disk theorem, 4-line scale-invariant univalence bound ($k$-stars), 2-line real-positive Bernoulli closure (100% of real-positive $\delta_0$ clouds), and Compactified 2D ACF Contraction closing 100% of narrow complex sectors.
- **`v1.4`:** First **pure-kernel Lean 4.36.0 formalization layer** (`lean/`, 55 audited theorems across 5 modules + GitHub Actions CI gate, 100% GREEN).
- **`v1.5`:** **Universal Finite-$n$ 2D ACF Contraction**, **All-Finite-$n$, All-$K$ Exact-Cancellation Contraction**, **5-Line Principal Univalence Radius Bounds**, **4× Sharpened Lock 3 Univalence Bound** ($n = 271 \to n = 26$), and two sharp **Ramified Blaschke Derivative Inequalities**.
- **`v1.6`:** **100% Effective, Compactness-Free, Dini-Free Main Theorem 1** ($N_0(0.5, 0.5) = 1.22 \times 10^{39}$) + **6 Unconditional Wave-5 R2-i / Perturbed 2D ACF Theorems** + **88 pure-kernel Lean 4.36.0 theorems GREEN**.
- **`v1.7`:** **Crushed Effective Threshold $N_0(\delta, \eta) = O(R_0^{8}\log R_0)$** — **$N_0(0.5, 0.5) = 4.39 \times 10^{18}$** + **95.68% Grace–Heawood Principal Univalence Bound** & 4-line Beurling–Green ($M_n \ge 1/n$) + **Wave-7 Origin-Corner Closures** (full open half-plane $|\arg| \le \frac{\pi}{2} - \eta_0$, order-2 Gaussian Stokes, genus-1) + **170 Pure-Kernel Lean 4.36.0 Theorems GREEN**.
- **`v1.8`:** **Definitive Disproof of $n r_n/|\zeta_*| \ge c_* > 0$ via Self-Similar RG Cascade** ($\inf n r_n / |\zeta_*| \le C n^{-\eta} \to 0$) + **5-Line Universal 2D ACF Distortion Bound $|z P'(z)/P(z)| \le \sqrt{n}$ on $\overline{U_0(r_n)}$** + **4-Line Equilibrium-Measure Domination** + **220 Pure-Kernel Lean 4.36.0 Theorems GREEN**.
- **`v1.9`:** **Super-Crushed $O(R_0^{6}\log R_0)$ Effective Main Theorem 1** — **$N_0(0.5, 0.5) = 4.65 \times 10^{12}$** + **Cartan-Circle Closure of ALL $\sigma \neq \delta_0$ in (R2-i) with $\liminf K_n/\log n > 0$** + **Universal Radial-Balance, Capacity–Energy, V-Shape Shannon Entropy, and Complete $k$-Star Power-Law Closures** + **275 Pure-Kernel Lean 4.36.0 Theorems across 16 Modules (100% GREEN on CI)**.
- **`v1.10` (current):** **Valley-Bridge $O(R_0^{4}\log R_0)$ Exponential Lock & $O(R_0^{5}\log R_0)$ Effective Main Theorem 1** — **$N_0(0.5, 0.5) = 7.85 \times 10^{10}$** ($59.3\times$ smaller than `v1.9`, **$81{,}213\times$ smaller** at $(0.10, 0.25)$, **$1.56\times 10^{28}\times$ smaller than `v1.6`**, and **64+ orders of magnitude smaller than $10^{75}$**!) via 4-Band $(m_2, m_3)$ Valley Bridge, 15-Tier Cantelli–Parseval USGC, 2-Tier AM–GM Linear Containment, Disjoint-Max Case B, and Chebyshev-Free $V_{\mathrm{cut}} = 0.55$ Lock 2 + **All-$n$ Case-2 Breakthrough** ($\theta$-exclusion closing $n \le 5$ & $\theta \ge 1/3.60$, $+44\%$ jump $n r_n/H > 0.72005$, 100% Near-Boundary Case 2 closed $> 0.4608$) + **Exact Master Measure Identity & Wedge-Lune Falsification of $C_n = O(\log n)$** ($C_{5121} \ge 4.7181$, optimal corner exponent $3 - 2\sqrt{2}$).
- **`v2` (in progress):** Direct $O(1/R^2)$ minimax escape depth (for sub-billion $N_0$), closing the final ultra-thin $360^\circ$ micro-slivers, and formalizing the Wave-10 theorems past 320+ pure-kernel Lean 4.36.0 theorems.
