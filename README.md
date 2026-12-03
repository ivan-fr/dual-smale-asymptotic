# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v1.6`, December 3, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex) | **Lean 4.36.0 (`88` audited theorems):** [`lean/`](lean/)

---

## Main Results (`v1.6` — 100% Effective Main Theorem 1!)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

We prove the **fully effective, compactness-free, Dini-free asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**—with an explicit polynomial-in-$R_0$ threshold $N_0(\delta, \eta) = O(R_0^{12}(\log R_0)^3)$ ($R_0 = 3\cdot 4^{1/\eta}/\delta$; e.g. **$N_0(0.5, 0.5) = 1.22 \times 10^{39}$**, 36 orders of magnitude below $10^{75}$)—and close the vast majority of the origin-collapsing corner $\mu = \delta_0$:

- **Main Theorem 1 (100% Effective, Compactness-Free Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta \in (0, 1]$, with $R_0 = 3\cdot 4^{1/\eta}/\delta$ and explicit threshold $N_0(\delta, \eta) = O(R_0^{12}(\log R_0)^3)$ (Section 7; $N_0(0.5, 0.5) = 1.22 \times 10^{39}$), every non-extremal $P \in \mathcal{P}_n$ ($n \ge N_0(\delta, \eta)$) with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$ satisfies $M_n(P) > 1$ strictly. Powered by **Quantitative Mass-Term 2D ACF / Quantitative USGC** ($\min_{\partial\mathbb{D}}(-f) \ge \frac{1}{340 R_1^2(1+\log(5R_1))}$), **Unconditional Quantitative Conjecture (P1)** via Three-Step $(1+\Delta, c)$-Balayage, a **10-line Cauchy–Crofton path-length bound** ($L(\gamma) \le 8 R n$), and **Upgraded $W_2$-Scaling Lock 2** ($V = R^2\operatorname{Var}(\mu_n) \le \frac{1}{64}$ for $n \ge \lceil 7500 R^6 \rceil$).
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
├── lean/                              # 88 pure-kernel Lean 4.36.0 theorems (CI GREEN, 0 sorry, 0 native_decide)
│   ├── DualSmaleAsymptotic/
│   │   ├── Basic.lean                 # Dual Smale quotient, scale invariance, parallel-axis identity
│   │   ├── WeierstrassAndStability.lean # Weierstrass canonical factor, AM-GM tail, lens overlap
│   │   ├── OriginCornerAlgebra.lean   # Small l^1, 1-outlier Fejer identity, 2-outlier antipodal h_20
│   │   ├── CapacityTruncation.lean    # Built-in lemniscate truncation & Lock 3 capacity elimination
│   │   ├── ACFAlgebra.lean            # 2D ACF dead-zone strictness & Maria-split triangle inequality
│   │   ├── GoldenAndBernoulli.lean    # Exact Golden Inequality & Real-Positive Bernoulli Theorem
│   │   ├── CesaroFejerHalfDisk.lean   # Hockey-stick, Cesaro-Fejer & all-n/all-K half-disk theorem
│   │   ├── CenteredLocalBallCore.lean # Self-contained all-n >= 15 centered local ball (rho = 1/4)
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit (88 theorems)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
├── paper/
│   ├── main.tex                       # Complete self-contained LaTeX preprint (v1.6)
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
│   └── verify_effective_lock1.py      # 60-digit Quantitative USGC, Quantitative P1, Crofton, W2 Lock 2 & N_0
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
```

## Roadmap

- **`v1`:** Complete self-contained proof of Main Theorems 1–4 (`mu != delta_0` completely closed).
- **`v1.1`:** All-$K$ Speiser entire-function closure via 2D ACF, complete fixed-$K$ all-scale closure, unconditional sub-exponential no-escape $L_n = e^{o(n)}$, and rescaled zero-excess compactness.
- **`v1.2`:** Added literature context and citations to Goel (Nov. 2026) and our prior finite-degree Lean 4 works ($n = 8, 9, 10$, $L^p$ transition, Stage-0 foundation).
- **`v1.3`:** Complete Wave-4 R2 & R3 breakthroughs — Exact Golden Inequality & growing-$K_n$ window ($|z_n| \ge \sqrt{30 K_n/n}$ and $K_n = o(\sqrt{\log n})$), complete fixed-$K$ escaping-outlier closure across all compactly supported rescaled limits, high-scale growing-$K_n$ closure, All-$n$/All-$K$ Cesàro–Fejér half-disk theorem, 4-line scale-invariant univalence bound ($k$-stars), 2-line real-positive Bernoulli closure (100% of real-positive $\delta_0$ clouds), and Compactified 2D ACF Contraction closing 100% of narrow complex sectors.
- **`v1.4`:** First **pure-kernel Lean 4.36.0 formalization layer** (`lean/`, 55 audited theorems across 5 modules + GitHub Actions CI gate, 100% GREEN).
- **`v1.5`:** **Universal Finite-$n$ 2D ACF Contraction**, **All-Finite-$n$, All-$K$ Exact-Cancellation Contraction**, **5-Line Principal Univalence Radius Bounds**, **4× Sharpened Lock 3 Univalence Bound** ($n = 271 \to n = 26$), and two sharp **Ramified Blaschke Derivative Inequalities**.
- **`v1.6` (current):** **100% Effective, Compactness-Free, Dini-Free Main Theorem 1** ($N_0(\delta, \eta) = O(R_0^{12}(\log R_0)^3)$, **$N_0(0.5, 0.5) = 1.22 \times 10^{39}$** via Quantitative Mass-Term 2D ACF / Quantitative USGC, Unconditional Quantitative Conjecture P1, 10-line Cauchy–Crofton path-length bound, and Upgraded $W_2$-Scaling Lock 2) + **6 Unconditional Wave-5 Theorems** unifying balanced high-scale outliers (R2-i) and Perturbed 2D ACF (ACF-Q) + **Lean 4.36.0 Wave-2 Expansion** (**88 pure-kernel theorems across 8 modules, 100% GREEN on CI**).
- **`v2` (in progress):** Closing the final razor-thin R2/R3 micro-slices, unconditional all-$n$ bound $> 2/(5n)$, and expanding pure-kernel Lean 4.36.0 coverage.
