# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4 CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v1.5`, December 3, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex) | **Lean 4.36.0 (`55` audited theorems, CI GREEN):** [`lean/`](lean/)

---

## Main Results (`v1.5`)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

Inspired by Tao's (2022) weak-$\ast$ compactness proof of Sendov's conjecture for high-degree polynomials, we prove the **complete asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**, and close the majority of the origin-collapsing corner $\mu = \delta_0$:

- **Main Theorem 1 (Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta > 0$, there exists $N_0(\delta, \eta)$ such that for every degree $n \ge N_0(\delta, \eta)$ and every non-extremal $P \in \mathcal{P}_n$ with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$, we have $M_n(P) > 1$ strictly.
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
├── lean/                              # 55 pure-kernel Lean 4.36.0 theorems (0 sorry, 0 native_decide)
│   ├── DualSmaleAsymptotic/
│   │   ├── Basic.lean                 # Dual Smale quotient, scale invariance, parallel-axis identity
│   │   ├── WeierstrassAndStability.lean # Weierstrass canonical factor, AM-GM tail, lens overlap
│   │   ├── OriginCornerAlgebra.lean   # Small l^1, 1-outlier Fejer identity, 2-outlier antipodal h_20
│   │   ├── CapacityTruncation.lean    # Built-in lemniscate truncation & Lock 3 capacity elimination
│   │   ├── ACFAlgebra.lean            # 2D ACF dead-zone strictness & Maria-split triangle inequality
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
│   ├── paper/
│   │   ├── main.tex                   # Complete self-contained LaTeX preprint (v1.5)
│   │   └── main.pdf                   # Compiled PDF (tectonic, 0 Overfull \hbox)
│   ├── scripts/
│   │   ├── verify_multiconn.py        # 2D ACF monotonicity, USGC, UHRC, M1 suites (Lock 1)
│   │   ├── verify_lock2.py            # 80-600-digit mpmath + SymPy verification (Lock 2)
│   │   ├── verify_lock3.py            # 160-digit mpmath verification, 9 suites (Lock 3)
│   │   ├── verify_steepest_descent.py # 80-digit contour-descent & basin tests
│   │   ├── verify_entire_limit.py     # All-K Speiser 2D ACF, K=1..20 coinciding, K=2..6, window
│   │   ├── verify_multiscale_delta0.py# 140-digit super-log & balanced power-law suites
│   │   ├── verify_wave4_r2.py         # 120-digit Golden Inequality, fixed-K/growing-K_n & Cesaro-Fejer
│   │   ├── verify_r3_multiscale.py    # 160-digit R3 univalence, Bernoulli, compactified 2D ACF & Chebyshev
│   │   └── verify_finite_n_acf.py     # 50-digit finite-n 2D ACF, all-finite-n all-K, 4x Lock 3 (n=26) & Blaschke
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
```

## Roadmap

- **`v1`:** Complete self-contained proof of Main Theorems 1–4 (`mu != delta_0` completely closed).
- **`v1.1`:** All-$K$ Speiser entire-function closure via 2D ACF, complete fixed-$K$ all-scale closure, unconditional sub-exponential no-escape $L_n = e^{o(n)}$, and rescaled zero-excess compactness.
- **`v1.2`:** Added literature context and citations to Goel (Nov. 2026) and our prior finite-degree Lean 4 works ($n = 8, 9, 10$, $L^p$ transition, Stage-0 foundation).
- **`v1.3`:** Complete Wave-4 R2 & R3 breakthroughs — Exact Golden Inequality & growing-$K_n$ window ($|z_n| \ge \sqrt{30 K_n/n}$ and $K_n = o(\sqrt{\log n})$), complete fixed-$K$ escaping-outlier closure across all compactly supported rescaled limits, high-scale growing-$K_n$ closure, All-$n$/All-$K$ Cesàro–Fejér half-disk theorem, 4-line scale-invariant univalence bound ($k$-stars), 2-line real-positive Bernoulli closure (100% of real-positive $\delta_0$ clouds), and Compactified 2D ACF Contraction closing 100% of narrow complex sectors.
- **`v1.4`:** Added the first **pure-kernel Lean 4.36.0 formalization layer** (`lean/`, 55 audited theorems across 5 modules + GitHub Actions CI gate, 100% GREEN, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
- **`v1.5` (current):** **Universal Finite-$n$ 2D ACF Contraction** ($|na/\zeta_*|^2 \ge n/B'(1)$ via $z(w) = \zeta_*(1-e^{-w/n})$), **All-Finite-$n$, All-$K$ Exact-Cancellation Contraction** ($|n Q_{\mathrm{bulk}}| > \sqrt{n/(n-K)} > 1$ for every finite $n \ge 3$ and every $1 \le K \le n - 2$), **5-Line Principal Univalence Radius Bounds** ($n r_n/|\zeta_0| > 1 - e^{-\pi/2} \approx 0.79212$, $n r_n/H > 1/2$), **4× Sharpened Lock 3 Univalence Bound** (cutting the concrete roots-of-unity crossing from $n = 271$ down to **$n = 26$**), two sharp **Ramified Blaschke Derivative Inequalities**, and the **Compactness-Free Effective Lock 1 Architecture**.
- **`v2` (in progress):** Closing the final R2/R3 micro-residuals, quantitative USGC / effective $N_0$, unconditional all-$n$ bound $> 2/(5n)$, and expanding pure-kernel Lean 4.36.0 coverage (Wave 2 modules).
