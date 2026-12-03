# The Asymptotic Dual Smale Mean Value Conjecture for Non-Origin-Collapsing Polynomials

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Preprint (`v1`, December 3, 2026):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex)

---

## Main Results (`v1`)

For any normalized complex polynomial $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with inverse critical points $w_0 = 1, w_1, \dots, w_{n-2} \in \overline{\mathbb{D}} \setminus \{0\}$ ($\zeta_k = 1/w_k$), the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2007) asserts that

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

Inspired by Tao's (2022) weak-$\ast$ compactness proof of Sendov's conjecture for high-degree polynomials, we prove the **complete asymptotic Dual Smale Mean Value Conjecture for all non-origin-collapsing polynomials**:

- **Main Theorem 1 (Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta > 0$, there exists $N_0(\delta, \eta)$ such that for every degree $n \ge N_0(\delta, \eta)$ and every non-extremal $P \in \mathcal{P}_n$ with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$, we have $M_n(P) > 1$ strictly.
- **Main Theorem 2 (Universal Subharmonic Gradient Contraction, Conjecture P1 & UHRC):** A self-contained 15-line **2D Alt–Caffarelli--Friedman (ACF) monotonicity proof** establishes $|\nabla g| < 1$ strictly on $\{g < 0\}$ for *arbitrary* compactly supported measures (arbitrary connectivity/topology), unconditionally proving Conjecture (P1) via two-step balayage and weighted logarithmic equilibrium duality, plus the universal harmonic ratio contraction $G_\Omega|\nabla(P_\Omega/G_\Omega)| \le 1$ on arbitrary planar domains $\Omega \ni \infty$.
- **Main Theorem 3 (Uniform Punctured-Disk Dirac Exclusion, $0 < |z_*| \le 1$):** Quantitative $W_2 < 1$ stability (backed by a self-contained all-$n$ centered local ball at $\rho = 1/4$) paired with a rescaled-max $W_1$ stability theorem closes every nonzero Dirac limit $\mu = \delta_{z_*}$ with arbitrary $o(n)$ outliers and zero constant blowup along the critical lens boundary $\{|1 - z_*| = 1\} \setminus \{0\}$.
- **Main Theorem 4 (Explicit Finite-$n$ Zero-Mean Capacity Lower Bound):** Built-in lemniscate-capacity truncation plus a finite-$n$ principal univalence bound yields
  $$M_n(P) \ge 4^{-\frac{n}{K+1}} \left(\frac{\delta\,n}{10(n-1)}\min\!\left(\frac{1}{|m_1^{(n)}|},\;\sqrt{6(n-1)}\right)\right)^{\frac{K}{K+1}}, \qquad K = \#\{k : |w_k| \ge \delta\},$$
  unconditionally closing all $m_1(\mu) = 0, \mu \neq \delta_0$ (including flat potentials $U_\mu \equiv 0$, $\mu(\{0\}) > 0$, and super-exponentially tiny inverse critical points).
- **Theorem 5 (Partial $\mu = \delta_0$ Theorems):** Closes small $\ell^1$-norm ($\le 1.79$), all 1-outlier configurations ($n \ge 3$), all antipodal 2-outlier configurations ($n \ge 20$), drifting clusters above $C\sqrt{K/n}$, and sparse zero-mean regimes down to $K_n \ge \frac{(2\log 4 + \varepsilon)n}{\log n}$, isolating the sole remaining sub-$\sqrt{\log n/n}$ / multi-scale $\delta_0$ residual corner.

---

## Repository Structure

```text
dual-smale-asymptotic/
├── paper/
│   ├── main.tex                       # Complete self-contained LaTeX preprint (v1)
│   └── main.pdf                       # Compiled PDF (tectonic)
├── scripts/
│   ├── verify_multiconn.py            # 2D ACF monotonicity, USGC, UHRC, M1 suites (Lock 1)
│   ├── verify_lock2.py                # 80-600-digit mpmath + SymPy verification (Lock 2 & delta_0)
│   ├── verify_lock3.py                # 160-digit mpmath verification, 9 suites (Lock 3)
│   └── verify_steepest_descent.py     # 80-digit contour-descent & basin tests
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
```

## Roadmap

- **`v1` (current):** Complete self-contained analytic proof of Main Theorems 1–4 and Theorem 5 (`mu != delta_0` completely closed) + high-precision verification scripts.
- **`v2` (in progress):** Resolution of the remaining $\mu = \delta_0$ origin corner toward unconditional Dual Smale for all $n \ge N_0$.
- **`v3+` (planned):** Pure-kernel Lean 4 / Mathlib4 formalization of the finite-$n$ analytic theorems and the 2D ACF monotonicity proof.
