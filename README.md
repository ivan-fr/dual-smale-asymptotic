# The Asymptotic Dual Smale Mean Value Conjecture Outside the Origin-Collapsing Regime

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![CI](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/dual-smale-asymptotic/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24844522.svg)](https://doi.org/10.5281/zenodo.24844522)

**Author:** Ivan Besevic (ESIEE-IT, France; ORCID: `0009-0004-4124-1465`)  
**Zenodo Preprint (`v3.0`, `short_core.pdf` + companion `effective_lock1.pdf`):** [`10.5281/zenodo.24844522`](https://doi.org/10.5281/zenodo.24844522) ([all versions `10.5281/zenodo.24844521`](https://doi.org/10.5281/zenodo.24844521))  
**Short Core Paper (`16` pages, self-contained proof of Main Theorems 1–4):** [`paper/short_core.pdf`](paper/short_core.pdf) | [`paper/short_core.tex`](paper/short_core.tex)  
**Standalone Effective Lock 1 Note (`21` pages, self-contained proof of $N_0(0.5, 0.5) < 7.85 \times 10^{10}$):** [`paper/effective_lock1.pdf`](paper/effective_lock1.pdf) | [`paper/effective_lock1.tex`](paper/effective_lock1.tex)  
**Extended Preprint (`v3.0`, $\mu = \delta_0$ partial closures & all-$n$ tests):** [`paper/main.pdf`](paper/main.pdf) | [`paper/main.tex`](paper/main.tex)  
**Lean 4.36.0 Formalization (`596` audited auxiliary lemmas and polynomial-level theorems across `30` modules, CI green):** [`lean/`](lean/)  
**Version History:** [`CHANGELOG.md`](CHANGELOG.md)

---

## Scope and Main Results

This repository studies the **Dual Smale Mean Value Conjecture** (Dubinin–Sugawa 2009; Ng 2003) for normalized complex polynomials $P(z) = z + a_2 z^2 + \dots + a_n z^n \in \mathbb{C}[z]$ ($a_n \neq 0$, $n \ge 2$) with critical points $\zeta_0, \dots, \zeta_{n-2} \in \mathbb{C} \setminus \{0\}$ and normalized inverse critical points $w_k := 1/\zeta_k \in \overline{\mathbb{D}} \setminus \{0\}$ ($w_0 = 1$):

$$M_n(P) := \max_{0 \le j \le n-2} \left|n\,\frac{P(\zeta_j)}{\zeta_j}\right| \ge 1,$$

with equality if and only if $P(z) = \frac{1 - (1 - cz)^n}{nc}$.

**Positioning and scope.** Goel (2026) announced an ineffective asymptotic resolution of the conjecture for sufficiently large degrees $n \ge d_0$, together with the unconditional all-$n$ lower bound $M_n(P) \ge 2/5$. Independently, we develop a potential-theoretic method that proves the asymptotic conjecture with an **explicit polynomial degree threshold $N_0(\delta, \eta) = O(R_0^{5}\log R_0)$** ($R_0 := 1.001\cdot 4^{1/\eta}/\delta$; for instance, $N_0(0.5, 0.5) < 7.85 \times 10^{10}$) **outside the origin-collapsing corner $\mu = \delta_0$**—that is, for all polynomials whose empirical inverse-critical-point measures do not collapse weak-$\ast$ to the Dirac mass at the origin.

- **Main Theorem 1 (Effective Asymptotic Dual Smale for $\mu \neq \delta_0$):** For every $\delta, \eta \in (0, 1]$, every degree $n \ge N_0(\delta, \eta) = O(R_0^{5}\log R_0)$ ($N_0(0.5, 0.5) < 7.85 \times 10^{10}$, or $N_0(0.5, 0.5) < 8.0 \times 10^{10}$ with $>79\%$ outward-rounded tail margin), and every non-extremal $P \in \mathcal{P}_n$ with $\frac{1}{n-1}\#\{k : |w_k| \ge \delta\} \ge \eta$, one has $M_n(P) > 1$ strictly. The qualitative compactness proof is presented in [`paper/short_core.pdf`](paper/short_core.pdf) (16 pages), the complete self-contained effective Lock 1 proof leading to $N_0(0.5, 0.5) < 7.85 \times 10^{10}$ is isolated in [`paper/effective_lock1.pdf`](paper/effective_lock1.pdf) (21 pages, with line-by-line constant traceability in Table 1 and 50-digit outward-rounded `mpmath.iv` certification in [`scripts/certify_effective_lock1_iv.py`](scripts/certify_effective_lock1_iv.py)), and the arithmetic combination of the lock thresholds is verified in Lean 4 (`MainTheoremAndLock3.effective_N0_half_half_le_7_85e10`).
- **Main Theorem 2 (Universal Subharmonic Gradient Contraction, Conjecture P1, and UHRC):** Using a self-contained 15-line 2D Alt–Caffarelli–Friedman (ACF) monotonicity argument (applied via fixed-$\varepsilon$ mollification), we prove $|\nabla g| < 1$ strictly on $\{g < 0\}$ for every compactly supported Borel probability measure $\lambda$ with $g \ge 0$ on $\operatorname{supp}(\lambda)$ (which automatically excludes atoms and polar support, with no continuity or topological assumptions). Via two-step balayage (which accommodates arbitrary atoms in $\mu$), this implies Conjecture (P1) and the universal harmonic ratio contraction $G_\Omega|\nabla(P_\Omega/G_\Omega)| \le 1$ on arbitrary planar domains $\Omega \ni \infty$ with non-polar boundary.
- **Main Theorem 3 (Uniform Punctured-Disk Dirac Exclusion, $0 < |z_*| \le 1$):** Quantitative $W_2 < 1$ stability (backed by a self-contained all-$n$ centered local ball at $\rho = 1/4$) combined with a rescaled-max $W_1$ stability bound closes every nonzero Dirac limit $\mu = \delta_{z_*}$ with arbitrary $o(n)$ outliers and uniform constants across the critical lens boundary $\{|1 - z_*| = 1\} \setminus \{0\}$.
- **Main Theorem 4 (Explicit Finite-$n$ Zero-Mean Capacity Lower Bound):** Built-in truncation of the lemniscate capacity inequality paired with a principal univalence radius bound yields $M_n(P) \ge 4^{-\frac{n}{K+1}} \bigl(\frac{\delta\,n}{10(n-1)}\min(|m_1^{(n)}|^{-1},\,\sqrt{6(n-1)})\bigr)^{\frac{K}{K+1}}$ for all $n \ge 2$, closing $m_1(\mu) = 0, \mu \neq \delta_0$ without finite logarithmic energy assumptions.
- **Additional Analytic Results in [`paper/main.pdf`](paper/main.pdf):**
  - *Origin-collapsing corner $\mu = \delta_0$:* Partial closures via 2D ACF on Speiser entire limits (all fixed $K \ge 1$, all $c_* = 0$ in ACF-Q, universal $O(K\log K)$/$O(K)$ trapping for flat potentials with $|S_1^{(K)}| \le C K/\log K$ and exact $S^1$-balayage envelope), plus a local exterior-angle trichotomy for equilibrium clouds $\omega_E$ closing all $\beta_{\max} > \pi$ clouds, all UI sequences on $360^\circ$ asymmetric $\beta_{\max} < \pi$ clouds (via $\int_E \zeta^{-1}\,d\omega_E = 0$), all $D_n = O(1)$ minimal-type limits, and shifted-Chebyshev models at $\beta_{\max} = \pi$.
  - *All-$n$ geometric-function-theory bounds and methodological tests:* Sharp zero-mean ($a_2 = 0$) modulus and argument bounds ($U_n \ge 2$); a 5-line Conformal-Eikonal convex univalence bound ($F_{\mathrm{Eik}}(\frac{1}{4.31}, 1) \ge 0.8015$); a 3-line Fejér–GWS $60^\circ$-sector bound ($M_n \ge 1/2$, extended to radial-modulated sectors up to $180^\circ$ and Cesàro-$(C, 2)$ kernels); $\theta$-complete all-$n$ bounds showing $M_n > 2/5$ for $\lambda \in [0.928, 1]$, for $\alpha_{\mathrm{in}} \le 0, \lambda \ge 0.248$, for parabolic $S_2 \le 3.030\,\lambda^2$, and for $|K_{\mathrm{in}}| \le 4$ ($\le 5$ on $\lambda \le 0.64$, $\le 6$ on $\lambda \le 0.256$); and methodological tests of multi-point linear-combination GWS for $M_n > 2/5$ at $n \le 10$ and $9/10$ slices (+ $88.6\%$ of the remaining rim) at $n = 11$ (noting that the stronger $M_n \ge 1$ is already established for $n \le 11$ by separate finite-degree formalizations).
  - *Surviving open regimes:* (a) Inside $\mu = \delta_0$: ultra-slow-cancellation $\frac{K}{\log K} \ll |S_1^{(K)}| \ll K$ dense flat ACF-Q, high-drift $\sigma = \delta_0$, knife-edge $\beta_{\max} = \pi$ non-lattice smooth curved arcs, non-UI $\beta_{\max} < \pi$ sequences, and non-equilibrium zero-excess measures with an interior half-disk germ at $0$; (b) For hypothesis-free all-$n$ bounds exceeding $2/5$: general Deep Case 2 with $n \ge 11$, $\theta < 1/4.31$, $|K_{\mathrm{in}}| \ge 5$, $S_{\mathrm{in}} > 0.5009\,S_1$, and either $\lambda < 0.248$ ($|K_{\mathrm{in}}| \ge 7$) or $\lambda \in [0.248, 0.928), \alpha_{\mathrm{in}} > 0$.

---

## Scope of the Lean 4 Formalization and Python Scripts

**Lean 4.36.0 (`lean/`):** Main Theorems 1–4 are proved on paper in [`paper/short_core.pdf`](paper/short_core.pdf) (16-page qualitative core), [`paper/effective_lock1.pdf`](paper/effective_lock1.pdf) (21-page self-contained effective Lock 1 proof), and [`paper/main.pdf`](paper/main.pdf) (extended monograph). The companion `lean/` directory formalizes **596 machine-checked auxiliary lemmas and polynomial-level theorems across 30 modules**, verified on CI with zero `sorry`, zero `admit`, zero `native_decide`, and an automated `#print axioms` audit (`CheckAxioms.lean`) restricting every declaration to `[propext, Classical.choice, Quot.sound]`. For an actual Mathlib polynomial `P : Polynomial ℂ` (via the FTC bridge `eval_div_eq_dualSmaleQ_poly`), **both Lock 2 and Lock 3 (Main Theorem 4) are proved unconditionally inside Lean 4**, leaving only a single non-circular analytic input (`Lock1PotentialAndTailInput`) in Main Theorem 1:
- **Lock 2 (proved unconditionally in Lean 4):** [`UnconditionalLock2.lean`](lean/DualSmaleAsymptotic/UnconditionalLock2.lean) proves Wave-10 Lock 2 (`lock2_wave10_unconditional_poly`) without analytic hypotheses for every non-extremal `P : Polynomial ℂ` (`0 < varAbs`) with $1/R_0 < \|m_1^{(n)}\|$, $R^2 \operatorname{Var}(\mu_n) \le 0.55$, and $n \ge 140 R_0^4 + 60001$ (Centered Local Ball at $\rho = 1/4$, Branches 1a/1b, and Chebyshev-free Branches 2.1/2.2 via `variance_modulus_miracle`, Weierstrass perturbation, and AM–GM tails).
- **Lock 3 / Main Theorem 4 (proved unconditionally in Lean 4):** [`PrincipalUnivalenceLock3.lean`](lean/DualSmaleAsymptotic/PrincipalUnivalenceLock3.lean) proves unconditionally the principal univalence radius lower bound of Lemma `lem:univalence` (uniform derivative bound $\|P'(z) - 1\| < 2/5$, Noshiro–Warschawski injectivity, Picard covering of $B(0, \frac{3}{5}R)$, critical-point exclusion, and clopen sublevel separation), and [`UnconditionalLock3.lean`](lean/DualSmaleAsymptotic/UnconditionalLock3.lean) discharges `LemniscateConnectedAndCapacity` completely inside Lean 4 (`lemniscateConnectedAndCapacity_unconditional`: super-critical sublevel connectedness via finite covering-map radial homotopy lifting + Maximum Modulus Principle, and the capacity bound via radial projection $Q_{\mathrm{rad}}(t) = \prod_\alpha (t - |\alpha|)$ + Chebyshev minimax on $[0, L]$). Together they prove Main Theorem 4 (`lock3_main_theorem4_unconditional_poly`, `lock3_strict_gt_one_unconditional_poly`) and the combined Main Theorem 1 (`main_theorem_1_unconditional_lock2_lock3_poly`) with zero Lock 2 or Lock 3 hypotheses.
- **Lock 1 (Step 1 contour asymptotic & exponential tail monotonicity proved in Lean 4; reduced to P1 witness + outer tail):** [`EffectiveLock1Reduction.lean`](lean/DualSmaleAsymptotic/EffectiveLock1Reduction.lean) proves unconditionally for every `P : Polynomial ℂ` the complete Step 1 second-order Laplace asymptotic on $[0, \frac{1}{100R}] \cup [\frac{1}{100R}, \frac{1}{R}]$ (`step1_second_order_asymptotic_poly`, via the cubic Weierstrass canonical factor and AM–GM) and monotonicity of the outer exponential tail for all $n \ge 7.85 \times 10^{10}$ (`lock1_outer_tail_lt_half_half`), leaving `Lock1PotentialAndTailInput` (the quantitative P1 modulus margin $\|w_{j_*}\|/\|m_1^{(n)}\| \ge 1 + M_{2+}\widetilde\Delta_*$ and the outer contour tail between $\overline{m_1^{(n)}}$ and $\zeta_{j_*}$, proved in [`paper/effective_lock1.pdf`](paper/effective_lock1.pdf) and certified in 50-digit `mpmath.iv`) as the sole remaining analytic input in `main_theorem_1_unconditional_lock2_lock3_poly`.
- **Threshold assembly:** [`MainTheoremAndLock3.lean`](lean/DualSmaleAsymptotic/MainTheoremAndLock3.lean) certifies `effective_N0_half_half_le_7_85e10` ($N_0(0.5, 0.5) < 7.85 \times 10^{10}$).

**Python verification scripts (`scripts/`):** The 27 standalone scripts (`mpmath`, `sympy`, `numpy`) fall into two distinct categories:
1. *Outward-rounded interval certifications:*
   - [`scripts/certify_effective_lock1_iv.py`](scripts/certify_effective_lock1_iv.py) (pure `mpmath.iv` at 50-digit precision, zero `numpy`, zero floating-point grid scans, ~24s in CI): rigorously certifies every constant and continuous inequality of Sections 2–5 of [`paper/effective_lock1.pdf`](paper/effective_lock1.pdf) — the 15-tier Cantelli–Parseval USGC ($m_{f,\mathrm{sc}}(32.032) \ge 0.05944$), all six global Case-B $K$-constants, continuous $R \in [1.24, \infty)$ 2-tier containment and Disjoint-Max Case B via $u = 1/R \in [0, 25/31]$, continuous 2D Valley Bridge Case 2 angular sectors and Case 4 branch overlaps, $C_4(32.032) \ge 0.013566$, $C_4(\infty) > 0.0024$, $c_*(32.032) \ge 1.057 \times 10^{-9}$, $\widetilde\Delta_*(32.032) \ge 3.268 \times 10^{-10}$, and the final degree threshold at $7.85 \times 10^{10}$ ($4.39\%$ outward-rounded tail margin; $1.7\%$ under the truncated Lean constants), $8.0 \times 10^{10}$ ($>79\%$ outward-rounded tail margin), and all five Table-2 pairs.
   - `verify_wave10_case2.py` through `verify_wave15_n11_walla.py`: `mpmath.iv` and outward-rounded branch-and-bound certifications of explicit finite-dimensional inequalities used in Section 3 of `paper/main.pdf`.
2. *Numerical consistency checks* (`verify_multiconn.py`, `verify_lock2.py`, `verify_lock3.py`, `verify_steepest_descent.py`, `verify_wave10_n0.py`, `verify_wave15_delta0_splus.py`, etc.): high-precision checks of intermediate inequalities and adversarial test families, serving as sanity checks rather than proofs of Main Theorems 1–4.

In GitHub Actions CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)), the Lean 4 build + axiom audit and **26 of the 27 Python scripts** (including `scripts/certify_effective_lock1_iv.py`) run automatically on every push and pull request; the remaining 11-minute 6D script (`scripts/verify_wave15_n11_walla.py`) is available via manual `workflow_dispatch` or locally via `python3 scripts/verify_wave15_n11_walla.py`.

---

## Repository Structure

```text
dual-smale-asymptotic/
├── .github/workflows/ci.yml           # Lean 4.36.0 build + axiom gate + Python verification CI
├── lean/                              # 596 audited auxiliary lemmas & polynomial theorems (30 modules)
│   ├── DualSmaleAsymptotic/
│   │   ├── Basic.lean                 # Dual Smale quotient, scale invariance, parallel-axis identity
│   │   ├── WeierstrassAndStability.lean # Weierstrass canonical factor, AM-GM tail, lens overlap
│   │   ├── OriginCornerAlgebra.lean   # Small l^1, 1-outlier Fejer identity, 2-outlier antipodal h_20
│   │   ├── CapacityTruncation.lean    # Built-in lemniscate truncation & Lock 3 capacity elimination
│   │   ├── ACFAlgebra.lean            # 2D ACF dead-zone strictness & Maria-split triangle inequality
│   │   ├── GoldenAndBernoulli.lean    # Golden inequality & real-positive Bernoulli bound
│   │   ├── CesaroFejerHalfDisk.lean   # Hockey-stick, Cesaro-Fejer & all-n/all-K half-disk lemma
│   │   ├── CenteredLocalBallCore.lean # Self-contained all-n >= 15 centered local ball (rho = 1/4)
│   │   ├── EffectiveLockCore.lean     # W2 Lock 2 AM-GM tail, mass-term 2D ACF & univalence
│   │   ├── PerturbedACFCore.lean      # Perturbed 2D ACF Koebe identity, sharp K=1 & J1+J2
│   │   ├── GraceHeawoodUnivalence.lean# Grace-Heawood univalence & Beurling-Green bound
│   │   ├── EffectiveThresholdAssembly.lean # Step-1 bounds, Maria-split elim & 3-regime assembly
│   │   ├── N0CrusherCore.lean         # Tangent lemma, Segment-2, Step 1 & decoupled Lock 2
│   │   ├── RGCascadeAndU0Core.lean    # RG telescoping (21/13), saddle & |zP'/P|<=sqrt(n) on U0
│   │   ├── SuperCrusherCore.lean      # Rouche Lock 3, 2sqrt(1+x)+x-2 AM-GM & O(R0^6 log R0) bounds
│   │   ├── FinalClosuresCore.lean     # Cartan-circle R2-i, radial balance, V-shape & k-stars
│   │   ├── ValleyBridgeCore.lean      # 4-Band Valley Bridge, 15-tier Cantelli & Disjoint-Max
│   │   ├── Case2AndMasterMeasureCore.lean # theta-exclusion, Master Measure, Wedge-Lune & n = 3
│   │   ├── RealAndKStarCore.lean      # All-n real-axis, cross-cloud, k-star B(k,m) & quadrupole
│   │   ├── LocalACFAndZeroMeanCore.lean # Degree-independent Local 2D ACF, sharp a_2=0 & n=3..7
│   │   ├── DeepCase2Core.lean         # Golden M_2, Caratheodory-Toeplitz, Bootstrap, I_1 & Gronwall
│   │   ├── Wave12GWSAndUnivalenceCore.lean # GWS n=7 sixth-root, Telescoped E_1, Sharp Univalence & Polya
│   │   ├── Wave13ConformalEikonalCore.lean # Conformal-Eikonal pullback, S_2 algebra, banded GWS & Gronwall
│   │   ├── Wave14FejerAndWallACore.lean # 3-line Fejer-GWS 60-deg cone, Prefix Dichotomy, Hessians & Parabolic
│   │   ├── Wave15Delta0AndWallACore.lean # Two-tier signed prefix [0.928,1], Cesaro-(C,2), trapping & trichotomy
│   │   ├── MainTheoremAndLock3.lean   # Real P : Polynomial ℂ Main Thm 1, Lock 3 & N0(1/2,1/2) < 7.85e10
│   │   ├── PrincipalUnivalenceLock3.lean # Unconditional Lemma lem:univalence & single-input Lock 3
│   │   ├── UnconditionalLock2.lean    # Unconditional Wave-10 Lock 2 for real P : Polynomial ℂ
│   │   ├── EffectiveLock1Reduction.lean # Unconditional Step 1 asymptotic & non-circular Lock 1 reduction
│   │   ├── UnconditionalLock3.lean    # Unconditional LemniscateConnectedAndCapacity, Main Thm 4 & Lock 3
│   │   └── CheckAxioms.lean           # Strict [propext, Classical.choice, Quot.sound] audit (596 items)
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   └── lean-toolchain
├── paper/
│   ├── short_core.tex                 # Standalone 16-page qualitative core article (Main Theorems 1-4)
│   ├── short_core.pdf                 # Compiled core article (16 pages, 0 Overfull \hbox, 0 Undefined)
│   ├── effective_lock1.tex            # Standalone 21-page Effective Lock 1 proof (N0 < 7.85e10)
│   ├── effective_lock1.pdf            # Compiled Effective Lock 1 note (21 pages, 0 Overfull, 0 Undefined)
│   ├── main.tex                       # Full extended preprint (v3.0)
│   └── main.pdf                       # Compiled extended preprint (tectonic, 0 Overfull \hbox, 0 Undefined)
├── scripts/                           # 27 standalone Python/mpmath/SymPy scripts (incl. certify_effective_lock1_iv.py)
├── CHANGELOG.md                       # Complete version history (v1 to v3.0)
├── LICENSE                            # MIT License
└── README.md
```

## Reproducing Numerical Checks Locally

Requires Python 3 with `mpmath`, `sympy`, and `numpy`:

```bash
python3 scripts/certify_effective_lock1_iv.py
for s in scripts/verify_*.py; do
  echo "=== $s ==="
  python3 "$s"
done
```
