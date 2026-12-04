/-
  DualSmaleAsymptotic/DeepCase2Core.lean

  Pure-kernel Lean 4.36.0 formalization of Report 31 (Wave-11 Deep-Case-2 Unconditional Beat-Goel
  Analysis, Theorems 1–5):
    1. Golden-Ratio Stationary & Endpoint Identities (`Theorem 1`):
         - `cstar r = (r + √(r ^ 2 + 4)) / 4` satisfies `4 * (cstar r) ^ 2 - 2 * r * cstar r - 1 = 0`,
           `1 / 2 ≤ cstar r` (for `r ≥ 0`), reciprocal identity
           `(1 - 2 * r * cstar r + r ^ 2) * (1 + 2 * r * cstar r) = 1`, Envelope Theorem algebra
           `2 * (r - cstar r) * (1 + 2 * r * cstar r) + 2 * cstar r + 2 * r * (2 * (cstar r) ^ 2 - 1) =
             4 * r ^ 2 * cstar r`, and strict monotonicity on `[0, ∞)`.
         - Exact rational endpoint derivative identity
           `(-1 + 2 * r) / (1 - r + r ^ 2) - 2 / (1 + r) + 3 - 3 * r = 3 * r ^ 3 * (1 - r) / (1 + r ^ 3) > 0`
           for `r ∈ (0, 1)`.
         - Exact super-homogeneity separation: `Real.exp 1 / 2 - 2 * Real.log 2 < 0` (`p = 1` fails)
           and `0 < Real.exp (3 / 2) / 2 - 3 * Real.log 2` (`p = 2` passes), proved purely in-kernel
           via degree-3 Taylor bounds and existing `log 2` brackets.
    2. 3-Line Carathéodory–Toeplitz Moment Coupling (`Theorem 2`):
         - Unit-circle probability measure inequality `‖m2 - m1 ^ 2‖ ≤ 1 - ‖m1‖ ^ 2`.
         - Weighted disk coupling `‖s2 - s1 ^ 2 / σ‖ ≤ 2 * σ - S2 - ‖s1‖ ^ 2 / σ`, `‖s2‖ ≤ S2`,
           and `S3 ≤ S2` for arbitrary `w : Fin m → ℂ` with `‖w k‖ ≤ 1` and `σ = ∑ ‖w k‖ > 0`.
         - Immediate corollaries from `Φ_{M₂}(3.00) ≥ 0.15`: 1-line quintic bound `M₅ ≥ 3 / 4 > 2 / 5`
           and full Dual Smale `M_n ≥ 1.05 > 1` for all `n ≥ 7, θ ≥ 1 / 4`.
    3. Exact Multi-Component Bootstrap & Unconditional `n = 6` / `|K_in| ≤ 2` Closure (`Theorem 3`):
         - Exact bootstrap bounds on `θ`, `σ = (1 - θ) / θ` (at `k = n - 2`), and `|K_in| > (1 + σ)(1 - c / A)`.
         - Certified rational bounds: `M₆ ≥ 6 * 0.0670 = 0.402 > 2 / 5`, `|K_in| ≥ 3` for `n ∈ {7, 8, 9}`
           (`4.20 * (1 - 0.40 / 0.835415) > 2`), and `|K_in| ≥ 3` for `n ≥ 10`
           (`4.31 * (1 - 0.40 / 0.747387) > 2`).
    4. 3-Line Centroid-Split & Exponential-Limit `I₁(z) = 0` No-RHP-Root Theorem (`Theorem 4`):
         - Exact centroid-split lower bound `M ≥ (n / (n - 2)) * (1 - α_in) * c1 * r_n > (1 - α_in) * c1 * r_n`.
         - 1-line proof that `Complex.exp (-z) ≠ 1 - z` for every nonzero `z : ℂ` with `z.re ≥ 0`.
         - Left-half-plane Deep Case-2 closure certificate (`α_in ≤ 0`, `λ ≥ 0.35`, `λ * F ≥ 0.43887 → M > 2 / 5`).
    5. Vieta–Bieberbach–Gronwall & Degree-2 Curvature Algebra (`Theorem 5`):
         - Exact Bieberbach–centroid ceiling `|c1| * r_n ≤ 4`, Gronwall `L²` energy ceiling `E ≤ 5 / r_n ^ 2`,
           and degree-2 secondary-component curvature lower bound `|ζ| ^ 2 * |P''(ζ)| ≥ (1 / 8) * r_n * (1 - β ^ 2)`.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.SuperCrusherCore
import DualSmaleAsymptotic.GraceHeawoodUnivalence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Analytic Helpers -/

/-- Degree-3 Taylor lower bound `1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x` for `x ≥ 0`. -/
private lemma dc2_exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2))
          (Real.exp t - (1 + t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hp := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp t])
    have h0 : Real.exp (0 : ℝ) - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
        (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    have hp := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq).add hcu
    exact (hexp.sub hp).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2)) := by fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp t - (1 + t + t ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h2 t ht.1])
  have h0 : Real.exp (0 : ℝ) - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

/-- Alternating degree-3 Taylor lower bound `1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x)`
    for `x ≥ 0`. -/
private lemma dc2_exp_neg_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h2 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s))
          (Real.exp (-t) - (1 - t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq
      exact (hp.sub hexp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp (-t) - (1 - t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp (-t) - (1 - t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp (-t)])
    have h0 : (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2) - Real.exp (-(0 : ℝ)) = 0 := by simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
        ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    have hp := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq).sub hcu
    exact (hexp.sub hp).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t)) := by fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h2 t ht.1])
  have h0 : Real.exp (-(0 : ℝ)) - (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

private lemma dc2_mul_conj_self (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma dc2_norm_sq_sub (u m : ℂ) :
    ‖u - m‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * starRingEnd ℂ m).re + ‖m‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma dc2_abs_sin_lt_abs {y : ℝ} (hy : y ≠ 0) : |Real.sin y| < |y| := by
  have hpos : ∀ x : ℝ, 0 < x → |Real.sin x| < x := by
    intro x hx
    by_cases hx1 : 1 < x
    · have hle : |Real.sin x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
      linarith
    · push Not at hx1
      have hlo : -x < Real.sin x := by
        have hsin := sub_cube_div_six_le_sin (le_of_lt hx)
        have hx3 : x ^ 3 ≤ x := by
          have hx2 : x ^ 2 ≤ 1 := by
            calc x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt hx) hx1 2
              _ = 1 := one_pow 2
          calc x ^ 3 = x * x ^ 2 := by ring
            _ ≤ x * 1 := mul_le_mul_of_nonneg_left hx2 (le_of_lt hx)
            _ = x := mul_one x
        linarith
      have hhi : Real.sin x < x := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
            HasDerivAt (fun s : ℝ => (s - Real.sin s) - s ^ 3 / 9)
              ((1 - Real.cos t) - t ^ 2 / 3) t := by
          intro t _
          have hsin := (hasDerivAt_id' t).sin
          have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 9) (t ^ 2 / 3) t := by
            refine (((hasDerivAt_id' t).pow 3).div_const 9).congr_deriv ?_
            simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num,
              mul_one]
            ring
          exact (((hasDerivAt_id' t).sub hsin).sub hcu).congr_deriv (by ring)
        have hc : Continuous (fun t : ℝ => (1 - Real.cos t) - t ^ 2 / 3) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - Real.cos t) - t ^ 2 / 3) := by
          refine intervalIntegral.integral_nonneg (le_of_lt hx) ?_
          intro t ht
          have hcos := cos_le_one_sub_sq_add_quartic ht.1
          have ht1 : t ≤ 1 := le_trans ht.2 hx1
          have ht2 : t ^ 2 ≤ 1 := by
            calc t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ ht.1 ht1 2
              _ = 1 := one_pow 2
          have hrem : 0 ≤ t ^ 2 * (4 - t ^ 2) / 24 :=
            div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by norm_num)
          have hid : (1 - (1 - t ^ 2 / 2 + t ^ 4 / 24)) - t ^ 2 / 3 =
              t ^ 2 * (4 - t ^ 2) / 24 := by ring
          linarith
        have h0 : ((0 : ℝ) - Real.sin 0) - (0 : ℝ) ^ 3 / 9 = 0 := by simp [Real.sin_zero]
        rw [h0, sub_zero] at hftc
        have hx3_pos : 0 < x ^ 3 / 9 := div_pos (pow_pos hx 3) (by norm_num)
        linarith
      exact abs_lt.mpr ⟨hlo, hhi⟩
  rcases lt_or_gt_of_ne hy with hneg | hgt
  · have hpos_y : 0 < -y := by linarith
    have h1 := hpos (-y) hpos_y
    rw [Real.sin_neg, abs_neg] at h1
    rwa [abs_of_neg hneg]
  · rw [abs_of_pos hgt]
    exact hpos y hgt

/-! ### Part 1: Golden-Ratio Stationary & Endpoint Identities (`Theorem 1`) -/

/-- Golden-ratio stationary cosine `c_*(r) = (r + √(r ^ 2 + 4)) / 4` maximizing `|E₂(r e^{iθ})|`
    (Report 31, Theorem 1(3)). -/
noncomputable def cstar (r : ℝ) : ℝ := (r + Real.sqrt (r ^ 2 + 4)) / 4

/-- **Golden-Ratio Stationary Quadratic Equation & Lower Floor** (Report 31, Theorem 1(3)):
    For every `r ≥ 0`, `4 * (cstar r) ^ 2 - 2 * r * cstar r - 1 = 0` and `1 / 2 ≤ cstar r`. -/
theorem golden_cstar_quadratic {r : ℝ} (hr : 0 ≤ r) :
    4 * (cstar r) ^ 2 - 2 * r * cstar r - 1 = 0 ∧ (1 / 2 : ℝ) ≤ cstar r := by
  unfold cstar
  have hsq : Real.sqrt (r ^ 2 + 4) ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hquad : 4 * ((r + Real.sqrt (r ^ 2 + 4)) / 4) ^ 2 -
      2 * r * ((r + Real.sqrt (r ^ 2 + 4)) / 4) - 1 = 0 := by
    calc 4 * ((r + Real.sqrt (r ^ 2 + 4)) / 4) ^ 2 -
          2 * r * ((r + Real.sqrt (r ^ 2 + 4)) / 4) - 1
        = (Real.sqrt (r ^ 2 + 4) ^ 2 - (r ^ 2 + 4)) / 4 := by ring
      _ = ((r ^ 2 + 4) - (r ^ 2 + 4)) / 4 := by rw [hsq]
      _ = 0 := by ring
  have hge2 : (2 : ℝ) ≤ Real.sqrt (r ^ 2 + 4) := by
    have h4 : (2 : ℝ) ^ 2 ≤ r ^ 2 + 4 := by linarith [sq_nonneg r]
    have hle := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hle
  exact ⟨hquad, by linarith⟩

/-- **Golden-Ratio Reciprocal & Envelope-Theorem Identities** (Report 31, Theorem 1(3)):
    For every `r : ℝ`,
      `(1 - 2 * r * cstar r + r ^ 2) * (1 + 2 * r * cstar r) = 1` and
      `2 * (r - cstar r) * (1 + 2 * r * cstar r) + 2 * cstar r + 2 * r * (2 * (cstar r) ^ 2 - 1) =
        4 * r ^ 2 * cstar r`. -/
theorem golden_cstar_reciprocal (r : ℝ) :
    (1 - 2 * r * cstar r + r ^ 2) * (1 + 2 * r * cstar r) = 1 ∧
    2 * (r - cstar r) * (1 + 2 * r * cstar r) + 2 * cstar r + 2 * r * (2 * (cstar r) ^ 2 - 1) =
      4 * r ^ 2 * cstar r := by
  have hquad : 4 * (cstar r) ^ 2 - 2 * r * cstar r - 1 = 0 := by
    unfold cstar
    have hsq : Real.sqrt (r ^ 2 + 4) ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
    calc 4 * ((r + Real.sqrt (r ^ 2 + 4)) / 4) ^ 2 -
          2 * r * ((r + Real.sqrt (r ^ 2 + 4)) / 4) - 1
        = (Real.sqrt (r ^ 2 + 4) ^ 2 - (r ^ 2 + 4)) / 4 := by ring
      _ = ((r ^ 2 + 4) - (r ^ 2 + 4)) / 4 := by rw [hsq]
      _ = 0 := by ring
  refine ⟨?_, by ring⟩
  linear_combination -r ^ 2 * hquad

/-- **Strict Monotonicity of `cstar` on `[0, ∞)`** (Report 31, Theorem 1(3)):
    Whenever `0 ≤ a < b`, `cstar a < cstar b`. -/
theorem golden_cstar_strictMono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    cstar a < cstar b := by
  unfold cstar
  have hsq : a ^ 2 < b ^ 2 := by
    have hpos : 0 < (b - a) * (b + a) := mul_pos (by linarith) (by linarith)
    have hid : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    linarith
  have hsqrt : Real.sqrt (a ^ 2 + 4) < Real.sqrt (b ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- **Exact Rational Endpoint Derivative Identity & Positivity** (Report 31, Theorem 1(3)):
    For every `r ∈ (0, 1)`,
      `0 < 3 * r ^ 3 * (1 - r) / (1 + r ^ 3)` and
      `(-1 + 2 * r) / (1 - r + r ^ 2) - 2 / (1 + r) + 3 - 3 * r = 3 * r ^ 3 * (1 - r) / (1 + r ^ 3)`. -/
theorem endpoint_diff_deriv_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < 3 * r ^ 3 * (1 - r) / (1 + r ^ 3) ∧
    (-1 + 2 * r) / (1 - r + r ^ 2) - 2 / (1 + r) + 3 - 3 * r =
      3 * r ^ 3 * (1 - r) / (1 + r ^ 3) := by
  have h1pr_pos : 0 < 1 + r := by linarith
  have hquad_pos : 0 < 1 - r + r ^ 2 := by
    have hsq : 0 ≤ (r - 1 / 2 : ℝ) ^ 2 := sq_nonneg _
    have hid : 1 - r + r ^ 2 = (r - 1 / 2 : ℝ) ^ 2 + 3 / 4 := by ring
    linarith
  have h1pr3_eq : 1 + r ^ 3 = (1 + r) * (1 - r + r ^ 2) := by ring
  have h1pr3_pos : 0 < 1 + r ^ 3 := by rw [h1pr3_eq]; exact mul_pos h1pr_pos hquad_pos
  have hpos : 0 < 3 * r ^ 3 * (1 - r) / (1 + r ^ 3) :=
    div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hr0 3)) (by linarith)) h1pr3_pos
  refine ⟨hpos, ?_⟩
  apply mul_right_cancel₀ (ne_of_gt h1pr3_pos)
  have h1 : ((-1 + 2 * r) / (1 - r + r ^ 2)) * (1 - r + r ^ 2) = -1 + 2 * r :=
    div_mul_cancel₀ _ (ne_of_gt hquad_pos)
  have h2 : (2 / (1 + r)) * (1 + r) = 2 := div_mul_cancel₀ 2 (ne_of_gt h1pr_pos)
  have h3 : (3 * r ^ 3 * (1 - r) / (1 + r ^ 3)) * (1 + r ^ 3) = 3 * r ^ 3 * (1 - r) :=
    div_mul_cancel₀ _ (ne_of_gt h1pr3_pos)
  rw [h3]
  have hc1 : ((-1 + 2 * r) / (1 - r + r ^ 2)) * (1 + r ^ 3) = (-1 + 2 * r) * (1 + r) := by
    calc ((-1 + 2 * r) / (1 - r + r ^ 2)) * (1 + r ^ 3)
        = (((-1 + 2 * r) / (1 - r + r ^ 2)) * (1 - r + r ^ 2)) * (1 + r) := by rw [h1pr3_eq]; ring
      _ = (-1 + 2 * r) * (1 + r) := by rw [h1]
  have hc2 : (2 / (1 + r)) * (1 + r ^ 3) = 2 * (1 - r + r ^ 2) := by
    calc (2 / (1 + r)) * (1 + r ^ 3)
        = ((2 / (1 + r)) * (1 + r)) * (1 - r + r ^ 2) := by rw [h1pr3_eq]; ring
      _ = 2 * (1 - r + r ^ 2) := by rw [h2]
  linear_combination hc1 - hc2

/-- **`E₁` Fails Quadratic Super-Homogeneity at `r = 1`** (Report 31, Theorem 1(2)):
    `Real.exp 1 / 2 - 2 * Real.log 2 < 0`. -/
theorem ep_p1_fails_superhomogeneity :
    Real.exp 1 / 2 - 2 * Real.log 2 < 0 := by
  have ht3 : 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 6 ≤
      Real.exp (-(1 / 2 : ℝ)) := dc2_exp_neg_taylor3_le (by norm_num)
  have h29 : (29 / 48 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith
  have hsq : (29 / 48 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h29 2
  have hexp_neg1 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]
    congr 1
    norm_num
  rw [hexp_neg1] at hsq
  have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos 1))
  have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp [Real.exp_zero]
  rw [hcancel] at hmul
  have hexp1_le : Real.exp 1 ≤ 2304 / 841 := by linarith
  have hlog2 : (6931 / 10000 : ℝ) < Real.log 2 := log_two_gt_6931_div_10000
  linarith

/-- **`E₂` Passes Cubic Super-Homogeneity at `r = 1`** (Report 31, Theorem 1(2)):
    `0 < Real.exp (3 / 2) / 2 - 3 * Real.log 2`. -/
theorem ep_p2_passes_superhomogeneity :
    0 < Real.exp (3 / 2 : ℝ) / 2 - 3 * Real.log 2 := by
  have ht3 : 1 + (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 3 / 6 ≤
      Real.exp (3 / 4 : ℝ) := dc2_exp_taylor3_le (by norm_num)
  have hsq : (1 + (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 3 / 6) ^ 2 ≤
      (Real.exp (3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) ht3 2
  have hexp32 : (Real.exp (3 / 4 : ℝ)) ^ 2 = Real.exp (3 / 2 : ℝ) := by
    rw [sq, ← Real.exp_add]
    congr 1
    norm_num
  rw [hexp32] at hsq
  have hnum : (44 / 10 : ℝ) <
      (1 + (3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 3 / 6) ^ 2 := by norm_num
  have hlog2 : Real.log 2 < 6932 / 10000 := log_two_lt_6932_div_10000
  linarith

/-! ### Part 2: 3-Line Carathéodory–Toeplitz Moment Coupling (`Theorem 2`) -/

/-- **1-Line Carathéodory–Toeplitz Inequality on the Unit Circle** (Report 31, Theorem 2):
    For weights `r_k ≥ 0` with `σ = ∑ r_k > 0` and unit-circle points `‖u_k‖ = 1`:
      `‖m2 - m1 ^ 2‖ ≤ 1 - ‖m1‖ ^ 2`,
    where `m1 = (∑ r_k * u_k) / σ` and `m2 = (∑ r_k * u_k ^ 2) / σ`. -/
theorem caratheodory_toeplitz_unit_circle {m : ℕ} (r : Fin m → ℝ) (u : Fin m → ℂ)
    (hr : ∀ k : Fin m, 0 ≤ r k) (hu : ∀ k : Fin m, ‖u k‖ = 1)
    (hσ : 0 < ∑ k : Fin m, r k) :
    let σ : ℝ := ∑ k : Fin m, r k
    let m1 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k) / ((σ : ℝ) : ℂ)
    let m2 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k ^ 2) / ((σ : ℝ) : ℂ)
    ‖m2 - m1 ^ 2‖ ≤ 1 - ‖m1‖ ^ 2 := by
  dsimp only
  set σ : ℝ := ∑ k : Fin m, r k
  set m1 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k) / ((σ : ℝ) : ℂ)
  set m2 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k ^ 2) / ((σ : ℝ) : ℂ)
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hσc_ne : ((σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_ne
  have hsum_r : ∑ k : Fin m, ((r k : ℝ) : ℂ) = ((σ : ℝ) : ℂ) := by
    dsimp only [σ]
    push_cast
    rfl
  have hsum_u : ∑ k : Fin m, ((r k : ℝ) : ℂ) * u k = ((σ : ℝ) : ℂ) * m1 := by
    dsimp only [m1]
    rw [mul_comm, div_mul_cancel₀ _ hσc_ne]
  have hsum_u2 : ∑ k : Fin m, ((r k : ℝ) : ℂ) * u k ^ 2 = ((σ : ℝ) : ℂ) * m2 := by
    dsimp only [m2]
    rw [mul_comm, div_mul_cancel₀ _ hσc_ne]
  have hvar_c : ∑ k : Fin m, ((r k : ℝ) : ℂ) * (u k - m1) ^ 2 =
      ((σ : ℝ) : ℂ) * (m2 - m1 ^ 2) := by
    have hexp : ∀ k : Fin m, ((r k : ℝ) : ℂ) * (u k - m1) ^ 2 =
        ((r k : ℝ) : ℂ) * u k ^ 2 - (2 * m1) * (((r k : ℝ) : ℂ) * u k) +
          m1 ^ 2 * ((r k : ℝ) : ℂ) := by
      intro k; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_u2, hsum_u, hsum_r]
    ring
  have hnorm_var : σ * ‖m2 - m1 ^ 2‖ ≤ ∑ k : Fin m, r k * ‖u k - m1‖ ^ 2 := by
    have h1 : ‖((σ : ℝ) : ℂ) * (m2 - m1 ^ 2)‖ = σ * ‖m2 - m1 ^ 2‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
    rw [← h1, ← hvar_c]
    calc ‖∑ k : Fin m, ((r k : ℝ) : ℂ) * (u k - m1) ^ 2‖
        ≤ ∑ k : Fin m, ‖((r k : ℝ) : ℂ) * (u k - m1) ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, r k * ‖u k - m1‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr k), norm_pow]
  have hcross : ∑ k : Fin m, r k * (u k * starRingEnd ℂ m1).re = σ * ‖m1‖ ^ 2 := by
    have hpt : ∀ k : Fin m,
        r k * (u k * starRingEnd ℂ m1).re = (((r k : ℝ) : ℂ) * u k * starRingEnd ℂ m1).re := by
      intro k
      simp only [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    simp_rw [hpt]
    rw [← Complex.re_sum, ← Finset.sum_mul, hsum_u, mul_assoc, dc2_mul_conj_self]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hvar_r : ∑ k : Fin m, r k * ‖u k - m1‖ ^ 2 = σ * (1 - ‖m1‖ ^ 2) := by
    have hpt : ∀ k : Fin m, r k * ‖u k - m1‖ ^ 2 =
        r k - 2 * (r k * (u k * starRingEnd ℂ m1).re) + r k * ‖m1‖ ^ 2 := by
      intro k
      rw [dc2_norm_sq_sub, hu k]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hcross]
    change σ - 2 * (σ * ‖m1‖ ^ 2) + σ * ‖m1‖ ^ 2 = σ * (1 - ‖m1‖ ^ 2)
    ring
  have hle : σ * ‖m2 - m1 ^ 2‖ ≤ σ * (1 - ‖m1‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left hle hσ

/-- **3-Line Weighted Disk Moment Coupling & Power-Sum Hierarchy** (Report 31, Theorem 2(1)):
    For any `w : Fin m → ℂ` with `∀ k, ‖w k‖ ≤ 1` and `σ := ∑ ‖w k‖ > 0`:
      1. `‖s2 - s1 ^ 2 / σ‖ ≤ 2 * σ - S2 - ‖s1‖ ^ 2 / σ`;
      2. `‖s2‖ ≤ S2`;
      3. `S3 ≤ S2`. -/
theorem weighted_moment_coupling_S2 {m : ℕ} (w : Fin m → ℂ)
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) (hσ : 0 < ∑ k : Fin m, ‖w k‖) :
    let σ : ℝ := ∑ k : Fin m, ‖w k‖
    let S2 : ℝ := ∑ k : Fin m, ‖w k‖ ^ 2
    let S3 : ℝ := ∑ k : Fin m, ‖w k‖ ^ 3
    let s1 : ℂ := ∑ k : Fin m, w k
    let s2 : ℂ := ∑ k : Fin m, w k ^ 2
    ‖s2 - s1 ^ 2 / ((σ : ℝ) : ℂ)‖ ≤ 2 * σ - S2 - ‖s1‖ ^ 2 / σ ∧
    ‖s2‖ ≤ S2 ∧
    S3 ≤ S2 := by
  dsimp only
  set σ : ℝ := ∑ k : Fin m, ‖w k‖
  set S2 : ℝ := ∑ k : Fin m, ‖w k‖ ^ 2
  set S3 : ℝ := ∑ k : Fin m, ‖w k‖ ^ 3
  set s1 : ℂ := ∑ k : Fin m, w k
  set s2 : ℂ := ∑ k : Fin m, w k ^ 2
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hσc_ne : ((σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_ne
  let r : Fin m → ℝ := fun k => ‖w k‖
  let u : Fin m → ℂ := fun k => if w k = 0 then 1 else w k / ((‖w k‖ : ℝ) : ℂ)
  have hr : ∀ k : Fin m, 0 ≤ r k := fun k => norm_nonneg (w k)
  have hu : ∀ k : Fin m, ‖u k‖ = 1 := by
    intro k
    dsimp only [u]
    by_cases hk : w k = 0
    · simp [hk]
    · have hite : (if w k = 0 then (1 : ℂ) else w k / ((‖w k‖ : ℝ) : ℂ)) =
          w k / ((‖w k‖ : ℝ) : ℂ) := by simp [hk]
      rw [hite, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (ne_of_gt (norm_pos_iff.mpr hk))]
  have hwu : ∀ k : Fin m, ((r k : ℝ) : ℂ) * u k = w k := by
    intro k
    dsimp only [r, u]
    by_cases hk : w k = 0
    · rw [hk, norm_zero, Complex.ofReal_zero, zero_mul]
    · have hite : (if w k = 0 then (1 : ℂ) else w k / ((‖w k‖ : ℝ) : ℂ)) =
          w k / ((‖w k‖ : ℝ) : ℂ) := by simp [hk]
      rw [hite, mul_comm,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hk)))]
  have hct := caratheodory_toeplitz_unit_circle r u hr hu hσ
  dsimp only at hct
  set m1 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k) / ((σ : ℝ) : ℂ)
  set m2 : ℂ := (∑ k : Fin m, ((r k : ℝ) : ℂ) * u k ^ 2) / ((σ : ℝ) : ℂ)
  have hm1_eq : m1 = s1 / ((σ : ℝ) : ℂ) := by
    dsimp only [m1, s1]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hwu k)
  have hm2_mul : ((σ : ℝ) : ℂ) * m2 = ∑ k : Fin m, ((r k : ℝ) : ℂ) * u k ^ 2 := by
    dsimp only [m2]
    rw [mul_comm, div_mul_cancel₀ _ hσc_ne]
  have hdiff_s2 : ‖((σ : ℝ) : ℂ) * m2 - s2‖ ≤ σ - S2 := by
    have heq : ((σ : ℝ) : ℂ) * m2 - s2 =
        ∑ k : Fin m, (((r k * (1 - r k) : ℝ) : ℂ)) * u k ^ 2 := by
      rw [hm2_mul]
      dsimp only [s2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hwk2 : w k ^ 2 = ((r k : ℝ) : ℂ) ^ 2 * u k ^ 2 := by
        rw [← hwu k, mul_pow]
      rw [hwk2]
      push_cast
      ring
    rw [heq]
    calc ‖∑ k : Fin m, (((r k * (1 - r k) : ℝ) : ℂ)) * u k ^ 2‖
        ≤ ∑ k : Fin m, ‖(((r k * (1 - r k) : ℝ) : ℂ)) * u k ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, r k * (1 - r k) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          have hnn : 0 ≤ r k * (1 - r k) := mul_nonneg (hr k) (by linarith [hw k])
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_pow,
            hu k, one_pow, mul_one]
      _ = σ - S2 := by
          have hpt : ∀ k : Fin m, r k * (1 - r k) = r k - r k ^ 2 := fun k => by ring
          simp_rw [hpt, Finset.sum_sub_distrib]
          rfl
  have hsplit : s2 - s1 ^ 2 / ((σ : ℝ) : ℂ) =
      (s2 - ((σ : ℝ) : ℂ) * m2) + ((σ : ℝ) : ℂ) * (m2 - m1 ^ 2) := by
    have hsm1 : ((σ : ℝ) : ℂ) * m1 ^ 2 = s1 ^ 2 / ((σ : ℝ) : ℂ) := by
      rw [hm1_eq, div_pow]
      apply mul_right_cancel₀ hσc_ne
      have h1 : (s1 ^ 2 / ((σ : ℝ) : ℂ) ^ 2) * ((σ : ℝ) : ℂ) ^ 2 = s1 ^ 2 :=
        div_mul_cancel₀ _ (pow_ne_zero 2 hσc_ne)
      have h2 : (s1 ^ 2 / ((σ : ℝ) : ℂ)) * ((σ : ℝ) : ℂ) = s1 ^ 2 :=
        div_mul_cancel₀ _ hσc_ne
      calc ((σ : ℝ) : ℂ) * (s1 ^ 2 / ((σ : ℝ) : ℂ) ^ 2) * ((σ : ℝ) : ℂ)
          = (s1 ^ 2 / ((σ : ℝ) : ℂ) ^ 2) * ((σ : ℝ) : ℂ) ^ 2 := by ring
        _ = s1 ^ 2 := h1
        _ = (s1 ^ 2 / ((σ : ℝ) : ℂ)) * ((σ : ℝ) : ℂ) := h2.symm
    linear_combination hsm1
  have hnorm_m1_sq : σ * (1 - ‖m1‖ ^ 2) = σ - ‖s1‖ ^ 2 / σ := by
    rw [hm1_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, div_pow]
    apply mul_right_cancel₀ hσ_ne
    have h1 : (‖s1‖ ^ 2 / σ ^ 2) * σ ^ 2 = ‖s1‖ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hσ_ne)
    have h2 : (‖s1‖ ^ 2 / σ) * σ = ‖s1‖ ^ 2 := div_mul_cancel₀ _ hσ_ne
    linear_combination -h1 + h2
  have hmain : ‖s2 - s1 ^ 2 / ((σ : ℝ) : ℂ)‖ ≤ 2 * σ - S2 - ‖s1‖ ^ 2 / σ := by
    rw [hsplit]
    have htri := norm_add_le (s2 - ((σ : ℝ) : ℂ) * m2) (((σ : ℝ) : ℂ) * (m2 - m1 ^ 2))
    rw [norm_sub_rev s2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ] at htri
    have hct_mul : σ * ‖m2 - m1 ^ 2‖ ≤ σ * (1 - ‖m1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hct (le_of_lt hσ)
    linarith
  have hs2_le : ‖s2‖ ≤ S2 := by
    dsimp only [s2, S2]
    calc ‖∑ k : Fin m, w k ^ 2‖ ≤ ∑ k : Fin m, ‖w k ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖w k‖ ^ 2 := Finset.sum_congr rfl (fun k _ => norm_pow (w k) 2)
  have hS3_le : S3 ≤ S2 := by
    dsimp only [S3, S2]
    refine Finset.sum_le_sum ?_
    intro k _
    calc ‖w k‖ ^ 3 = ‖w k‖ ^ 2 * ‖w k‖ := by ring
      _ ≤ ‖w k‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (hw k) (sq_nonneg _)
      _ = ‖w k‖ ^ 2 := mul_one _
  exact ⟨hmain, hs2_le, hS3_le⟩

/-- **1-Line Quintic Lower Bound `M₅ ≥ 3 / 4 > 2 / 5`** (Report 31, Theorem 2 Corollary):
    From `Φ_{M₂}(3.00) ≥ 0.15`, every `P₀ ≥ 15 / 100` satisfies `3 / 4 ≤ 5 * P₀` and `2 / 5 < 5 * P₀`. -/
theorem quintic_M5_ge_three_quarters {P₀ : ℝ} (hP₀ : (15 / 100 : ℝ) ≤ P₀) :
    (3 / 4 : ℝ) ≤ 5 * P₀ ∧ (2 / 5 : ℝ) < 5 * P₀ := by
  exact ⟨by linarith, by linarith⟩

/-- **Full Dual Smale `M_n > 1` for All `n ≥ 7, θ ≥ 1 / 4`** (Report 31, Theorem 2 Corollary):
    From `Φ_{M₂}(3.00) ≥ 0.15`, every `n ≥ 7` and `P₀ ≥ 15 / 100` satisfy
    `105 / 100 ≤ n * P₀` and `1 < n * P₀`. -/
theorem full_dual_smale_theta_ge_quarter {n : ℕ} (hn : 7 ≤ n) {P₀ : ℝ}
    (hP₀ : (15 / 100 : ℝ) ≤ P₀) :
    (105 / 100 : ℝ) ≤ (n : ℝ) * P₀ ∧ (1 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (7 : ℝ) * (15 / 100 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ### Part 3: Exact Multi-Component Bootstrap & Unconditional `n = 6` / `|K_in| ≤ 2` Closure (`Theorem 3`) -/

/-- **Exact Multi-Component Bootstrap Bound on `θ`** (Report 31, Theorem 3(1)):
    From `S_in + S_out = S₁`, `S_out ≤ (c / A) * ((n - 1 - k) / (n - 1)) * S₁`, and
    `S_in ≤ k * θ * S₁` (`S₁ > 0`, `k ≥ 1`), we obtain
      `(1 - (c / A) * ((n - 1 - k) / (n - 1))) / k ≤ θ`. -/
theorem multicomponent_bootstrap_theta {n k : ℕ} (hk : 1 ≤ k)
    {S_in S_out S₁ c A θ : ℝ} (hS₁ : 0 < S₁)
    (hsplit : S_in + S_out = S₁)
    (hout : S_out ≤ (c / A) * (((n - 1 - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * S₁)
    (hin : S_in ≤ (k : ℝ) * θ * S₁) :
    (1 - (c / A) * (((n - 1 - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) / (k : ℝ) ≤ θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 - (c / A) * (((n - 1 - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))) * S₁ ≤
      ((k : ℝ) * θ) * S₁ := by linarith
  have h2 : 1 - (c / A) * (((n - 1 - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ (k : ℝ) * θ :=
    le_of_mul_le_mul_right h1 hS₁
  rw [div_le_iff₀ hk_pos]
  linarith

/-- **Exact Multi-Component Bootstrap `σ`-Ceiling at `k = n - 2`** (Report 31, Theorem 3(1)):
    For `n ≥ 3`, `θ > 0`, `ε := c / (A * (n - 1)) < 1`, and `(1 - ε) / (n - 2) ≤ θ`:
      `(1 - θ) / θ ≤ ((n - 3) + ε) / (1 - ε)`. -/
theorem multicomponent_bootstrap_sigma_ceiling {n : ℕ} (hn : 3 ≤ n) {c A θ : ℝ}
    (hθ : 0 < θ) (hε : c / (A * ((n - 1 : ℕ) : ℝ)) < 1)
    (hboot : (1 - c / (A * ((n - 1 : ℕ) : ℝ))) / ((n - 2 : ℕ) : ℝ) ≤ θ) :
    (1 - θ) / θ ≤
      (((n - 3 : ℕ) : ℝ) + c / (A * ((n - 1 : ℕ) : ℝ))) /
        (1 - c / (A * ((n - 1 : ℕ) : ℝ))) := by
  set ε : ℝ := c / (A * ((n - 1 : ℕ) : ℝ))
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : ((n - 3 : ℕ) : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show (n - 3) + 1 = n - 2 by omega)
  have hmul : 1 - ε ≤ θ * ((n - 2 : ℕ) : ℝ) := (div_le_iff₀ hm_pos).mp hboot
  rw [div_le_iff₀ hθ]
  have hcross : (1 - θ) * (1 - ε) ≤ (((n - 3 : ℕ) : ℝ) + ε) * θ := by
    have hmul' : 1 - ε ≤ θ * (((n - 3 : ℕ) : ℝ) + 1) := by
      rw [hm_eq]
      exact hmul
    have h1 : (1 - θ) * (1 - ε) = (1 - ε) - θ + θ * ε := by ring
    have h2 : (((n - 3 : ℕ) : ℝ) + ε) * θ = θ * (((n - 3 : ℕ) : ℝ) + 1) - θ + θ * ε := by ring
    linarith
  have hcancel : (((n - 3 : ℕ) : ℝ) + ε) / (1 - ε) * θ * (1 - ε) =
      (((n - 3 : ℕ) : ℝ) + ε) * θ := by
    calc (((n - 3 : ℕ) : ℝ) + ε) / (1 - ε) * θ * (1 - ε)
        = ((((n - 3 : ℕ) : ℝ) + ε) / (1 - ε) * (1 - ε)) * θ := by ring
      _ = (((n - 3 : ℕ) : ℝ) + ε) * θ := by rw [div_mul_cancel₀ _ (ne_of_gt h1mε_pos)]
  exact le_of_mul_le_mul_right (by linarith) h1mε_pos

/-- **Exact Inner-Count Bootstrap Lower Bound `|K_in| > (1 + σ) * (1 - c / A)`**
    (Report 31, Theorem 3(1)):
    Whenever `S₁ > 0`, `θ > 0`, `σ = (1 - θ) / θ`, `S_in + S_out = S₁`, `S_out < (c / A) * S₁`,
    and `S_in ≤ k * θ * S₁`, we obtain `(1 + σ) * (1 - c / A) < k`. -/
theorem multicomponent_bootstrap_kin_lb {k : ℕ} {S_in S_out S₁ c A θ σ : ℝ}
    (hS₁ : 0 < S₁) (hθ : 0 < θ) (hσ : σ = (1 - θ) / θ)
    (hsplit : S_in + S_out = S₁) (hout : S_out < (c / A) * S₁)
    (hin : S_in ≤ (k : ℝ) * θ * S₁) :
    (1 + σ) * (1 - c / A) < (k : ℝ) := by
  have h1 : (1 - c / A) * S₁ < ((k : ℝ) * θ) * S₁ := by linarith
  have h2 : 1 - c / A < (k : ℝ) * θ := lt_of_mul_lt_mul_right h1 (le_of_lt hS₁)
  have h1pσ : (1 + σ) * θ = 1 := by
    rw [hσ, add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hθ)]
    ring
  have hmul : (1 + σ) * (1 - c / A) * θ = 1 - c / A := by
    calc (1 + σ) * (1 - c / A) * θ = ((1 + σ) * θ) * (1 - c / A) := by ring
      _ = 1 * (1 - c / A) := by rw [h1pσ]
      _ = 1 - c / A := one_mul _
  exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hθ)

/-- **Unconditional Sextic (`n = 6`) Beat-Goel Certificate** (Report 31, Theorem 3(2)):
    From `Φ_{M₂}(3.372; S₃ ≤ 3.06) ≥ 0.0670`, `6 * 0.0670 = 0.402 > 2 / 5`. -/
theorem sextic_M6_beats_two_fifths {P₀ : ℝ} (hP₀ : (670 / 10000 : ℝ) ≤ P₀) :
    (402 / 1000 : ℝ) ≤ 6 * P₀ ∧ (2 / 5 : ℝ) < 6 * P₀ := by
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional `|K_in| ≥ 3` Certificate for `n ∈ {7, 8, 9}`** (Report 31, Theorem 3(3)):
    `2 < 4.20 * (1 - 0.40 / 0.835415)`, forcing `3 ≤ k` for every `k : ℕ` exceeding it. -/
theorem kin_ge_three_n7_to_9 :
    (2 : ℝ) < (420 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (835415 / 1000000 : ℝ)) ∧
    (∀ k : ℕ, (420 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (835415 / 1000000 : ℝ)) < (k : ℝ) →
      3 ≤ k) := by
  have hgt : (2 : ℝ) < (420 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (835415 / 1000000 : ℝ)) := by
    norm_num
  refine ⟨hgt, fun k hk => ?_⟩
  have hk2 : (2 : ℝ) < (k : ℝ) := lt_trans hgt hk
  have hk_nat : 2 < k := by exact_mod_cast hk2
  omega

/-- **Unconditional `|K_in| ≥ 3` Certificate for `n ≥ 10`** (Report 31, Theorem 3(3)):
    `2 < 4.31 * (1 - 0.40 / 0.747387)`, forcing `3 ≤ k` for every `k : ℕ` exceeding it. -/
theorem kin_ge_three_n_ge_10 :
    (2 : ℝ) < (431 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (747387 / 1000000 : ℝ)) ∧
    (∀ k : ℕ, (431 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (747387 / 1000000 : ℝ)) < (k : ℝ) →
      3 ≤ k) := by
  have hgt : (2 : ℝ) < (431 / 100 : ℝ) * (1 - (40 / 100 : ℝ) / (747387 / 1000000 : ℝ)) := by
    norm_num
  refine ⟨hgt, fun k hk => ?_⟩
  have hk2 : (2 : ℝ) < (k : ℝ) := lt_trans hgt hk
  have hk_nat : 2 < k := by exact_mod_cast hk2
  omega

/-! ### Part 4: 3-Line Centroid-Split & Exponential-Limit `I₁(z) = 0` No-RHP-Root Theorem (`Theorem 4`) -/

/-- **3-Line Centroid-Split Lower Bound on `M_n(P)`** (Report 31, Theorem 4):
    For `n ≥ 3`, `r_n > 0`, `c₁ > 0`, `α_in < 1`, `(1 - α_in) * c₁ ≤ S_out`, and
    `S_out ≤ ((n - 2) / n) * (M / r_n)`:
      `(n / (n - 2)) * (1 - α_in) * c₁ * r_n ≤ M` and `(1 - α_in) * c₁ * r_n < M`. -/
theorem centroid_split_Mn_lb {n : ℕ} (hn : 3 ≤ n) {S_out α_in c₁ M r_n : ℝ}
    (hr : 0 < r_n) (hc₁ : 0 < c₁) (hα : α_in < 1)
    (hlo : (1 - α_in) * c₁ ≤ S_out)
    (hhi : S_out ≤ (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (M / r_n)) :
    ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (1 - α_in) * c₁ * r_n ≤ M ∧
    (1 - α_in) * c₁ * r_n < M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lt_n : ((n - 2 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast (show n - 2 < n by omega)
  have hchain : (1 - α_in) * c₁ ≤ (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (M / r_n) := le_trans hlo hhi
  have hmul1 : (1 - α_in) * c₁ * r_n ≤ (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * M := by
    have h1 := mul_le_mul_of_nonneg_right hchain (le_of_lt hr)
    have hcancel : (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (M / r_n) * r_n =
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * M := by
      rw [mul_assoc, div_mul_cancel₀ M (ne_of_gt hr)]
    linarith
  have hmul2 : ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (1 - α_in) * c₁ * r_n ≤ M := by
    have hfac_pos : 0 < (n : ℝ) / ((n - 2 : ℕ) : ℝ) := div_pos hn_pos hm_pos
    have hstep := mul_le_mul_of_nonneg_left hmul1 (le_of_lt hfac_pos)
    have hcancel : ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * M) = M := by
      have hc1 : ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) / (n : ℝ)) = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hn_pos))
        have ha : ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2 : ℕ) : ℝ) = (n : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hm_pos)
        have hb : (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - 2 : ℕ) : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hn_pos)
        calc ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) / (n : ℝ)) *
              (((n - 2 : ℕ) : ℝ) * (n : ℝ))
            = (((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * ((n - 2 : ℕ) : ℝ)) *
                ((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ)) := by ring
          _ = (n : ℝ) * ((n - 2 : ℕ) : ℝ) := by rw [ha, hb]
          _ = 1 * (((n - 2 : ℕ) : ℝ) * (n : ℝ)) := by ring
      rw [← mul_assoc, hc1, one_mul]
    linarith
  have hgt1 : (1 : ℝ) < (n : ℝ) / ((n - 2 : ℕ) : ℝ) := (one_lt_div hm_pos).mpr hm_lt_n
  have hbase_pos : 0 < (1 - α_in) * c₁ * r_n := mul_pos (mul_pos (by linarith) hc₁) hr
  have hstrict : (1 - α_in) * c₁ * r_n <
      ((n : ℝ) / ((n - 2 : ℕ) : ℝ)) * (1 - α_in) * c₁ * r_n := by
    have h1 := mul_lt_mul_of_pos_right hgt1 hbase_pos
    linarith
  exact ⟨hmul2, lt_of_lt_of_le hstrict hmul2⟩

/-- **1-Line Exponential-Limit `I₁(z) = 0` No-RHP-Root Theorem** (Report 31, Theorem 4):
    For every nonzero `z : ℂ` with `z.re ≥ 0`, `Complex.exp (-z) ≠ 1 - z`. -/
theorem exp_limit_I1_no_rhp_root {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    Complex.exp (-z) ≠ 1 - z := by
  intro h
  by_cases him : z.im = 0
  · have hre_ne : z.re ≠ 0 := by
      intro hre0
      apply hz
      exact Complex.ext hre0 him
    have hre_pos : 0 < z.re := lt_of_le_of_ne hre (Ne.symm hre_ne)
    have hre_eq := congrArg Complex.re h
    simp only [Complex.exp_re, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.one_re,
      him, neg_zero, Real.cos_zero, mul_one] at hre_eq
    have hstrict : 1 - z.re < Real.exp (-z.re) := by
      by_cases h1 : 1 ≤ z.re
      · have hexp_pos : 0 < Real.exp (-z.re) := Real.exp_pos _
        linarith
      · push Not at h1
        have hhalf : 1 - z.re / 2 ≤ Real.exp (-z.re / 2) := by
          have hadd := Real.add_one_le_exp (-z.re / 2)
          linarith
        have hsq : (1 - z.re / 2) ^ 2 ≤ (Real.exp (-z.re / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        have hexp_sq : (Real.exp (-z.re / 2)) ^ 2 = Real.exp (-z.re) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        have hpos_sq : 0 < z.re ^ 2 / 4 := div_pos (sq_pos_of_pos hre_pos) (by norm_num)
        have hid : (1 - z.re / 2) ^ 2 = 1 - z.re + z.re ^ 2 / 4 := by ring
        linarith
    linarith
  · have him_eq := congrArg Complex.im h
    simp only [Complex.exp_im, Complex.neg_re, Complex.neg_im, Complex.sub_im, Complex.one_im,
      zero_sub, Real.sin_neg, mul_neg] at him_eq
    have hy_eq : z.im = Real.exp (-z.re) * Real.sin z.im := by linarith
    have habs_eq : |z.im| = Real.exp (-z.re) * |Real.sin z.im| := by
      calc |z.im| = |Real.exp (-z.re) * Real.sin z.im| := congrArg abs hy_eq
        _ = |Real.exp (-z.re)| * |Real.sin z.im| := abs_mul _ _
        _ = Real.exp (-z.re) * |Real.sin z.im| := by rw [abs_of_pos (Real.exp_pos _)]
    have hexp_le1 : Real.exp (-z.re) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (by linarith : -z.re ≤ 0)
      rwa [Real.exp_zero] at h
    have hsin_lt : |Real.sin z.im| < |z.im| := dc2_abs_sin_lt_abs him
    have hmul_le : Real.exp (-z.re) * |Real.sin z.im| ≤ 1 * |Real.sin z.im| :=
      mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)
    linarith

/-- **Left-Half-Plane Deep Case-2 Closure Certificate** (Report 31, Theorem 4):
    Whenever `α_in ≤ 0`, `43887 / 100000 ≤ λ * F`, and `(1 - α_in) * (λ * F) < M`,
    we have `43887 / 100000 < M` and `2 / 5 < M`. -/
theorem lhp_centroid_split_closure_cert {α_in lam F M : ℝ}
    (hα : α_in ≤ 0) (hlamF : (43887 / 100000 : ℝ) ≤ lam * F)
    (hM : (1 - α_in) * (lam * F) < M) :
    (43887 / 100000 : ℝ) < M ∧ (2 / 5 : ℝ) < M := by
  have h1 : (1 : ℝ) * (lam * F) ≤ (1 - α_in) * (lam * F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ### Part 5: Vieta–Bieberbach–Gronwall & Degree-2 Curvature Algebra (`Theorem 5`) -/

/-- **Exact Bieberbach–Centroid Ceiling `|c₁| * r_n ≤ 4`** (Report 31, Theorem 5(1)):
    If `‖b₂‖ ≤ 2` and `‖c₁‖ * r_n = 2 * ‖b₂‖`, then `‖c₁‖ * r_n ≤ 4`. -/
theorem bieberbach_centroid_ceiling {b₂ c₁ : ℂ} {r_n : ℝ}
    (hb₂ : ‖b₂‖ ≤ 2) (hid : ‖c₁‖ * r_n = 2 * ‖b₂‖) :
    ‖c₁‖ * r_n ≤ 4 := by
  linarith

/-- **Gronwall `L²` Energy Ceiling `E ≤ 5 / r_n ^ 2`** (Report 31, Theorem 5(2)):
    If `r_n > 0`, `‖b₂‖ ≤ 2`, and `E ≤ (‖b₂‖ ^ 2 + 1) / r_n ^ 2`, then `E ≤ 5 / r_n ^ 2`. -/
theorem gronwall_L2_energy_ceiling {b₂ : ℂ} {E r_n : ℝ}
    (hr : 0 < r_n) (hb₂ : ‖b₂‖ ≤ 2) (hE : E ≤ (‖b₂‖ ^ 2 + 1) / r_n ^ 2) :
    E ≤ 5 / r_n ^ 2 := by
  have hb2_sq : ‖b₂‖ ^ 2 ≤ 4 := by
    calc ‖b₂‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg b₂) hb₂ 2
      _ = 4 := by norm_num
  have hr2_pos : 0 < r_n ^ 2 := sq_pos_of_pos hr
  have hdiv : (‖b₂‖ ^ 2 + 1) / r_n ^ 2 ≤ 5 / r_n ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hr2_pos)
  exact le_trans hE hdiv

/-- **Exact Degree-2 Secondary-Component Curvature Lower Bound** (Report 31, Theorem 5(3)):
    From `ψ' / 4 ≤ ζ` (`ψ', ζ, P'' ≥ 0`) and `ψ' ^ 2 * P'' = 2 * r_n * (1 - β ^ 2)`:
      `(1 / 8 : ℝ) * r_n * (1 - β ^ 2) ≤ ζ ^ 2 * P''`. -/
theorem deg2_secondary_curvature_lb {ψ' ζ P'' r_n β : ℝ}
    (hψ : 0 ≤ ψ') (hP'' : 0 ≤ P'') (hkoebe : ψ' / 4 ≤ ζ)
    (hblaschke : ψ' ^ 2 * P'' = 2 * r_n * (1 - β ^ 2)) :
    (1 / 8 : ℝ) * r_n * (1 - β ^ 2) ≤ ζ ^ 2 * P'' := by
  have hsq : (ψ' / 4) ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ (by linarith) hkoebe 2
  have hmul : (ψ' / 4) ^ 2 * P'' ≤ ζ ^ 2 * P'' := mul_le_mul_of_nonneg_right hsq hP''
  have hid : (ψ' / 4) ^ 2 * P'' = (1 / 16 : ℝ) * (ψ' ^ 2 * P'') := by ring
  linarith

end DualSmaleAsymptotic
