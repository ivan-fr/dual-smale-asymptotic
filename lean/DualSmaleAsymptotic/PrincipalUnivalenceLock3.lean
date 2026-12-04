/-
  DualSmaleAsymptotic/PrincipalUnivalenceLock3.lean

  Module 27 — Unconditional Lean 4 Kernel Proof of the Principal Univalence Lower Bound
  (Lemma `lem:univalence` of the paper) for Real `P : Polynomial ℂ` (`ℂ[X]`), Full
  Noshiro–Warschawski Univalence & Covering on the Principal Disk, Clopen Separation of
  Polynomial Sublevel Sets, and Reduction of Lock 3 (Main Theorem 4) to the Single
  Potential-Theoretic Hypothesis `LemniscateConnectedAndCapacity`.

  Mathematical Architecture (100% unconditional inside the Lean 4 kernel):
    1. Concrete critical-point radii (eliminating all existentials `∃ L r_n`):
         `maxCritNorm n hn ζ = max_k ‖ζ k‖` (`L_n`),
         `maxCritVal P n hn ζ = max_k ‖P.eval (ζ k)‖` (`R_n^{max}`),
       with unconditional proofs of `1 ≤ L_n`, `0 < L_n`, `∀ k, 1 ≤ ‖(ζ k)⁻¹‖ * L_n`,
       and `n * R_n^{max} ≤ dualSmaleMaxPoly P n hn ζ * L_n`.
    2. Elementary complex exponential perturbation & rational exponential bounds:
         `‖Complex.exp s‖ = Real.exp s.re`,
         `‖Complex.exp s - 1‖ ≤ Real.exp ‖s‖ - 1`,
         `Real.exp (1 / 2) ≤ 2`, and `Real.exp (1 / 3) - 1 < 2 / 5`.
    3. Principal univalence disk radius `principalDiskRadius n ζ = principalUnivalenceScale / (6 (n - 1))`:
       using the exact Weierstrass factorization
         `P'(z) = exp (-∑ k, w_k z) * ∏ k, ((1 - w_k z) * exp (w_k z))`
       and Module 2's `weierstrass_canonical_factor_bound` + `norm_prod_one_add_sub_one_le_exp`,
       we prove unconditionally on the closed disk `‖z‖ ≤ principalDiskRadius n ζ`:
         `‖P'(z) - 1‖ < 2 / 5` and `3 / 5 < (P'(z)).re`.
    4. Fundamental Theorem of Calculus contraction on the principal disk:
         `‖(P(z₂) - z₂) - (P(z₁) - z₁)‖ ≤ (2 / 5) * ‖z₂ - z₁‖`,
       yielding unconditionally:
         - Noshiro–Warschawski injectivity (`poly_injective_on_principal_disk`),
         - lower modulus bound `‖P(z)‖ ≥ (3 / 5) * ‖z‖` (`poly_norm_ge_three_fifths_on_disk`),
         - critical-point exclusion `principalDiskRadius n ζ < ‖ζ k‖` (`poly_crit_norm_gt_principalDiskRadius`),
         - full Picard-iteration covering of `‖w‖ ≤ (3 / 5) * principalDiskRadius n ζ`
           (`poly_covers_three_fifths_disk`).
    5. Clopen Separation Theorem (`sublevel_not_isPreconnected_of_maxCritVal_lt` &
       `principal_univalence_maxCritVal_ge`):
       if `maxCritVal P n hP.hn ζ < (3 / 5) * R`, then `Metric.ball 0 R` and
       `(Metric.closedBall 0 R)ᶜ` form a disjoint open separation of the sublevel set
       `{z : ℂ | ‖P.eval z‖ < (3 / 5) * R}` (with `0` inside the ball and `ζ 0` outside the
       closed ball). Contrapositively, connectedness of `{z | ‖P.eval z‖ < r}` for
       `r > maxCritVal` unconditionally implies
         `(1 / 10) * principalUnivalenceScale n (invCrit ζ) ≤ (n - 1) * maxCritVal P n hP.hn ζ`.
    6. Single-Hypothesis Lock 3 (`LemniscateConnectedAndCapacity`):
       discharges `Lock3CapacityAnalyticInput` unconditionally from `LemniscateConnectedAndCapacity`
       and proves Main Theorem 4 (`lock3_main_theorem4_from_lemniscate_poly`), strict exceedance
       (`lock3_strict_gt_one_from_lemniscate_poly`), and Main Theorem 1 assembly
       (`main_theorem_1_from_lemniscate_lock3_poly`) directly from `LemniscateConnectedAndCapacity`.
-/

import DualSmaleAsymptotic.MainTheoremAndLock3
import DualSmaleAsymptotic.WeierstrassAndStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory Filter

namespace DualSmaleAsymptotic

/-! ### Part 1: Concrete Critical-Point Radii (`maxCritNorm` & `maxCritVal`) -/

private lemma pu_le_finMax : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)), f k ≤ finMax f
  | 0, f, k => by
    have hk : k = 0 := Fin.eq_zero k
    rw [hk]
    exact le_rfl
  | _ + 1, f, k => by
    refine Fin.lastCases ?_ ?_ k
    · exact le_max_right _ _
    · intro i
      exact le_trans (pu_le_finMax (fun j => f j.castSucc) i) (le_max_left _ _)

private lemma pu_le_finMaxOfPos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (k : Fin m) :
    f k ≤ finMaxOfPos hm f := by
  unfold finMaxOfPos
  have h := pu_le_finMax (fun j : Fin (m - 1 + 1) => f ⟨j.1, by omega⟩) ⟨k.1, by omega⟩
  simpa using h

private lemma pu_finMax_exists_eq :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ), ∃ k : Fin (m + 1), finMax f = f k
  | 0, f => ⟨0, rfl⟩
  | m + 1, f => by
    rcases le_total (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) with hle | hge
    · refine ⟨Fin.last (m + 1), ?_⟩
      change max (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = f (Fin.last (m + 1))
      exact max_eq_right hle
    · obtain ⟨i, hi⟩ := pu_finMax_exists_eq (fun j : Fin (m + 1) => f j.castSucc)
      refine ⟨i.castSucc, ?_⟩
      change max (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = f i.castSucc
      rw [max_eq_left hge, hi]

private lemma pu_finMaxOfPos_exists_eq {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    ∃ k : Fin m, finMaxOfPos hm f = f k := by
  unfold finMaxOfPos
  obtain ⟨j, hj⟩ := pu_finMax_exists_eq (fun k : Fin (m - 1 + 1) => f ⟨k.1, by omega⟩)
  exact ⟨⟨j.1, by omega⟩, hj⟩

/-- Concrete maximum critical-point modulus `L_n = max_k ‖ζ_k‖` (`n ≥ 2`). -/
noncomputable def maxCritNorm (n : ℕ) (hn : 2 ≤ n) (ζ : Fin (n - 1) → ℂ) : ℝ :=
  finMaxOfPos (by omega : 1 ≤ n - 1) (fun k : Fin (n - 1) => ‖ζ k‖)

/-- Concrete maximum critical-value modulus `R_n^{max} = max_k ‖P(ζ_k)‖` (`n ≥ 2`). -/
noncomputable def maxCritVal (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) : ℝ :=
  finMaxOfPos (by omega : 1 ≤ n - 1) (fun k : Fin (n - 1) => ‖P.eval (ζ k)‖)

/-- Every critical point satisfies `‖ζ k‖ ≤ maxCritNorm n hn ζ`. -/
theorem norm_crit_le_maxCritNorm (n : ℕ) (hn : 2 ≤ n) (ζ : Fin (n - 1) → ℂ)
    (k : Fin (n - 1)) :
    ‖ζ k‖ ≤ maxCritNorm n hn ζ :=
  pu_le_finMaxOfPos (by omega : 1 ≤ n - 1) (fun j : Fin (n - 1) => ‖ζ j‖) k

/-- Every critical value satisfies `‖P.eval (ζ k)‖ ≤ maxCritVal P n hn ζ`. -/
theorem norm_eval_crit_le_maxCritVal (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    ‖P.eval (ζ k)‖ ≤ maxCritVal P n hn ζ :=
  pu_le_finMaxOfPos (by omega : 1 ≤ n - 1) (fun j : Fin (n - 1) => ‖P.eval (ζ j)‖) k

/-- Under max-modulus normalization, `1 ≤ maxCritNorm n hP.hn ζ`. -/
theorem one_le_maxCritNorm {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    1 ≤ maxCritNorm n hP.hn ζ := by
  obtain ⟨k₀, hk₀⟩ := hP.invCrit_attains_one
  rw [norm_inv] at hk₀
  have hpos : 0 < ‖ζ k₀‖ := norm_pos_iff.mpr (hP.crit_ne_zero k₀)
  have hnorm_one : ‖ζ k₀‖ = 1 := by
    have hcancel : ‖ζ k₀‖⁻¹ * ‖ζ k₀‖ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    rw [hk₀, one_mul] at hcancel
    exact hcancel
  calc (1 : ℝ) = ‖ζ k₀‖ := hnorm_one.symm
    _ ≤ maxCritNorm n hP.hn ζ := norm_crit_le_maxCritNorm n hP.hn ζ k₀

/-- Positivity of `maxCritNorm n hP.hn ζ`. -/
theorem maxCritNorm_pos {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    0 < maxCritNorm n hP.hn ζ :=
  lt_of_lt_of_le zero_lt_one (one_le_maxCritNorm hP)

/-- Every inverse critical point satisfies `1 ≤ ‖invCrit ζ k‖ * maxCritNorm n hP.hn ζ`. -/
theorem one_le_invCrit_mul_maxCritNorm {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (k : Fin (n - 1)) :
    1 ≤ ‖invCrit ζ k‖ * maxCritNorm n hP.hn ζ := by
  unfold invCrit
  rw [norm_inv]
  have hpos : 0 < ‖ζ k‖ := norm_pos_iff.mpr (hP.crit_ne_zero k)
  have hle : ‖ζ k‖ ≤ maxCritNorm n hP.hn ζ := norm_crit_le_maxCritNorm n hP.hn ζ k
  calc (1 : ℝ) = ‖ζ k‖⁻¹ * ‖ζ k‖ := (inv_mul_cancel₀ (ne_of_gt hpos)).symm
    _ ≤ ‖ζ k‖⁻¹ * maxCritNorm n hP.hn ζ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpos))

/-- **Unconditional Maximum-Modulus Domination**:
    `(n : ℝ) * maxCritVal P n hP.hn ζ ≤ dualSmaleMaxPoly P n hP.hn ζ * maxCritNorm n hP.hn ζ`. -/
theorem mul_maxCritVal_le_dualSmaleMaxPoly_mul_maxCritNorm {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ) :
    (n : ℝ) * maxCritVal P n hP.hn ζ ≤
      dualSmaleMaxPoly P n hP.hn ζ * maxCritNorm n hP.hn ζ := by
  obtain ⟨k, hk⟩ := pu_finMaxOfPos_exists_eq (by have := hP.hn; omega : 1 ≤ n - 1)
    (fun j : Fin (n - 1) => ‖P.eval (ζ j)‖)
  change maxCritVal P n hP.hn ζ = ‖P.eval (ζ k)‖ at hk
  have hζ_pos : 0 < ‖ζ k‖ := norm_pos_iff.mpr (hP.crit_ne_zero k)
  have hζ_le : ‖ζ k‖ ≤ maxCritNorm n hP.hn ζ := norm_crit_le_maxCritNorm n hP.hn ζ k
  have hM_ge : ‖(n : ℂ) * P.eval (ζ k) / ζ k‖ ≤ dualSmaleMaxPoly P n hP.hn ζ :=
    pu_le_finMaxOfPos (by have := hP.hn; omega : 1 ≤ n - 1)
      (fun j : Fin (n - 1) => ‖(n : ℂ) * P.eval (ζ j) / ζ j‖) k
  rw [norm_div, norm_mul, Complex.norm_natCast] at hM_ge
  have h1 : (n : ℝ) * ‖P.eval (ζ k)‖ ≤ dualSmaleMaxPoly P n hP.hn ζ * ‖ζ k‖ :=
    (div_le_iff₀ hζ_pos).mp hM_ge
  have h2 : dualSmaleMaxPoly P n hP.hn ζ * ‖ζ k‖ ≤
      dualSmaleMaxPoly P n hP.hn ζ * maxCritNorm n hP.hn ζ :=
    mul_le_mul_of_nonneg_left hζ_le (dualSmaleMaxPoly_nonneg P n hP.hn ζ)
  rw [hk]
  linarith

/-! ### Part 2: Elementary Complex Exponential Perturbation & Rational Exponential Bounds -/

/-- Exact modulus of the complex exponential: `‖Complex.exp s‖ = Real.exp s.re`. -/
theorem norm_complex_exp_eq (s : ℂ) : ‖Complex.exp s‖ = Real.exp s.re := by
  have hsq : ‖Complex.exp s‖ ^ 2 = (Real.exp s.re) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    have hpyth := Real.cos_sq_add_sin_sq s.im
    nlinarith
  nlinarith [norm_nonneg (Complex.exp s), Real.exp_pos s.re]

/-- **Elementary Complex Exponential Perturbation Bound**:
    For every `s : ℂ`, `‖Complex.exp s - 1‖ ≤ Real.exp ‖s‖ - 1`. -/
theorem norm_complex_exp_sub_one_le (s : ℂ) :
    ‖Complex.exp s - 1‖ ≤ Real.exp ‖s‖ - 1 := by
  set w : ℂ := Complex.exp s - 1
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    linarith [Real.add_one_le_exp ‖s‖, norm_nonneg s]
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set a : ℝ := w.re / ‖w‖
    set b : ℝ := w.im / ‖w‖
    set x : ℝ := s.re
    set y : ℝ := s.im
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hs_sq : x ^ 2 + y ^ 2 = ‖s‖ ^ 2 := by
      dsimp only [x, y]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : a * w.re + b * w.im = ‖w‖ := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    let u : ℝ → ℝ := fun t => Real.exp (t * x) * Real.cos (t * y)
    let v : ℝ → ℝ := fun t => Real.exp (t * x) * Real.sin (t * y)
    let u' : ℝ → ℝ := fun t => Real.exp (t * x) * (x * Real.cos (t * y) - y * Real.sin (t * y))
    let v' : ℝ → ℝ := fun t => Real.exp (t * x) * (x * Real.sin (t * y) + y * Real.cos (t * y))
    have hu0 : u 0 = 1 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    have hu1 : u 1 = w.re + 1 := by
      dsimp only [u, w, x, y]
      simp only [one_mul, Complex.sub_re, Complex.one_re, Complex.exp_re]
      ring
    have hv1 : v 1 = w.im := by
      dsimp only [v, w, x, y]
      simp only [one_mul, Complex.sub_im, Complex.one_im, Complex.exp_im, sub_zero]
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have he : HasDerivAt (fun r : ℝ => Real.exp (r * x)) (Real.exp (t * x) * x) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const x).exp
      have hy : HasDerivAt (fun r : ℝ => r * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      refine (he.mul hy.cos).congr_deriv ?_
      dsimp only [u']
      ring
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have he : HasDerivAt (fun r : ℝ => Real.exp (r * x)) (Real.exp (t * x) * x) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const x).exp
      have hy : HasDerivAt (fun r : ℝ => r * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      refine (he.mul hy.sin).congr_deriv ?_
      dsimp only [v']
      ring
    let ψ : ℝ → ℝ := fun t => Real.exp (t * ‖s‖) - (a * u t + b * v t)
    let ψ' : ℝ → ℝ := fun t => Real.exp (t * ‖s‖) * ‖s‖ - (a * u' t + b * v' t)
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hexp_n : HasDerivAt (fun r : ℝ => Real.exp (r * ‖s‖)) (Real.exp (t * ‖s‖) * ‖s‖) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const ‖s‖).exp
      exact hexp_n.sub (((hu t).const_mul a).add ((hv t).const_mul b))
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      have hcs_trig : Real.cos (t * y) ^ 2 + Real.sin (t * y) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (t * y)
      have huv'_sq : (u' t) ^ 2 + (v' t) ^ 2 = (Real.exp (t * x) * ‖s‖) ^ 2 := by
        dsimp only [u', v']
        have h1 : (x * Real.cos (t * y) - y * Real.sin (t * y)) ^ 2 +
            (x * Real.sin (t * y) + y * Real.cos (t * y)) ^ 2 =
            (x ^ 2 + y ^ 2) * (Real.cos (t * y) ^ 2 + Real.sin (t * y) ^ 2) := by ring
        rw [hcs_trig, mul_one, hs_sq] at h1
        linear_combination (Real.exp (t * x)) ^ 2 * h1
      have hdot_le : a * u' t + b * v' t ≤ Real.exp (t * x) * ‖s‖ := by
        have hsq : (a * u' t + b * v' t) ^ 2 ≤ (Real.exp (t * x) * ‖s‖) ^ 2 := by
          have hid : (a * u' t + b * v' t) ^ 2 + (a * v' t - b * u' t) ^ 2 =
              (a ^ 2 + b ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, huv'_sq] at hid
          linarith [sq_nonneg (a * v' t - b * u' t)]
        have hrhs_nn : 0 ≤ Real.exp (t * x) * ‖s‖ :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg s)
        exact le_of_sq_le_sq hsq hrhs_nn
      have hx_le : x ≤ ‖s‖ := Complex.re_le_norm s
      have hexp_le : Real.exp (t * x) ≤ Real.exp (t * ‖s‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_le ht.1)
      have hbound : Real.exp (t * x) * ‖s‖ ≤ Real.exp (t * ‖s‖) * ‖s‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg s)
      exact sub_nonneg.mpr (le_trans hdot_le hbound)
    have hcont : Continuous ψ' := by dsimp only [ψ', u', v']; fun_prop
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) (hcont.intervalIntegrable 0 1)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hdiff : ψ 1 - ψ 0 = Real.exp ‖s‖ - 1 - ‖w‖ := by
      dsimp only [ψ]
      rw [one_mul, zero_mul, Real.exp_zero, hu0, hv0, hu1, hv1]
      linear_combination -hab_dot
    linarith

/-- Elementary exponential upper bound `Real.exp (1 / 2) ≤ 2`. -/
theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  linarith

private lemma pu_exp_neg_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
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
      simp; ring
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

/-- Sharp rational exponential bound `Real.exp (1 / 3) - 1 < 2 / 5` (via `5 / 7 < 58 / 81 ≤ exp (-1 / 3)`). -/
theorem exp_one_third_sub_one_lt_two_fifths : Real.exp (1 / 3 : ℝ) - 1 < 2 / 5 := by
  have ht := pu_exp_neg_taylor3_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hgt : (5 / 7 : ℝ) < Real.exp (-(1 / 3 : ℝ)) := by linarith
  have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hmul := mul_lt_mul_of_pos_right hgt hpos
  linarith

/-! ### Part 3: Principal Univalence Disk Radius & Derivative Bound `‖P'(z) - 1‖ < 2 / 5` -/

/-- Explicit principal univalence disk radius
    `R_univ(n, ζ) = principalUnivalenceScale n (invCrit ζ) / (6 * (n - 1))`. -/
noncomputable def principalDiskRadius (n : ℕ) (ζ : Fin (n - 1) → ℂ) : ℝ :=
  principalUnivalenceScale n (invCrit ζ) / (6 * ((n - 1 : ℕ) : ℝ))

/-- Positivity of `principalUnivalenceScale n w` for all `2 ≤ n`. -/
theorem principalUnivalenceScale_pos {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ) :
    0 < principalUnivalenceScale n w := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  unfold principalUnivalenceScale
  split_ifs with h0
  · exact hsqrt_pos
  · exact lt_min (inv_pos.mpr (norm_pos_iff.mpr h0)) hsqrt_pos

/-- Positivity of `principalDiskRadius n ζ` for all `2 ≤ n`. -/
theorem principalDiskRadius_pos {n : ℕ} (hn : 2 ≤ n) (ζ : Fin (n - 1) → ℂ) :
    0 < principalDiskRadius n ζ := by
  unfold principalDiskRadius
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (principalUnivalenceScale_pos hn (invCrit ζ)) (by positivity)

private lemma pu_principalUnivalenceScale_le_sqrt (n : ℕ) (w : Fin (n - 1) → ℂ) :
    principalUnivalenceScale n w ≤ Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)) := by
  unfold principalUnivalenceScale
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- Upper bound `principalDiskRadius n ζ < 1 / 2` for all `2 ≤ n`. -/
theorem principalDiskRadius_lt_half {n : ℕ} (hn : 2 ≤ n) (ζ : Fin (n - 1) → ℂ) :
    principalDiskRadius n ζ < 1 / 2 := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_ge1 : 1 ≤ m := by
    dsimp only [m]
    exact_mod_cast (by omega : 1 ≤ n - 1)
  have hm_pos : 0 < m := by linarith
  have hsqrt_lt : Real.sqrt (6 * m) < 3 * m := by
    have hsq : Real.sqrt (6 * m) ^ 2 < (3 * m) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (6 * m)]
  have h6m_ne : (6 : ℝ) * m ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hm_pos)
  unfold principalDiskRadius
  calc principalUnivalenceScale n (invCrit ζ) / (6 * m)
      ≤ Real.sqrt (6 * m) / (6 * m) :=
        div_le_div_of_nonneg_right (pu_principalUnivalenceScale_le_sqrt n (invCrit ζ)) (by positivity)
    _ < (3 * m) / (6 * m) := div_lt_div_of_pos_right hsqrt_lt (by positivity)
    _ = 1 / 2 := by
        apply mul_right_cancel₀ h6m_ne
        rw [div_mul_cancel₀ _ h6m_ne]
        ring

/-- Exact scaling identity matching Main Theorem 4's `1 / 10` constant:
    `(3 / 5) * ((n - 1) * principalDiskRadius n ζ) = (1 / 10) * principalUnivalenceScale n (invCrit ζ)`. -/
theorem three_fifths_mul_principalDiskRadius (n : ℕ) (hn : 2 ≤ n) (ζ : Fin (n - 1) → ℂ) :
    (3 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * principalDiskRadius n ζ) =
      (1 / 10 : ℝ) * principalUnivalenceScale n (invCrit ζ) := by
  unfold principalDiskRadius
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6m_ne : (6 : ℝ) * ((n - 1 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hm_ne
  apply mul_right_cancel₀ hm_ne
  have hdiv : (principalUnivalenceScale n (invCrit ζ) / (6 * ((n - 1 : ℕ) : ℝ))) *
      (6 * ((n - 1 : ℕ) : ℝ)) = principalUnivalenceScale n (invCrit ζ) :=
    div_mul_cancel₀ _ h6m_ne
  linear_combination (1 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ) * hdiv

/-- **Uniform Derivative Perturbation Bound on the Principal Disk** (Lemma `lem:univalence` core):
    For any normalized Dual Smale polynomial `P : Polynomial ℂ` and any `z : ℂ` with
    `‖z‖ ≤ principalDiskRadius n ζ`:
      1. `‖(Polynomial.derivative P).eval z - 1‖ < 2 / 5`,
      2. `(3 / 5 : ℝ) < ((Polynomial.derivative P).eval z).re`. -/
theorem deriv_sub_one_lt_two_fifths_on_disk {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {z : ℂ} (hz : ‖z‖ ≤ principalDiskRadius n ζ) :
    ‖(Polynomial.derivative P).eval z - 1‖ < 2 / 5 ∧
    (3 / 5 : ℝ) < ((Polynomial.derivative P).eval z).re := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by have := hP.hn; omega)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hm_ne_c : (((n - 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hP.hn; omega)
  -- Step 1: Evaluate `P'(z) = ∏ k, (1 - w_k * z)`.
  have hderiv_eval :
      (Polynomial.derivative P).eval z = ∏ k : Fin (n - 1), (1 - invCrit ζ k * z) := by
    rw [hP.deriv_eq_prod]
    have hprod :
        (∏ k : Fin (n - 1), (1 - Polynomial.C ((ζ k)⁻¹) * Polynomial.X)).eval z =
          ∏ k : Fin (n - 1), (1 - Polynomial.C ((ζ k)⁻¹) * Polynomial.X).eval z := by
      change (Polynomial.evalRingHom z) (∏ k : Fin (n - 1), _) =
        ∏ k : Fin (n - 1), (Polynomial.evalRingHom z) _
      exact map_prod (Polynomial.evalRingHom z) _ Finset.univ
    rw [hprod]
    apply Finset.prod_congr rfl
    intro k _
    simp [invCrit]
  -- Step 2: Weierstrass factorization `P'(z) = exp(-S) * ∏ k, ((1 - w_k z) * exp(w_k z))`.
  set S : ℂ := ∑ k : Fin (n - 1), invCrit ζ k * z
  set A : ℂ := Complex.exp (-S)
  set B : ℂ := ∏ k : Fin (n - 1), ((1 - invCrit ζ k * z) * Complex.exp (invCrit ζ k * z))
  have hAB : (Polynomial.derivative P).eval z = A * B := by
    rw [hderiv_eval]
    dsimp only [A, B, S]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hcancel :
        Complex.exp (-(∑ k : Fin (n - 1), invCrit ζ k * z)) *
          Complex.exp (∑ k : Fin (n - 1), invCrit ζ k * z) = 1 := by
      rw [← Complex.exp_add,
        show -(∑ k : Fin (n - 1), invCrit ζ k * z) + ∑ k : Fin (n - 1), invCrit ζ k * z = 0 by ring,
        Complex.exp_zero]
    calc ∏ k : Fin (n - 1), (1 - invCrit ζ k * z)
        = (Complex.exp (-(∑ k : Fin (n - 1), invCrit ζ k * z)) *
            Complex.exp (∑ k : Fin (n - 1), invCrit ζ k * z)) *
            ∏ k : Fin (n - 1), (1 - invCrit ζ k * z) := by rw [hcancel, one_mul]
      _ = Complex.exp (-(∑ k : Fin (n - 1), invCrit ζ k * z)) *
            ((∏ k : Fin (n - 1), (1 - invCrit ζ k * z)) *
              Complex.exp (∑ k : Fin (n - 1), invCrit ζ k * z)) := by ring
  -- Step 3: Linear sum bound `‖S‖ ≤ 1 / 6`.
  have h6m_ne : (6 : ℝ) * m ≠ 0 := mul_ne_zero (by norm_num) hm_ne
  have hS_le : ‖S‖ ≤ 1 / 6 := by
    have hS_eq : S = (((n - 1 : ℕ) : ℂ) * meanW (n - 1) (invCrit ζ)) * z := by
      dsimp only [S]
      rw [← Finset.sum_mul]
      congr 1
      unfold meanW
      symm
      rw [mul_comm, div_mul_cancel₀ _ hm_ne_c]
    rw [hS_eq, norm_mul, norm_mul, Complex.norm_natCast]
    change m * ‖meanW (n - 1) (invCrit ζ)‖ * ‖z‖ ≤ 1 / 6
    by_cases hm0 : meanW (n - 1) (invCrit ζ) = 0
    · rw [hm0, norm_zero, mul_zero, zero_mul]
      norm_num
    · have hmu_pos : 0 < ‖meanW (n - 1) (invCrit ζ)‖ := norm_pos_iff.mpr hm0
      have hmu_ne : ‖meanW (n - 1) (invCrit ζ)‖ ≠ 0 := ne_of_gt hmu_pos
      have hscale_le : principalUnivalenceScale n (invCrit ζ) ≤ ‖meanW (n - 1) (invCrit ζ)‖⁻¹ := by
        unfold principalUnivalenceScale
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]
        exact min_le_left _ _
      have hz_le_inv : ‖z‖ ≤ ‖meanW (n - 1) (invCrit ζ)‖⁻¹ / (6 * m) :=
        le_trans hz (div_le_div_of_nonneg_right hscale_le (by positivity))
      calc m * ‖meanW (n - 1) (invCrit ζ)‖ * ‖z‖
          ≤ m * ‖meanW (n - 1) (invCrit ζ)‖ * (‖meanW (n - 1) (invCrit ζ)‖⁻¹ / (6 * m)) :=
            mul_le_mul_of_nonneg_left hz_le_inv (by positivity)
        _ = (‖meanW (n - 1) (invCrit ζ)‖ * ‖meanW (n - 1) (invCrit ζ)‖⁻¹) * (m / (6 * m)) := by ring
        _ = 1 * (m / (6 * m)) := by rw [mul_inv_cancel₀ hmu_ne]
        _ = 1 / 6 := by
            apply mul_right_cancel₀ h6m_ne
            rw [one_mul, div_mul_cancel₀ _ h6m_ne]
            ring
  -- Step 4: Quadratic sum bound `∑ k, ‖w_k z‖^2 ≤ 1 / 6` and pointwise `‖w_k z‖ ≤ 1 / 2`.
  have hwk_le : ∀ k : Fin (n - 1), ‖invCrit ζ k * z‖ ≤ ‖z‖ := fun k => by
    rw [norm_mul]
    have hw1 : ‖invCrit ζ k‖ ≤ 1 := hP.invCrit_le_one k
    calc ‖invCrit ζ k‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hR_lt_half : principalDiskRadius n ζ < 1 / 2 := principalDiskRadius_lt_half hP.hn ζ
  have hquad_le : ∑ k : Fin (n - 1), ‖invCrit ζ k * z‖ ^ 2 ≤ 1 / 6 := by
    have hR_le_sqrt : principalDiskRadius n ζ ≤ Real.sqrt (6 * m) / (6 * m) :=
      div_le_div_of_nonneg_right (pu_principalUnivalenceScale_le_sqrt n (invCrit ζ)) (by positivity)
    have hz_sq_le : ‖z‖ ^ 2 ≤ 1 / (6 * m) := by
      have hz_le_sqrt : ‖z‖ ≤ Real.sqrt (6 * m) / (6 * m) := le_trans hz hR_le_sqrt
      calc ‖z‖ ^ 2 ≤ (Real.sqrt (6 * m) / (6 * m)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg z) hz_le_sqrt 2
        _ = (Real.sqrt (6 * m)) ^ 2 / (6 * m) ^ 2 := div_pow _ _ 2
        _ = (6 * m) / (6 * m) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 1 / (6 * m) := by
            apply mul_right_cancel₀ (pow_ne_zero 2 h6m_ne)
            rw [div_mul_cancel₀ _ (pow_ne_zero 2 h6m_ne), sq, ← mul_assoc, div_mul_cancel₀ _ h6m_ne,
              one_mul]
    calc ∑ k : Fin (n - 1), ‖invCrit ζ k * z‖ ^ 2
        ≤ ∑ _k : Fin (n - 1), ‖z‖ ^ 2 :=
          Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hwk_le k) 2)
      _ = m * ‖z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ m * (1 / (6 * m)) := mul_le_mul_of_nonneg_left hz_sq_le (le_of_lt hm_pos)
      _ = 1 / 6 := by
          apply mul_right_cancel₀ h6m_ne
          calc m * (1 / (6 * m)) * (6 * m)
              = m * ((1 / (6 * m)) * (6 * m)) := by ring
            _ = m * 1 := by rw [div_mul_cancel₀ _ h6m_ne]
            _ = 1 / 6 * (6 * m) := by ring
  -- Step 5: Bound `‖A - 1‖`, `‖A‖`, and `‖B - 1‖`.
  have hA_sub : ‖A - 1‖ ≤ Real.exp (1 / 6 : ℝ) - 1 := by
    dsimp only [A]
    calc ‖Complex.exp (-S) - 1‖
        ≤ Real.exp ‖-S‖ - 1 := norm_complex_exp_sub_one_le (-S)
      _ = Real.exp ‖S‖ - 1 := by rw [norm_neg]
      _ ≤ Real.exp (1 / 6 : ℝ) - 1 := by linarith [Real.exp_le_exp.mpr hS_le]
  have hA_norm : ‖A‖ ≤ Real.exp (1 / 6 : ℝ) := by
    dsimp only [A]
    rw [norm_complex_exp_eq]
    have hre : (-S).re ≤ 1 / 6 := by
      calc (-S).re ≤ ‖-S‖ := Complex.re_le_norm (-S)
        _ = ‖S‖ := norm_neg S
        _ ≤ 1 / 6 := hS_le
    exact Real.exp_le_exp.mpr hre
  have hB_sub : ‖B - 1‖ ≤ Real.exp (1 / 6 : ℝ) - 1 := by
    set a : Fin (n - 1) → ℂ := fun k =>
      (1 + -(invCrit ζ k * z)) * Complex.exp (-(-(invCrit ζ k * z))) - 1
    have hB_eq : B = ∏ k : Fin (n - 1), (1 + a k) := by
      dsimp only [B, a]
      apply Finset.prod_congr rfl
      intro k _
      rw [neg_neg]
      ring
    rw [hB_eq]
    have hprod := norm_prod_one_add_sub_one_le_exp Finset.univ a
    have hsum_a : ∑ k : Fin (n - 1), ‖a k‖ ≤ 1 / 6 := by
      have hterm : ∀ k : Fin (n - 1), ‖a k‖ ≤ ‖invCrit ζ k * z‖ ^ 2 := by
        intro k
        have hwcf := weierstrass_canonical_factor_bound (-(invCrit ζ k * z))
        rw [norm_neg] at hwcf
        have hnorm_half : ‖invCrit ζ k * z‖ ≤ 1 / 2 := by
          linarith [hwk_le k, hz, hR_lt_half]
        have hexp_le2 : Real.exp ‖invCrit ζ k * z‖ ≤ 2 :=
          le_trans (Real.exp_le_exp.mpr hnorm_half) exp_half_le_two
        have hsq_nn : 0 ≤ ‖invCrit ζ k * z‖ ^ 2 := sq_nonneg _
        calc ‖a k‖ ≤ (1 / 2 : ℝ) * Real.exp ‖invCrit ζ k * z‖ * ‖invCrit ζ k * z‖ ^ 2 := hwcf
          _ ≤ (1 / 2 : ℝ) * 2 * ‖invCrit ζ k * z‖ ^ 2 := by nlinarith
          _ = ‖invCrit ζ k * z‖ ^ 2 := by ring
      exact le_trans (Finset.sum_le_sum (fun k _ => hterm k)) hquad_le
    linarith [Real.exp_le_exp.mpr hsum_a]
  -- Step 6: Combine `‖A * B - 1‖ ≤ exp (1 / 3) - 1 < 2 / 5`.
  have hnorm_lt : ‖(Polynomial.derivative P).eval z - 1‖ < 2 / 5 := by
    rw [hAB]
    have hsplit : A * B - 1 = (A - 1) + A * (B - 1) := by ring
    have hexp_mul : Real.exp (1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) = Real.exp (1 / 3 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have hcomb : ‖A * B - 1‖ ≤ Real.exp (1 / 3 : ℝ) - 1 := by
      calc ‖A * B - 1‖
          = ‖(A - 1) + A * (B - 1)‖ := by rw [hsplit]
        _ ≤ ‖A - 1‖ + ‖A * (B - 1)‖ := norm_add_le _ _
        _ = ‖A - 1‖ + ‖A‖ * ‖B - 1‖ := by rw [norm_mul]
        _ ≤ (Real.exp (1 / 6 : ℝ) - 1) + Real.exp (1 / 6 : ℝ) * (Real.exp (1 / 6 : ℝ) - 1) := by
            have h1 : ‖A‖ * ‖B - 1‖ ≤ Real.exp (1 / 6 : ℝ) * (Real.exp (1 / 6 : ℝ) - 1) :=
              mul_le_mul hA_norm hB_sub (norm_nonneg _) (le_of_lt (Real.exp_pos _))
            linarith
        _ = Real.exp (1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) - 1 := by ring
        _ = Real.exp (1 / 3 : ℝ) - 1 := by rw [hexp_mul]
    exact lt_of_le_of_lt hcomb exp_one_third_sub_one_lt_two_fifths
  refine ⟨hnorm_lt, ?_⟩
  have hre_diff : 1 - ((Polynomial.derivative P).eval z).re ≤
      ‖(Polynomial.derivative P).eval z - 1‖ := by
    calc 1 - ((Polynomial.derivative P).eval z).re
        = (1 - (Polynomial.derivative P).eval z).re := by
            simp only [Complex.sub_re, Complex.one_re]
      _ ≤ ‖1 - (Polynomial.derivative P).eval z‖ := Complex.re_le_norm _
      _ = ‖(Polynomial.derivative P).eval z - 1‖ := norm_sub_rev 1 _
  linarith

/-! ### Part 4: FTC Contraction, Univalence, Covering of `B(0, 3 / 5 * R)`, and Critical-Point Exclusion -/

private lemma pu_continuous_seg_pow_re_im (z₁ d : ℂ) :
    ∀ k : ℕ,
      Continuous (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re) ∧
      Continuous (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).im)
  | 0 => by
    constructor
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).re) = fun _ => (1 : ℝ) := by ext s; simp
      rw [h]; exact continuous_const
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).im) = fun _ => (0 : ℝ) := by ext s; simp
      rw [h]; exact continuous_const
  | k + 1 => by
    have ih := pu_continuous_seg_pow_re_im z₁ d k
    have hγ_re : Continuous (fun s : ℝ => (z₁ + (s : ℂ) * d).re) := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).re) = fun s : ℝ => z₁.re + s * d.re := by
        ext s; simp [Complex.add_re, Complex.mul_re]
      rw [h]; fun_prop
    have hγ_im : Continuous (fun s : ℝ => (z₁ + (s : ℂ) * d).im) := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).im) = fun s : ℝ => z₁.im + s * d.im := by
        ext s; simp [Complex.add_im, Complex.mul_im]
      rw [h]; fun_prop
    constructor
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).re) =
          fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).re -
            ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).im := by
        ext s; rw [pow_succ, Complex.mul_re]
      rw [h]
      exact (ih.1.mul hγ_re).sub (ih.2.mul hγ_im)
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).im) =
          fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).im +
            ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).re := by
        ext s; rw [pow_succ, Complex.mul_im]
      rw [h]
      exact (ih.1.mul hγ_im).add (ih.2.mul hγ_re)

private lemma pu_continuous_poly_eval_seg_re_im (Q : Polynomial ℂ) (z₁ d : ℂ) :
    Continuous (fun s : ℝ => (Q.eval (z₁ + (s : ℂ) * d)).re) ∧
    Continuous (fun s : ℝ => (Q.eval (z₁ + (s : ℂ) * d)).im) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).re + (q.eval (z₁ + (s : ℂ) * d)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).im + (q.eval (z₁ + (s : ℂ) * d)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.2.add ihq.2
  · intro k c
    have hpow := pu_continuous_seg_pow_re_im z₁ d k
    constructor
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).re -
            c.im * ((z₁ + (s : ℂ) * d) ^ k).im := by
        ext s; simp [Polynomial.eval_monomial, Complex.mul_re]
      rw [h]; exact (continuous_const.mul hpow.1).sub (continuous_const.mul hpow.2)
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).im +
            c.im * ((z₁ + (s : ℂ) * d) ^ k).re := by
        ext s; simp [Polynomial.eval_monomial, Complex.mul_im]
      rw [h]; exact (continuous_const.mul hpow.2).add (continuous_const.mul hpow.1)

private lemma pu_hasDerivAt_seg_pow_re_im (z₁ d : ℂ) (t : ℝ) :
    ∀ k : ℕ,
      HasDerivAt (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re)
        (((k : ℂ) * (z₁ + (t : ℂ) * d) ^ (k - 1) * d).re) t ∧
      HasDerivAt (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).im)
        (((k : ℂ) * (z₁ + (t : ℂ) * d) ^ (k - 1) * d).im) t
  | 0 => by
    have hre : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).re) = fun _ => (1 : ℝ) := by ext s; simp
    have him : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).im) = fun _ => (0 : ℝ) := by ext s; simp
    rw [hre, him]
    exact ⟨(hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)⟩
  | k + 1 => by
    have ih := pu_hasDerivAt_seg_pow_re_im z₁ d t k
    have hγ_re : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).re) d.re t := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).re) = fun s : ℝ => z₁.re + s * d.re := by
        ext s; simp [Complex.add_re, Complex.mul_re]
      rw [h]
      exact (((hasDerivAt_id' t).mul_const d.re).const_add z₁.re).congr_deriv (one_mul d.re)
    have hγ_im : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).im) d.im t := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).im) = fun s : ℝ => z₁.im + s * d.im := by
        ext s; simp [Complex.add_im, Complex.mul_im]
      rw [h]
      exact (((hasDerivAt_id' t).mul_const d.im).const_add z₁.im).congr_deriv (one_mul d.im)
    have hre_fun : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).re) =
        fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).re -
          ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).im := by
      ext s; rw [pow_succ, Complex.mul_re]
    have him_fun : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).im) =
        fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).im +
          ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).re := by
      ext s; rw [pow_succ, Complex.mul_im]
    set z : ℂ := z₁ + (t : ℂ) * d
    set q : ℂ := (k : ℂ) * z ^ (k - 1) * d
    have hkey : q * z + z ^ k * d = ((k + 1 : ℕ) : ℂ) * z ^ k * d := by
      dsimp only [q]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
    constructor
    · rw [hre_fun]
      refine ((ih.1.mul hγ_re).sub (ih.2.mul hγ_im)).congr_deriv ?_
      have hre_key : (q * z).re + (z ^ k * d).re = (((k + 1 : ℕ) : ℂ) * z ^ k * d).re := by
        rw [← Complex.add_re, hkey]
      rw [Complex.mul_re q z, Complex.mul_re (z ^ k) d] at hre_key
      rw [Nat.add_sub_cancel]
      change q.re * z.re + (z ^ k).re * d.re - (q.im * z.im + (z ^ k).im * d.im) =
        (((k + 1 : ℕ) : ℂ) * z ^ k * d).re
      linarith
    · rw [him_fun]
      refine ((ih.1.mul hγ_im).add (ih.2.mul hγ_re)).congr_deriv ?_
      have him_key : (q * z).im + (z ^ k * d).im = (((k + 1 : ℕ) : ℂ) * z ^ k * d).im := by
        rw [← Complex.add_im, hkey]
      rw [Complex.mul_im q z, Complex.mul_im (z ^ k) d] at him_key
      rw [Nat.add_sub_cancel]
      change q.re * z.im + (z ^ k).re * d.im + (q.im * z.re + (z ^ k).im * d.re) =
        (((k + 1 : ℕ) : ℂ) * z ^ k * d).im
      linarith

private lemma pu_hasDerivAt_poly_eval_seg_re_im (P : Polynomial ℂ) (z₁ d : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).re)
      (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d).re) t ∧
    HasDerivAt (fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).im)
      (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d).im) t := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).re + (q.eval (z₁ + (s : ℂ) * d)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, add_mul, Complex.add_re]
      exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).im + (q.eval (z₁ + (s : ℂ) * d)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, add_mul, Complex.add_im]
      exact ihp.2.add ihq.2
  · intro k c
    have hpow := pu_hasDerivAt_seg_pow_re_im z₁ d t k
    set z : ℂ := z₁ + (t : ℂ) * d
    set q : ℂ := (k : ℂ) * z ^ (k - 1) * d
    have hmon : (Polynomial.derivative (Polynomial.monomial k c)).eval z * d = c * q := by
      dsimp only [q]
      simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    constructor
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).re -
            c.im * ((z₁ + (s : ℂ) * d) ^ k).im := by
        ext s; simp [Polynomial.eval_monomial, Complex.mul_re]
      rw [h]
      refine ((hpow.1.const_mul c.re).sub (hpow.2.const_mul c.im)).congr_deriv ?_
      change c.re * q.re - c.im * q.im =
        ((Polynomial.derivative (Polynomial.monomial k c)).eval z * d).re
      rw [hmon, Complex.mul_re c q]
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).im +
            c.im * ((z₁ + (s : ℂ) * d) ^ k).re := by
        ext s; simp [Polynomial.eval_monomial, Complex.mul_im]
      rw [h]
      refine ((hpow.2.const_mul c.re).add (hpow.1.const_mul c.im)).congr_deriv ?_
      change c.re * q.im + c.im * q.re =
        ((Polynomial.derivative (Polynomial.monomial k c)).eval z * d).im
      rw [hmon, Complex.mul_im c q]

private lemma pu_poly_eval_sub_id_norm_le (P : Polynomial ℂ) (z₁ z₂ : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Polynomial.derivative P).eval (z₁ + (t : ℂ) * (z₂ - z₁)) - 1‖ ≤ M) :
    ‖(P.eval z₂ - z₂) - (P.eval z₁ - z₁)‖ ≤ M * ‖z₂ - z₁‖ := by
  set w : ℂ := (P.eval z₂ - z₂) - (P.eval z₁ - z₁)
  set d : ℂ := z₂ - z₁
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    exact mul_nonneg hM (norm_nonneg d)
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set a : ℝ := w.re / ‖w‖
    set b : ℝ := w.im / ‖w‖
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : a * w.re + b * w.im = ‖w‖ := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    let u : ℝ → ℝ := fun s => (P.eval (z₁ + (s : ℂ) * d) - (z₁ + (s : ℂ) * d)).re
    let v : ℝ → ℝ := fun s => (P.eval (z₁ + (s : ℂ) * d) - (z₁ + (s : ℂ) * d)).im
    let u' : ℝ → ℝ := fun t => (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) - 1) * d).re
    let v' : ℝ → ℝ := fun t => (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) - 1) * d).im
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have hP_d := (pu_hasDerivAt_poly_eval_seg_re_im P z₁ d t).1
      have hγ_d : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).re) d.re t := by
        have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).re) = fun s : ℝ => z₁.re + s * d.re := by
          ext s; simp [Complex.add_re, Complex.mul_re]
        rw [h]
        exact (((hasDerivAt_id' t).mul_const d.re).const_add z₁.re).congr_deriv (one_mul d.re)
      have hfun : u = fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).re - (z₁ + (s : ℂ) * d).re := by
        ext s; dsimp only [u]; rw [Complex.sub_re]
      rw [hfun]
      refine (hP_d.sub hγ_d).congr_deriv ?_
      dsimp only [u']
      have h1 := Complex.sub_re ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d) d
      rw [sub_mul, one_mul]
      exact h1.symm
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have hP_d := (pu_hasDerivAt_poly_eval_seg_re_im P z₁ d t).2
      have hγ_d : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).im) d.im t := by
        have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).im) = fun s : ℝ => z₁.im + s * d.im := by
          ext s; simp [Complex.add_im, Complex.mul_im]
        rw [h]
        exact (((hasDerivAt_id' t).mul_const d.im).const_add z₁.im).congr_deriv (one_mul d.im)
      have hfun : v = fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).im - (z₁ + (s : ℂ) * d).im := by
        ext s; dsimp only [v]; rw [Complex.sub_im]
      rw [hfun]
      refine (hP_d.sub hγ_d).congr_deriv ?_
      dsimp only [v']
      have h1 := Complex.sub_im ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d) d
      rw [sub_mul, one_mul]
      exact h1.symm
    let ψ : ℝ → ℝ := fun s => (M * ‖d‖) * s - (a * u s + b * v s)
    let ψ' : ℝ → ℝ := fun t => M * ‖d‖ - (a * u' t + b * v' t)
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => (M * ‖d‖) * s) (M * ‖d‖) t :=
        ((hasDerivAt_id' t).const_mul (M * ‖d‖)).congr_deriv (by ring)
      exact hlin.sub (((hu t).const_mul a).add ((hv t).const_mul b))
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      set q : ℂ := ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) - 1) * d
      have hq_sq : (u' t) ^ 2 + (v' t) ^ 2 = ‖q‖ ^ 2 := by
        change q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hdot_le : a * u' t + b * v' t ≤ ‖q‖ := by
        have hsq : (a * u' t + b * v' t) ^ 2 ≤ ‖q‖ ^ 2 := by
          have hid : (a * u' t + b * v' t) ^ 2 + (a * v' t - b * u' t) ^ 2 =
              (a ^ 2 + b ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, hq_sq] at hid
          linarith [sq_nonneg (a * v' t - b * u' t)]
        exact le_of_sq_le_sq hsq (norm_nonneg q)
      have hq_le : ‖q‖ ≤ M * ‖d‖ := by
        dsimp only [q]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg d)
      exact sub_nonneg.mpr (le_trans hdot_le hq_le)
    have hcont : Continuous ψ' := by
      have hP' := pu_continuous_poly_eval_seg_re_im (Polynomial.derivative P) z₁ d
      have hu'_c : Continuous u' := by
        have h : u' = fun t : ℝ =>
            ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d)).re * d.re -
              ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d)).im * d.im - d.re := by
          ext t
          dsimp only [u']
          rw [sub_mul, one_mul, Complex.sub_re, Complex.mul_re]
        rw [h]
        exact ((hP'.1.mul continuous_const).sub (hP'.2.mul continuous_const)).sub continuous_const
      have hv'_c : Continuous v' := by
        have h : v' = fun t : ℝ =>
            ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d)).re * d.im +
              ((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d)).im * d.re - d.im := by
          ext t
          dsimp only [v']
          rw [sub_mul, one_mul, Complex.sub_im, Complex.mul_im]
        rw [h]
        exact ((hP'.1.mul continuous_const).add (hP'.2.mul continuous_const)).sub continuous_const
      exact continuous_const.sub ((continuous_const.mul hu'_c).add (continuous_const.mul hv'_c))
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) (hcont.intervalIntegrable 0 1)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hseg0 : z₁ + ((0 : ℝ) : ℂ) * d = z₁ := by simp
    have hseg1 : z₁ + ((1 : ℝ) : ℂ) * d = z₂ := by dsimp only [d]; push_cast; ring
    have hu_diff : u 1 - u 0 = w.re := by
      dsimp only [u, w]
      rw [hseg1, hseg0]
      simp only [Complex.sub_re]
    have hv_diff : v 1 - v 0 = w.im := by
      dsimp only [v, w]
      rw [hseg1, hseg0]
      simp only [Complex.sub_im]
    have hdiff : ψ 1 - ψ 0 = M * ‖d‖ - ‖w‖ := by
      dsimp only [ψ]
      linear_combination -a * hu_diff - b * hv_diff - hab_dot
    linarith

/-- **FTC `(2 / 5)`-Contraction of `P - id` on the Principal Disk**:
    For any `z₁, z₂ : ℂ` with `‖z₁‖ ≤ principalDiskRadius n ζ` and
    `‖z₂‖ ≤ principalDiskRadius n ζ`:
      `‖(P.eval z₂ - z₂) - (P.eval z₁ - z₁)‖ ≤ (2 / 5) * ‖z₂ - z₁‖`. -/
theorem poly_sub_id_lipschitz_on_disk {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ principalDiskRadius n ζ)
    (hz₂ : ‖z₂‖ ≤ principalDiskRadius n ζ) :
    ‖(P.eval z₂ - z₂) - (P.eval z₁ - z₁)‖ ≤ (2 / 5 : ℝ) * ‖z₂ - z₁‖ := by
  set R : ℝ := principalDiskRadius n ζ
  refine pu_poly_eval_sub_id_norm_le P z₁ z₂ (by norm_num : (0 : ℝ) ≤ 2 / 5) ?_
  intro t ht
  have hseg_le : ‖z₁ + (t : ℂ) * (z₂ - z₁)‖ ≤ R := by
    have hconv : z₁ + (t : ℂ) * (z₂ - z₁) = ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂ := by
      push_cast; ring
    calc ‖z₁ + (t : ℂ) * (z₂ - z₁)‖
        = ‖((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂‖ := by rw [hconv]
      _ ≤ ‖((1 - t : ℝ) : ℂ) * z₁‖ + ‖(t : ℂ) * z₂‖ := norm_add_le _ _
      _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := by
            have h1 : (1 - t) * ‖z₁‖ ≤ (1 - t) * R :=
              mul_le_mul_of_nonneg_left hz₁ (by linarith [ht.2])
            have h2 : t * ‖z₂‖ ≤ t * R := mul_le_mul_of_nonneg_left hz₂ ht.1
            linarith
      _ = R := by ring
  exact le_of_lt (deriv_sub_one_lt_two_fifths_on_disk hP hseg_le).1

/-- **Noshiro–Warschawski Univalence on the Principal Disk** (Lemma `lem:univalence` Part 1):
    `P` is injective on the closed disk `‖z‖ ≤ principalDiskRadius n ζ`. -/
theorem poly_injective_on_principal_disk {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ principalDiskRadius n ζ)
    (hz₂ : ‖z₂‖ ≤ principalDiskRadius n ζ)
    (heq : P.eval z₁ = P.eval z₂) :
    z₁ = z₂ := by
  have hlip := poly_sub_id_lipschitz_on_disk hP hz₁ hz₂
  have hsub : (P.eval z₂ - z₂) - (P.eval z₁ - z₁) = -(z₂ - z₁) := by
    rw [heq]; ring
  rw [hsub, norm_neg] at hlip
  have hzero : ‖z₂ - z₁‖ = 0 := by linarith [norm_nonneg (z₂ - z₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- **Lower Modulus Bound on the Principal Disk**:
    For every `z : ℂ` with `‖z‖ ≤ principalDiskRadius n ζ`, `(3 / 5) * ‖z‖ ≤ ‖P.eval z‖`. -/
theorem poly_norm_ge_three_fifths_on_disk {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {z : ℂ} (hz : ‖z‖ ≤ principalDiskRadius n ζ) :
    (3 / 5 : ℝ) * ‖z‖ ≤ ‖P.eval z‖ := by
  have h0 : ‖(0 : ℂ)‖ ≤ principalDiskRadius n ζ := by
    rw [norm_zero]
    exact le_of_lt (principalDiskRadius_pos hP.hn ζ)
  have hlip := poly_sub_id_lipschitz_on_disk hP h0 hz
  rw [hP.eval_zero, sub_zero, sub_zero, sub_zero] at hlip
  have htri : ‖z‖ ≤ ‖P.eval z‖ + ‖P.eval z - z‖ := by
    calc ‖z‖ = ‖P.eval z - (P.eval z - z)‖ := by congr 1; ring
      _ ≤ ‖P.eval z‖ + ‖P.eval z - z‖ := norm_sub_le _ _
  linarith

/-- **Critical-Point Exclusion from the Principal Disk**:
    Every critical point `ζ k` lies strictly outside the closed principal disk:
    `principalDiskRadius n ζ < ‖ζ k‖`. -/
theorem poly_crit_norm_gt_principalDiskRadius {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (k : Fin (n - 1)) :
    principalDiskRadius n ζ < ‖ζ k‖ := by
  by_contra hle
  have hle' : ‖ζ k‖ ≤ principalDiskRadius n ζ := not_lt.mp hle
  have hlt := (deriv_sub_one_lt_two_fifths_on_disk hP hle').1
  rw [isNormalizedDualSmalePoly_deriv_eval_crit hP k, zero_sub, norm_neg, norm_one] at hlt
  linarith

/-- **Principal Disk Covering Theorem (Lemma `lem:univalence` Part 2, via Picard Contraction)**:
    For every `w : ℂ` with `‖w‖ ≤ (3 / 5) * principalDiskRadius n ζ`, there exists a unique
    `z : ℂ` with `‖z‖ ≤ principalDiskRadius n ζ` and `P.eval z = w`. -/
theorem poly_covers_three_fifths_disk {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {w : ℂ} (hw : ‖w‖ ≤ (3 / 5 : ℝ) * principalDiskRadius n ζ) :
    ∃ z : ℂ, ‖z‖ ≤ principalDiskRadius n ζ ∧ P.eval z = w ∧
      ∀ z' : ℂ, ‖z'‖ ≤ principalDiskRadius n ζ → P.eval z' = w → z' = z := by
  set R : ℝ := principalDiskRadius n ζ
  have hR_pos : 0 < R := principalDiskRadius_pos hP.hn ζ
  have h0_le : ‖(0 : ℂ)‖ ≤ R := by rw [norm_zero]; exact le_of_lt hR_pos
  set T : ℂ → ℂ := fun z => w + z - P.eval z
  have hT_ball : ∀ z : ℂ, ‖z‖ ≤ R → ‖T z‖ ≤ R := by
    intro z hz
    have hlip0 := poly_sub_id_lipschitz_on_disk hP h0_le hz
    rw [hP.eval_zero, sub_zero, sub_zero, sub_zero] at hlip0
    have hTz : T z = w - (P.eval z - z) := by dsimp only [T]; ring
    calc ‖T z‖ = ‖w - (P.eval z - z)‖ := by rw [hTz]
      _ ≤ ‖w‖ + ‖P.eval z - z‖ := norm_sub_le _ _
      _ ≤ (3 / 5 : ℝ) * R + (2 / 5 : ℝ) * ‖z‖ := by linarith
      _ ≤ (3 / 5 : ℝ) * R + (2 / 5 : ℝ) * R := by linarith
      _ = R := by ring
  have hT_lip : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
      ‖T z₂ - T z₁‖ ≤ (2 / 5 : ℝ) * ‖z₂ - z₁‖ := by
    intro z₁ z₂ hz₁ hz₂
    have hsub : T z₂ - T z₁ = -((P.eval z₂ - z₂) - (P.eval z₁ - z₁)) := by dsimp only [T]; ring
    rw [hsub, norm_neg]
    exact poly_sub_id_lipschitz_on_disk hP hz₁ hz₂
  let x : ℕ → ℂ := fun k => Nat.rec (0 : ℂ) (fun _ z => T z) k
  have hx_ball : ∀ k : ℕ, ‖x k‖ ≤ R := by
    intro k
    induction k with
    | zero => exact h0_le
    | succ k ih => exact hT_ball (x k) ih
  have hx_step : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ (2 / 5 : ℝ) ^ k * R := by
    intro k
    induction k with
    | zero =>
      have h10 : x 1 - x 0 = w := by
        change T 0 - 0 = w
        dsimp only [T]
        rw [hP.eval_zero]
        ring
      change ‖x 1 - x 0‖ ≤ (2 / 5 : ℝ) ^ 0 * R
      rw [h10, pow_zero, one_mul]
      linarith
    | succ k ih =>
      calc ‖x (k + 2) - x (k + 1)‖
          = ‖T (x (k + 1)) - T (x k)‖ := rfl
        _ ≤ (2 / 5 : ℝ) * ‖x (k + 1) - x k‖ := hT_lip (x k) (x (k + 1)) (hx_ball k) (hx_ball (k + 1))
        _ ≤ (2 / 5 : ℝ) * ((2 / 5 : ℝ) ^ k * R) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 5 : ℝ) ^ (k + 1) * R := by rw [pow_succ']; ring
  have hx_diff : ∀ m d : ℕ,
      ‖x (m + d) - x m‖ ≤ (5 / 3 : ℝ) * ((2 / 5 : ℝ) ^ m - (2 / 5 : ℝ) ^ (m + d)) * R := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : ‖x (m + (d + 1)) - x m‖ ≤ ‖x (m + d + 1) - x (m + d)‖ + ‖x (m + d) - x m‖ := by
        have hsplit : x (m + (d + 1)) - x m = (x (m + d + 1) - x (m + d)) + (x (m + d) - x m) := by
          have : m + (d + 1) = m + d + 1 := by omega
          rw [this]; ring
        rw [hsplit]
        exact norm_add_le _ _
      have hstep := hx_step (m + d)
      have hpow_eq : (2 / 5 : ℝ) ^ (m + (d + 1)) = (2 / 5 : ℝ) ^ (m + d) * (2 / 5 : ℝ) := by
        have : m + (d + 1) = m + d + 1 := by omega
        rw [this, pow_succ]
      rw [hpow_eq]
      have hcalc : (2 / 5 : ℝ) ^ (m + d) * R +
          (5 / 3 : ℝ) * ((2 / 5 : ℝ) ^ m - (2 / 5 : ℝ) ^ (m + d)) * R =
          (5 / 3 : ℝ) * ((2 / 5 : ℝ) ^ m - (2 / 5 : ℝ) ^ (m + d) * (2 / 5 : ℝ)) * R := by ring
      linarith
  have hx_dist_le : ∀ m k : ℕ, m ≤ k → dist (x m) (x k) ≤ (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ m * R := by
    intro m k hmk
    rw [dist_eq_norm, norm_sub_rev]
    have hk : m + (k - m) = k := Nat.add_sub_of_le hmk
    rw [← hk]
    have hd := hx_diff m (k - m)
    have hnn : 0 ≤ (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ (m + (k - m)) * R := by positivity
    have hsplit : (5 / 3 : ℝ) * ((2 / 5 : ℝ) ^ m - (2 / 5 : ℝ) ^ (m + (k - m))) * R =
        (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ m * R - (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ (m + (k - m)) * R := by ring
    linarith
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := (5 / 3 : ℝ) * R + 1
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hpow0 : Tendsto (fun m : ℕ => (2 / 5 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hbound_of_ge : ∀ j : ℕ, N ≤ j → (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ j * R < ε := by
      intro j hj
      have hdist := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / 5 : ℝ) ^ j)] at hdist
      have h1 : (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ j * R < (5 / 3 : ℝ) * (ε / C) * R :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hdist (by norm_num : (0 : ℝ) < 5 / 3)) hR_pos
      have h2 : (5 / 3 : ℝ) * (ε / C) * R < C * (ε / C) := by
        have hlt : (5 / 3 : ℝ) * R < C := by dsimp only [C]; linarith
        have hm2 := mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)
        have heq : (5 / 3 : ℝ) * (ε / C) * R = (5 / 3 : ℝ) * R * (ε / C) := by ring
        linarith
      have h3 : C * (ε / C) = ε := by rw [mul_comm, div_mul_cancel₀ ε (ne_of_gt hC_pos)]
      linarith
    rcases le_total m k with hmk | hkm
    · exact lt_of_le_of_lt (hx_dist_le m k hmk) (hbound_of_ge m hm)
    · rw [dist_comm]
      exact lt_of_le_of_lt (hx_dist_le k m hkm) (hbound_of_ge k hk)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hz_ball : ‖z‖ ≤ R := by
    by_contra hgt
    have hgt' : R < ‖z‖ := not_le.mp hgt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (‖z‖ - R) (by linarith)
    have hd := hN N le_rfl
    rw [dist_eq_norm] at hd
    have htri : ‖z‖ ≤ ‖x N‖ + ‖x N - z‖ := by
      calc ‖z‖ = ‖x N - (x N - z)‖ := by congr 1; ring
        _ ≤ ‖x N‖ + ‖x N - z‖ := norm_sub_le _ _
    linarith [hx_ball N]
  have hz_fix : T z = z := by
    by_contra hne
    have hpos : 0 < ‖T z - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (‖T z - z‖ / 2) (by linarith)
    have hN0 := hN N le_rfl
    have hN1 := hN (N + 1) (Nat.le_succ N)
    rw [dist_eq_norm] at hN0 hN1
    have htri : ‖T z - z‖ ≤ ‖T z - T (x N)‖ + ‖x (N + 1) - z‖ := by
      have hsplit : T z - z = (T z - T (x N)) + (x (N + 1) - z) := by
        change T z - z = (T z - T (x N)) + (T (x N) - z)
        ring
      rw [hsplit]
      exact norm_add_le _ _
    have hlipN : ‖T z - T (x N)‖ ≤ (2 / 5 : ℝ) * ‖x N - z‖ := by
      rw [norm_sub_rev (x N) z]
      exact hT_lip (x N) z (hx_ball N) hz_ball
    linarith
  have hP_eq : P.eval z = w := by
    dsimp only [T] at hz_fix
    linear_combination -hz_fix
  exact ⟨z, hz_ball, hP_eq,
    fun z' hz' hPz' => poly_injective_on_principal_disk hP hz' hz_ball (hPz'.trans hP_eq.symm)⟩

/-! ### Part 5: Clopen Separation & Unconditional Principal Univalence Radius Lower Bound -/

/-- **Clopen Separation of Sublevel Sets Below `(3 / 5) * principalDiskRadius`**:
    If `maxCritVal P n hP.hn ζ < (3 / 5) * principalDiskRadius n ζ`, then the polynomial
    sublevel set `{z : ℂ | ‖P.eval z‖ < (3 / 5) * principalDiskRadius n ζ}` is NOT preconnected:
    `Metric.ball 0 R` (containing `0`) and `(Metric.closedBall 0 R)ᶜ` (containing `ζ 0`)
    form a disjoint open separation of it. -/
theorem sublevel_not_isPreconnected_of_maxCritVal_lt {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (hlt : maxCritVal P n hP.hn ζ < (3 / 5 : ℝ) * principalDiskRadius n ζ) :
    ¬ IsPreconnected {z : ℂ | ‖P.eval z‖ < (3 / 5 : ℝ) * principalDiskRadius n ζ} := by
  intro hconn
  set R : ℝ := principalDiskRadius n ζ
  set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < (3 / 5 : ℝ) * R}
  have hR_pos : 0 < R := principalDiskRadius_pos hP.hn ζ
  have hu_open : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hv_open : IsOpen (Metric.closedBall (0 : ℂ) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hsub : U ⊆ Metric.ball (0 : ℂ) R ∪ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    by_cases hcb : z ∈ Metric.closedBall (0 : ℂ) R
    · left
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hcb
      have hlb : (3 / 5 : ℝ) * ‖z‖ ≤ ‖P.eval z‖ := poly_norm_ge_three_fifths_on_disk hP hcb
      have hzU : ‖P.eval z‖ < (3 / 5 : ℝ) * R := hz
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      linarith
    · right
      exact hcb
  have hne_u : (U ∩ Metric.ball (0 : ℂ) R).Nonempty := by
    refine ⟨0, ?_, ?_⟩
    · change ‖P.eval 0‖ < (3 / 5 : ℝ) * R
      rw [hP.eval_zero, norm_zero]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_zero]
      exact hR_pos
  have hne_v : (U ∩ (Metric.closedBall (0 : ℂ) R)ᶜ).Nonempty := by
    set k₀ : Fin (n - 1) := ⟨0, by have := hP.hn; omega⟩
    refine ⟨ζ k₀, ?_, ?_⟩
    · change ‖P.eval (ζ k₀)‖ < (3 / 5 : ℝ) * R
      exact lt_of_le_of_lt (norm_eval_crit_le_maxCritVal P n hP.hn ζ k₀) hlt
    · intro hcb
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hcb
      have hgt : R < ‖ζ k₀‖ := poly_crit_norm_gt_principalDiskRadius hP k₀
      linarith
  obtain ⟨z, _, hz_ball, hz_not_cb⟩ := hconn (Metric.ball (0 : ℂ) R) (Metric.closedBall (0 : ℂ) R)ᶜ
    hu_open hv_open hsub hne_u hne_v
  apply hz_not_cb
  rw [Metric.mem_ball] at hz_ball
  rw [Metric.mem_closedBall]
  exact le_of_lt hz_ball

/-- **Principal Univalence Lower Bound (Lemma `lem:univalence` of the Paper)**:
    For any normalized Dual Smale polynomial `P : Polynomial ℂ` whose super-critical
    sublevel sets `{z : ℂ | ‖P.eval z‖ < r}` (`r > maxCritVal P n hP.hn ζ`) are preconnected:
      1. `(3 / 5) * principalDiskRadius n ζ ≤ maxCritVal P n hP.hn ζ`,
      2. `(1 / 10) * principalUnivalenceScale n (invCrit ζ) ≤ (n - 1) * maxCritVal P n hP.hn ζ`. -/
theorem principal_univalence_maxCritVal_ge {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (hconn : ∀ r : ℝ, maxCritVal P n hP.hn ζ < r →
      IsPreconnected {z : ℂ | ‖P.eval z‖ < r}) :
    (3 / 5 : ℝ) * principalDiskRadius n ζ ≤ maxCritVal P n hP.hn ζ ∧
    (1 / 10 : ℝ) * principalUnivalenceScale n (invCrit ζ) ≤
      ((n - 1 : ℕ) : ℝ) * maxCritVal P n hP.hn ζ := by
  have hge : (3 / 5 : ℝ) * principalDiskRadius n ζ ≤ maxCritVal P n hP.hn ζ := by
    by_contra hlt
    have hlt' : maxCritVal P n hP.hn ζ < (3 / 5 : ℝ) * principalDiskRadius n ζ := not_le.mp hlt
    exact sublevel_not_isPreconnected_of_maxCritVal_lt hP hlt'
      (hconn ((3 / 5 : ℝ) * principalDiskRadius n ζ) hlt')
  refine ⟨hge, ?_⟩
  have hm_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hge hm_nn
  have hlhs : ((n - 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) * principalDiskRadius n ζ) =
      (1 / 10 : ℝ) * principalUnivalenceScale n (invCrit ζ) := by
    calc ((n - 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) * principalDiskRadius n ζ)
        = (3 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * principalDiskRadius n ζ) := by ring
      _ = (1 / 10 : ℝ) * principalUnivalenceScale n (invCrit ζ) :=
            three_fifths_mul_principalDiskRadius n hP.hn ζ
  linarith

/-! ### Part 6: Single-Hypothesis Lock 3 (`LemniscateConnectedAndCapacity`) & Main Theorem Reduction -/

/-- **Single Classical Potential-Theoretic Hypothesis for Lock 3 (Main Theorem 4)**:
    Since the entire Principal Univalence Lower Bound (`principal_univalence_maxCritVal_ge`),
    the concrete radii `maxCritNorm` / `maxCritVal`, the maximum-modulus domination, and the
    built-in truncation / algebraic elimination are all proved unconditionally inside Lean 4,
    Main Theorem 4 reduces to this single classical potential-theoretic package:
      1. `sublevel_preconnected`: for every `r > maxCritVal P n hn ζ`, the polynomial sublevel
         set `{z : ℂ | ‖P.eval z‖ < r}` is preconnected (Lemma `lem:no-escape`);
      2. `capacity_le`: the Fekete–Szegő / Ransford / Koebe-1/4 lemniscate capacity bound
         `(maxCritNorm / (n * maxCritVal)) * ∏ k, (‖(ζ k)⁻¹‖ * maxCritNorm) ≤ 4 ^ n`. -/
structure LemniscateConnectedAndCapacity (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) : Prop where
  sublevel_preconnected :
    ∀ r : ℝ, maxCritVal P n hn ζ < r → IsPreconnected {z : ℂ | ‖P.eval z‖ < r}
  capacity_le :
    (maxCritNorm n hn ζ / ((n : ℝ) * maxCritVal P n hn ζ)) *
      ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * maxCritNorm n hn ζ) ≤ (4 : ℝ) ^ n

/-- **Unconditional Discharge of `Lock3CapacityAnalyticInput` from `LemniscateConnectedAndCapacity`**:
    Eliminates the existential radii `L, r_n` and discharges the principal univalence lower bound
    and maximum-modulus domination inside the Lean 4 kernel. -/
theorem lock3CapacityAnalyticInput_of_lemniscate {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K) :
    Lock3CapacityAnalyticInput P n hP.hn ζ δ K := by
  have huniv := principal_univalence_maxCritVal_ge hP hLem.sublevel_preconnected
  refine ⟨hK, maxCritNorm n hP.hn ζ, maxCritVal P n hP.hn ζ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact maxCritNorm_pos hP
  · have hpos : 0 < (3 / 5 : ℝ) * principalDiskRadius n ζ :=
      mul_pos (by norm_num) (principalDiskRadius_pos hP.hn ζ)
    linarith [huniv.1]
  · exact one_le_invCrit_mul_maxCritNorm hP
  · exact hLem.capacity_le
  · exact mul_maxCritVal_le_dualSmaleMaxPoly_mul_maxCritNorm hP
  · exact huniv.2

/-- **Sharp Main Theorem 4 (Lock 3) for `P : Polynomial ℂ` from `LemniscateConnectedAndCapacity` ONLY**
    (preserving `1 / 0 = +∞` at `meanW = 0` via `principalUnivalenceScale`). -/
theorem lock3_main_theorem4_from_lemniscate_poly_sharp {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        principalUnivalenceScale n (invCrit ζ)) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_main_theorem4_poly_sharp hP hδ_nn (lock3CapacityAnalyticInput_of_lemniscate hP hLem hK)

/-- **Main Theorem 4 (Lock 3) for Real `P : Polynomial ℂ` from `LemniscateConnectedAndCapacity` ONLY**:
    With the entire Principal Univalence Lower Bound proved unconditionally inside Lean 4,
    `LemniscateConnectedAndCapacity` alone implies:
      `4 ^ (-n / (K + 1)) * ((δ * n / (10 * (n - 1))) * min (‖meanW‖⁻¹) √(6 (n - 1))) ^ (K / (K + 1))
        ≤ dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_main_theorem4_from_lemniscate_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        min (‖meanW (n - 1) (invCrit ζ)‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)))) ^
        ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_main_theorem4_poly hP hδ_nn (lock3CapacityAnalyticInput_of_lemniscate hP hLem hK)

/-- **Strict Exceedance `1 < dualSmaleMaxPoly` from `LemniscateConnectedAndCapacity` ONLY**:
    Under non-origin-collapsing `η * (n - 1) ≤ K`, small empirical mean
    `‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η` (including `meanW = 0`), and
    `nLock3Main4 δ η ≤ n`, `LemniscateConnectedAndCapacity` alone implies
    `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_strict_gt_one_from_lemniscate_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ η : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hmean : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η)
    (hn_ge : nLock3Main4 δ η ≤ (n : ℝ)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_strict_gt_one_poly hP hδ_pos hη_pos
    (lock3CapacityAnalyticInput_of_lemniscate hP hLem hK) hη hmean hn_ge

/-- **Effective Main Theorem 1 for Real `P : Polynomial ℂ` Using `LemniscateConnectedAndCapacity`**:
    Discharges Lock 3 directly inside Lean 4 from `LemniscateConnectedAndCapacity` (with the
    entire Principal Univalence Lower Bound proved unconditionally) and exhaustively dispatches
    Lock 1 and Lock 2 across the `R₀ = r0Main4 δ η`, `V_cut = 55 / 100` three-regime partition. -/
theorem main_theorem_1_from_lemniscate_lock3_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ η N_L2 N_L1_alg N_L1_exp : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : max (nLock3Main4 δ η) (max N_L2 (max N_L1_alg N_L1_exp)) ≤ (n : ℝ))
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hL2 : Lock2EffectiveAnalyticHyp P n hP.hn ζ (r0Main4 δ η) (55 / 100) N_L2)
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Main4 δ η) (55 / 100) N_L1_alg N_L1_exp) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  main_theorem_1_from_lock3_main4_poly hP hδ_pos hη_pos hη hn_ge
    (lock3CapacityAnalyticInput_of_lemniscate hP hLem hK) hL2 hL1

end DualSmaleAsymptotic
