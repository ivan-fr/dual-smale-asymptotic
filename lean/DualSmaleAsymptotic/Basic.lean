/-
  DualSmaleAsymptotic/Basic.lean

  Core definitions and exact algebraic moment identities for the Asymptotic Dual Smale
  Mean Value Conjecture:
    1. Elementary symmetric polynomials `elemSym` and the normalized critical-point
       divided difference `dualSmaleQuotient n w j`, with exact scale and permutation
       invariance.
    2. Empirical inverse-critical-point moments: `meanW`, `moment2`, `varAbs`,
       `w2Sq`, and `w1Dist`.
    3. Exact Parallel-Axis Identities:
         `w2Sq m w z = varAbs m w + ‖meanW m w - z‖ ^ 2`
         `1 - ‖meanW m w‖ ^ 2 = (1 / m) * ∑ k, (1 - ‖w k‖ ^ 2) + varAbs m w`
       and the exact unit-disk lower bound
         `‖1 / meanW m w‖ - 1 ≥ (1 / 2) * varAbs m w`.
    4. Exact `W_2` moment consequences for the stability proof (`δ ≤ (meanW m w).re`).
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleAsymptotic

/-! ### Part 1: Elementary Symmetric Polynomials and `dualSmaleQuotient` -/

/-- Elementary symmetric polynomial `e_k(z_0, ..., z_{m-1})` of degree `k` in `m` variables. -/
noncomputable def elemSym : (m : ℕ) → (Fin m → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | m + 1, z, k + 1 =>
      elemSym m (fun i => z i.castSucc) (k + 1) +
      z (Fin.last m) * elemSym m (fun i => z i.castSucc) k

lemma elemSym_zero_right (m : ℕ) (w : Fin m → ℂ) : elemSym m w 0 = 1 := by
  cases m <;> rfl

lemma elemSym_one_right (m : ℕ) (w : Fin m → ℂ) :
    elemSym m w 1 = ∑ i : Fin m, w i := by
  induction m with
  | zero => simp [elemSym]
  | succ m ih =>
    simp only [elemSym, elemSym_zero_right, mul_one, ih, Fin.sum_univ_castSucc]

lemma elemSym_eq_zero_of_lt :
    ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ), m < k → elemSym m v k = 0 := by
  intro m
  induction m with
  | zero =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k => simp [elemSym]
  | succ m ihm =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSym]
      rw [ihm _ (k + 1) (by omega), ihm _ k (by omega), mul_zero, add_zero]

lemma elemSym_mul_scale (m : ℕ) (u : Fin m → ℂ) (c : ℂ) (d : ℕ) :
    elemSym m (fun i => u i * c) d = elemSym m u d * c ^ d := by
  induction m generalizing d with
  | zero => cases d <;> simp [elemSym]
  | succ m ih =>
    cases d with
    | zero => simp [elemSym]
    | succ d => simp only [elemSym, ih]; ring

private lemma eval_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  change (Polynomial.evalRingHom z) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom z) (f i)
  exact map_sum (Polynomial.evalRingHom z) f s

theorem prod_one_sub_eq_sum_elemSym :
    ∀ (m : ℕ) (w : Fin m → ℂ) (z : ℂ),
      (∏ k : Fin m, (1 - w k * z)) =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m w d * z ^ d := by
  intro m
  induction m with
  | zero => intro w z; simp [elemSym]
  | succ m ih =>
    intro w z
    rw [Fin.prod_univ_castSucc, ih (fun i => w i.castSucc) z]
    have hlast : elemSym m (fun i => w i.castSucc) (m + 1) = 0 :=
      elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
    symm
    rw [Finset.sum_range_succ']
    have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
    rw [he0_succ]; simp only [pow_zero, mul_one]
    have hsplit : ∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym (m + 1) w (d + 1) * z ^ (d + 1) =
        (∑ d ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) -
        (w (Fin.last m) * z) *
          (∑ d ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; dsimp only [elemSym]; ring
    rw [hsplit]
    have h1 : (∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) + 1 =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d := by
      rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
      simp [he0]
    linear_combination h1

theorem elemSym_comp_equiv (m : ℕ) (w : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) (d : ℕ) :
    elemSym m (fun i => w (σ i)) d = elemSym m w d := by
  by_cases hd : m < d
  · rw [elemSym_eq_zero_of_lt m _ d hd, elemSym_eq_zero_of_lt m _ d hd]
  · set P₁ : ℂ[X] :=
      ∑ k ∈ Finset.range (m + 1), C ((-1 : ℂ) ^ k * elemSym m (fun i => w (σ i)) k) * X ^ k
    set P₂ : ℂ[X] :=
      ∑ k ∈ Finset.range (m + 1), C ((-1 : ℂ) ^ k * elemSym m w k) * X ^ k
    have heval : ∀ z : ℂ, P₁.eval z = P₂.eval z := by
      intro z
      have h1 : P₁.eval z = ∏ k : Fin m, (1 - w (σ k) * z) := by
        dsimp [P₁]; rw [eval_finset_sum_c, prod_one_sub_eq_sum_elemSym]
        apply Finset.sum_congr rfl; intro k _; simp
      have h2 : P₂.eval z = ∏ k : Fin m, (1 - w k * z) := by
        dsimp [P₂]; rw [eval_finset_sum_c, prod_one_sub_eq_sum_elemSym]
        apply Finset.sum_congr rfl; intro k _; simp
      rw [h1, h2]
      exact Equiv.prod_comp σ (fun k => 1 - w k * z)
    have hPeq : P₁ = P₂ := Polynomial.funext heval
    have hcoeff := congrArg (fun P => P.coeff d) hPeq
    have hc1 : P₁.coeff d = (-1 : ℂ) ^ d * elemSym m (fun i => w (σ i)) d := by
      dsimp [P₁]
      change (Polynomial.lcoeff ℂ d) (∑ k ∈ Finset.range (m + 1), _) = _
      rw [map_sum, Finset.sum_eq_single d]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro b _ hbd
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hc2 : P₂.coeff d = (-1 : ℂ) ^ d * elemSym m w d := by
      dsimp [P₂]
      change (Polynomial.lcoeff ℂ d) (∑ k ∈ Finset.range (m + 1), _) = _
      rw [map_sum, Finset.sum_eq_single d]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro b _ hbd
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hbd]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hc1, hc2] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0)) hcoeff

/-- Normalized critical-point divided difference `Q_j(w) = P(ζ_j) / ζ_j` for inverse critical
    points `w : Fin (n - 1) → ℂ`. -/
noncomputable def dualSmaleQuotient (n : ℕ) (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  ∑ m ∈ Finset.range n,
    ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) (fun k => w k / w j) m

/-- Scale invariance: `Q_j(c · w) = Q_j(w)` for every `c ≠ 0`. -/
theorem dualSmaleQuotient_scale {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1))
    {c : ℂ} (hc : c ≠ 0) :
    dualSmaleQuotient n (fun k => c * w k) j = dualSmaleQuotient n w j := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hfun : (fun k => c * w k / (c * w j)) = (fun k => w k / w j) := by
    ext k; exact mul_div_mul_left (w k) (w j) hc
  rw [hfun]

/-- Permutation equivariance: `Q_j(w ∘ σ) = Q_{σ j}(w)`. -/
theorem dualSmaleQuotient_comp_equiv {n : ℕ} (w : Fin (n - 1) → ℂ)
    (σ : Equiv.Perm (Fin (n - 1))) (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => w (σ k)) j = dualSmaleQuotient n w (σ j) := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact elemSym_comp_equiv (n - 1) (fun k => w k / w (σ j)) σ m

/-! ### Part 2: Empirical Moments & Wasserstein Distances -/

/-- Empirical first moment (mean) `m_1 = (1/m) ∑_{k=0}^{m-1} w_k`. -/
noncomputable def meanW (m : ℕ) (w : Fin m → ℂ) : ℂ :=
  (∑ k : Fin m, w k) / (m : ℂ)

/-- Empirical second moment `M_2 = (1/m) ∑_{k=0}^{m-1} ‖w_k‖^2`. -/
noncomputable def moment2 (m : ℕ) (w : Fin m → ℂ) : ℝ :=
  (∑ k : Fin m, ‖w k‖ ^ 2) / (m : ℝ)

/-- Empirical variance `V_abs = (1/m) ∑_{k=0}^{m-1} ‖w_k - meanW‖^2`. -/
noncomputable def varAbs (m : ℕ) (w : Fin m → ℂ) : ℝ :=
  (∑ k : Fin m, ‖w k - meanW m w‖ ^ 2) / (m : ℝ)

/-- Squared 2-Wasserstein distance `W_2(μ_m, δ_z)^2 = (1/m) ∑_{k=0}^{m-1} ‖w_k - z‖^2`. -/
noncomputable def w2Sq (m : ℕ) (w : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ k : Fin m, ‖w k - z‖ ^ 2) / (m : ℝ)

/-- 1-Wasserstein distance `W_1(μ_m, δ_z) = (1/m) ∑_{k=0}^{m-1} ‖w_k - z‖`. -/
noncomputable def w1Dist (m : ℕ) (w : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ k : Fin m, ‖w k - z‖) / (m : ℝ)

lemma moment2_nonneg (m : ℕ) (w : Fin m → ℂ) : 0 ≤ moment2 m w :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg m)

lemma varAbs_nonneg (m : ℕ) (w : Fin m → ℂ) : 0 ≤ varAbs m w :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg m)

lemma w2Sq_nonneg (m : ℕ) (w : Fin m → ℂ) (z : ℂ) : 0 ≤ w2Sq m w z :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg m)

lemma w1Dist_nonneg (m : ℕ) (w : Fin m → ℂ) (z : ℂ) : 0 ≤ w1Dist m w z :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg m)

lemma meanW_re (m : ℕ) (w : Fin m → ℂ) :
    (meanW m w).re = (∑ k : Fin m, (w k).re) / (m : ℝ) := by
  unfold meanW
  have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_re, Complex.re_sum]

lemma sum_sub_meanW {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) :
    ∑ k : Fin m, (w k - meanW m w) = 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : (m : ℂ) * meanW m w = ∑ k : Fin m, w k := by
    unfold meanW; field_simp [hm_ne]
  rw [hmul, sub_self]

/-! ### Part 3: Exact Parallel-Axis Identities & Unit-Disk Lower Bound -/

/-- Exact Parallel-Axis Identity around any center `z : ℂ`:
    `w2Sq m w z = varAbs m w + ‖meanW m w - z‖ ^ 2`. -/
theorem w2Sq_eq_varAbs_add_norm_sq {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) (z : ℂ) :
    w2Sq m w z = varAbs m w + ‖meanW m w - z‖ ^ 2 := by
  set μ : ℂ := meanW m w
  set δ : ℂ := μ - z
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : Fin m,
      ‖w k - z‖ ^ 2 = ‖w k - μ‖ ^ 2 + 2 * (starRingEnd ℂ δ * (w k - μ)).re + ‖δ‖ ^ 2 := by
    intro k
    have hsplit : w k - z = (w k - μ) + δ := by dsimp only [δ]; ring
    rw [hsplit]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∑ k : Fin m, (starRingEnd ℂ δ * (w k - μ)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, sum_sub_meanW hm w, mul_zero, Complex.zero_re]
  have hsum : ∑ k : Fin m, ‖w k - z‖ ^ 2 = (∑ k : Fin m, ‖w k - μ‖ ^ 2) + (m : ℝ) * ‖δ‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold w2Sq varAbs
  rw [hsum]
  field_simp [hm_ne]
  ring

/-- Exact variance-second-moment identity: `moment2 m w = varAbs m w + ‖meanW m w‖ ^ 2`. -/
theorem moment2_eq_varAbs_add_norm_meanW_sq {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) :
    moment2 m w = varAbs m w + ‖meanW m w‖ ^ 2 := by
  have h := w2Sq_eq_varAbs_add_norm_sq hm w 0
  unfold w2Sq moment2 at h ⊢
  simpa using h

/-- **Exact Unit-Disk Parallel-Axis Identity** (all `m ≥ 1`):
    `1 - ‖meanW m w‖ ^ 2 = (1 / m) * ∑ k, (1 - ‖w k‖ ^ 2) + varAbs m w`. -/
theorem parallel_axis_unit_disk {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) :
    1 - ‖meanW m w‖ ^ 2 = (1 / (m : ℝ)) * (∑ k : Fin m, (1 - ‖w k‖ ^ 2)) + varAbs m w := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 / (m : ℝ)) * (∑ k : Fin m, (1 - ‖w k‖ ^ 2)) = 1 - moment2 m w := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    unfold moment2
    field_simp [hm_ne]
    ring
  rw [h1, moment2_eq_varAbs_add_norm_meanW_sq hm w]
  ring

/-- Degree-`n` form (`n ≥ 2`) of the exact Unit-Disk Parallel-Axis Identity:
    `1 - ‖meanW (n - 1) w‖ ^ 2 = (1 / (n - 1)) * ∑ k, (1 - ‖w k‖ ^ 2) + varAbs (n - 1) w`. -/
theorem parallel_axis_unit_disk_n {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ) :
    1 - ‖meanW (n - 1) w‖ ^ 2 =
      (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), (1 - ‖w k‖ ^ 2)) + varAbs (n - 1) w :=
  parallel_axis_unit_disk (by omega) w

/-- In the closed unit disk (`∀ k, ‖w k‖ ≤ 1`), `varAbs m w ≤ 1 - ‖meanW m w‖ ^ 2`
    and `‖meanW m w‖ ≤ 1`. -/
theorem varAbs_le_one_sub_norm_meanW_sq {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) :
    varAbs m w ≤ 1 - ‖meanW m w‖ ^ 2 := by
  rw [parallel_axis_unit_disk hm w]
  have hsum_nn : 0 ≤ ∑ k : Fin m, (1 - ‖w k‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro k _
    have hsq : ‖w k‖ ^ 2 ≤ 1 := by nlinarith [hw k, norm_nonneg (w k)]
    linarith
  have hdiv_nn : 0 ≤ (1 / (m : ℝ)) * (∑ k : Fin m, (1 - ‖w k‖ ^ 2)) :=
    mul_nonneg (by positivity) hsum_nn
  linarith

lemma norm_meanW_le_one {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) :
    ‖meanW m w‖ ≤ 1 := by
  have h1 := varAbs_le_one_sub_norm_meanW_sq hm w hw
  have h2 := varAbs_nonneg m w
  nlinarith [norm_nonneg (meanW m w)]

/-- **Exact Reciprocal-Mean Lower Bound** (Theorem 4.2):
    If `∀ k, ‖w k‖ ≤ 1` and `meanW m w ≠ 0`, then
    `‖1 / meanW m w‖ - 1 ≥ (1 / 2) * varAbs m w`. -/
theorem inv_meanW_norm_sub_one_ge_half_varAbs {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) (hmean : meanW m w ≠ 0) :
    (1 / 2 : ℝ) * varAbs m w ≤ ‖(1 : ℂ) / meanW m w‖ - 1 := by
  set r : ℝ := ‖meanW m w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hmean
  have hr_le : r ≤ 1 := norm_meanW_le_one hm w hw
  have hvar : varAbs m w ≤ 1 - r ^ 2 := varAbs_le_one_sub_norm_meanW_sq hm w hw
  have hvar_nn : 0 ≤ varAbs m w := varAbs_nonneg m w
  have hmul_le : (1 / 2 : ℝ) * varAbs m w * r ≤ 1 - r := by
    have hstep1 : (1 / 2 : ℝ) * varAbs m w * r ≤ (1 / 2 : ℝ) * (1 - r ^ 2) * r := by
      nlinarith
    have hstep2 : (1 / 2 : ℝ) * (1 - r ^ 2) * r ≤ 1 - r := by
      have hid : (1 - r) - (1 / 2 : ℝ) * (1 - r ^ 2) * r =
          (1 / 2 : ℝ) * (1 - r) * (2 - r - r ^ 2) := by ring
      have hfac : 0 ≤ 2 - r - r ^ 2 := by nlinarith
      have h1mr : 0 ≤ 1 - r := by linarith
      nlinarith
    linarith
  have hdiv : (1 / 2 : ℝ) * varAbs m w ≤ (1 - r) / r := (le_div_iff₀ hr_pos).mpr hmul_le
  have hrhs : ‖(1 : ℂ) / meanW m w‖ - 1 = (1 - r) / r := by
    rw [norm_div, norm_one]
    change 1 / r - 1 = (1 - r) / r
    field_simp [ne_of_gt hr_pos]
    ring
  linarith

/-- Degree-`n` form (`n ≥ 2`) of the reciprocal-mean lower bound. -/
theorem inv_meanW_norm_sub_one_ge_half_varAbs_n {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hw : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1) (hmean : meanW (n - 1) w ≠ 0) :
    (1 / 2 : ℝ) * varAbs (n - 1) w ≤ ‖(1 : ℂ) / meanW (n - 1) w‖ - 1 :=
  inv_meanW_norm_sub_one_ge_half_varAbs (by omega) w hw hmean

/-! ### Part 4: `W_2` Moment Identities for Quantitative Stability -/

/-- Exact expansion `w2Sq m w 1 = 1 - 2 * (meanW m w).re + moment2 m w`. -/
theorem w2Sq_one_eq {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) :
    w2Sq m w 1 = 1 - 2 * (meanW m w).re + moment2 m w := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : Fin m, ‖w k - 1‖ ^ 2 = 1 - 2 * (w k).re + ‖w k‖ ^ 2 := by
    intro k
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  unfold w2Sq moment2
  rw [meanW_re]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  field_simp [hm_ne]
  ring

/-- Lower bound `(1 - Re(meanW))^2 ≤ W_2(μ_m, δ_1)^2`. -/
theorem sq_one_sub_re_meanW_le_w2Sq_one {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) :
    (1 - (meanW m w).re) ^ 2 ≤ w2Sq m w 1 := by
  rw [w2Sq_one_eq hm w, moment2_eq_varAbs_add_norm_meanW_sq hm w]
  have hre : (meanW m w).re ^ 2 ≤ ‖meanW m w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (meanW m w).im]
  have hvar := varAbs_nonneg m w
  nlinarith

/-- If `W_2(μ_m, δ_1)^2 ≤ 1 - 2 * δ` (`0 ≤ δ ≤ 1/2`), then `δ ≤ Re(meanW)` and `varAbs ≤ 1 - 2 * δ`. -/
theorem re_meanW_ge_and_varAbs_le_of_w2Sq_le {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hw2 : w2Sq m w 1 ≤ 1 - 2 * δ) :
    δ ≤ (meanW m w).re ∧ varAbs m w ≤ 1 - 2 * δ := by
  constructor
  · have hsq := sq_one_sub_re_meanW_le_w2Sq_one hm w
    have h1 : (1 - (meanW m w).re) ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith
    nlinarith
  · have hpa := w2Sq_eq_varAbs_add_norm_sq hm w 1
    nlinarith [sq_nonneg ‖meanW m w - 1‖]

end DualSmaleAsymptotic
