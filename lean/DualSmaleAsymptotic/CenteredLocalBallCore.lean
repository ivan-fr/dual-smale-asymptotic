/-
  DualSmaleAsymptotic/CenteredLocalBallCore.lean

  Core algebraic and analytic inequalities for Lemma 4.1 (Self-Contained All-n Centered
  Local Ball at ρ = 1/4, n ≥ 15):
    1. Double-Counting Elementary Symmetric Bound:
         if `∀ k, ‖d k‖ ≤ 1 / 4` and `2 ≤ r`, then
           `‖elemSym m d r‖ / (Nat.choose m r : ℝ) ≤
              (1 / 4 : ℝ) ^ (r - 2) * (∑ k : Fin m, ‖d k‖ ^ 2) / (m : ℝ)`.
    2. Centered Core Factor Bound (for `n ≥ 15`, `∑ k, d k = 0`, `∀ k, ‖d k‖ ≤ 1 / 4`):
           `‖centeredCoreFactor n d - 1‖ ≤ (16 / 39 : ℝ) * V / (n - 1)`,
         together with `‖centeredCoreFactor n d‖ ≤ 40 / 39` and
         `1 - (32 / 39 : ℝ) * (V / (n - 1)) ≤ ‖centeredCoreFactor n d‖ ^ 2`.
    3. Segment Remainder Factor Bound:
         for `s ∈ [0, 1]`, `‖dj‖ ≤ 1 / 4`, `‖dk‖ ≤ 1 / 4`,
           `‖((s : ℂ) * dj - dk * (1 + ((1 - s : ℝ) : ℂ) * dj)) / (1 + dj)‖ ≤ 2 / 3`.
    4. Final Variance-Positivity Arithmetic (for `n ≥ 15`):
           `10 * (n : ℝ) * (2 / 3 : ℝ) ^ (n - 2) < 1`,
         and hence `1 < (1 / (n - 1)) * ∑ j, ‖nQ j‖ ^ 2` (and `∃ j, 1 < ‖nQ j‖`)
         whenever `V > 0`.
-/

import DualSmaleAsymptotic.Basic
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
open Complex

namespace DualSmaleAsymptotic

/-! ### Part 1: Combinatorial Absorption & Double-Counting Elementary Symmetric Bound -/

/-- Exact binomial absorption identity `(r + 1) * choose (m + 1) (r + 1) = (m + 1) * choose m r`. -/
lemma succ_mul_choose_eq :
    ∀ (m r : ℕ), (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := by
  intro m
  induction m with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1)]
      simp
  | succ m ih =>
    intro r
    cases r with
    | zero =>
      simp [Nat.choose_one_right, Nat.choose_zero_right]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      have hpasc1 : Nat.choose (m + 2) (r + 2) =
          Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 2) :=
        Nat.choose_succ_succ (m + 1) (r + 1)
      have hpasc2 : Nat.choose (m + 1) (r + 1) =
          Nat.choose m r + Nat.choose m (r + 1) :=
        Nat.choose_succ_succ m r
      rw [hpasc1]
      calc (r + 1 + 1) * (Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 2))
          = (r + 1) * Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 1) +
              (r + 2) * Nat.choose (m + 1) (r + 2) := by ring
        _ = (m + 1) * Nat.choose m r + Nat.choose (m + 1) (r + 1) +
              (m + 1) * Nat.choose m (r + 1) := by rw [h1, h2]
        _ = (m + 1) * (Nat.choose m r + Nat.choose m (r + 1)) +
              Nat.choose (m + 1) (r + 1) := by ring
        _ = (m + 1) * Nat.choose (m + 1) (r + 1) + Nat.choose (m + 1) (r + 1) := by rw [hpasc2]
        _ = (m + 1 + 1) * Nat.choose (m + 1) (r + 1) := by ring

lemma mul_choose_eq_mul_choose_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    r * Nat.choose m r = m * Nat.choose (m - 1) (r - 1) := by
  have h := succ_mul_choose_eq (m - 1) (r - 1)
  have hm' : m - 1 + 1 = m := by omega
  have hr' : r - 1 + 1 = r := by omega
  rw [hm', hr'] at h
  exact h

lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := succ_mul_choose_eq m 1
    rw [Nat.choose_one_right] at h
    simpa using h

/-- Stage 1 (Trivial elementary symmetric bound):
    if `0 ≤ R` and `∀ k, ‖d k‖ ≤ R`, then `‖elemSym m d r‖ ≤ (choose m r) * R ^ r`. -/
lemma elemSym_norm_le_choose_mul_pow :
    ∀ (m : ℕ) (d : Fin m → ℂ) {R : ℝ}, 0 ≤ R → (∀ k : Fin m, ‖d k‖ ≤ R) → ∀ r : ℕ,
      ‖elemSym m d r‖ ≤ (Nat.choose m r : ℝ) * R ^ r := by
  intro m
  induction m with
  | zero =>
    intro d R hR _ r
    cases r with
    | zero => simp [elemSym]
    | succ r => simp [elemSym]
  | succ m ih =>
    intro d R hR hd r
    cases r with
    | zero => simp [elemSym]
    | succ r =>
      let d' : Fin m → ℂ := fun i => d i.castSucc
      have hd' : ∀ i : Fin m, ‖d' i‖ ≤ R := fun i => hd i.castSucc
      have h1 := ih d' hR hd' (r + 1)
      have h2 := ih d' hR hd' r
      have hx : ‖d (Fin.last m)‖ ≤ R := hd (Fin.last m)
      have hterm2 : ‖d (Fin.last m) * elemSym m d' r‖ ≤ (Nat.choose m r : ℝ) * R ^ (r + 1) := by
        rw [norm_mul]
        calc ‖d (Fin.last m)‖ * ‖elemSym m d' r‖
            ≤ R * ((Nat.choose m r : ℝ) * R ^ r) :=
              mul_le_mul hx h2 (norm_nonneg _) hR
          _ = (Nat.choose m r : ℝ) * R ^ (r + 1) := by rw [pow_succ]; ring
      have htri : ‖elemSym (m + 1) d (r + 1)‖ ≤
          ‖elemSym m d' (r + 1)‖ + ‖d (Fin.last m) * elemSym m d' r‖ := by
        dsimp only [elemSym, d']
        exact norm_add_le _ _
      have hpasc : (Nat.choose (m + 1) (r + 1) : ℝ) =
          (Nat.choose m r : ℝ) + (Nat.choose m (r + 1) : ℝ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [hpasc]
      linarith

/-- Stage 2 (Linear double-counting elementary symmetric bound):
    for `1 ≤ r`, `r * ‖elemSym m d r‖ ≤ choose (m - 1) (r - 1) * R ^ (r - 1) * ∑ k, ‖d k‖`. -/
lemma elemSym_norm_linear_bound :
    ∀ (m : ℕ) (d : Fin m → ℂ) {R : ℝ}, 0 ≤ R → (∀ k : Fin m, ‖d k‖ ≤ R) →
      ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) * ‖elemSym m d r‖ ≤
          (Nat.choose (m - 1) (r - 1) : ℝ) * R ^ (r - 1) * (∑ k : Fin m, ‖d k‖) := by
  intro m
  induction m with
  | zero =>
    intro d R hR _ r hr
    rw [elemSym_eq_zero_of_lt 0 d r (by omega), norm_zero, mul_zero]
    positivity
  | succ m ih =>
    intro d R hR hd r hr
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        have h01 : (0 + 1 : ℕ) = 1 := rfl
        have hs1 : (1 - 1 : ℕ) = 0 := rfl
        have hsm : m + 1 - 1 = m := by omega
        rw [h01, hs1, hsm]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one]
        rw [elemSym_one_right]
        exact norm_sum_le Finset.univ d
      | succ r =>
        -- Here degree is `r + 2 ≥ 2`.
        by_cases hm0 : m = 0
        · subst hm0
          rw [elemSym_eq_zero_of_lt 1 d (r + 2) (by omega), norm_zero, mul_zero]
          positivity
        · let d' : Fin m → ℂ := fun i => d i.castSucc
          let x : ℂ := d (Fin.last m)
          have hd' : ∀ i : Fin m, ‖d' i‖ ≤ R := fun i => hd i.castSucc
          have hx : ‖x‖ ≤ R := hd (Fin.last m)
          have hL_split : ∑ k : Fin (m + 1), ‖d k‖ = (∑ i : Fin m, ‖d' i‖) + ‖x‖ :=
            Fin.sum_univ_castSucc (fun k => ‖d k‖)
          have htri : ‖elemSym (m + 1) d (r + 2)‖ ≤
              ‖elemSym m d' (r + 2)‖ + ‖x‖ * ‖elemSym m d' (r + 1)‖ := by
            have heq : elemSym (m + 1) d (r + 2) =
                elemSym m d' (r + 2) + x * elemSym m d' (r + 1) := rfl
            rw [heq]
            calc ‖elemSym m d' (r + 2) + x * elemSym m d' (r + 1)‖
                ≤ ‖elemSym m d' (r + 2)‖ + ‖x * elemSym m d' (r + 1)‖ := norm_add_le _ _
              _ = ‖elemSym m d' (r + 2)‖ + ‖x‖ * ‖elemSym m d' (r + 1)‖ := by rw [norm_mul]
          have hih1 : ((r + 2 : ℕ) : ℝ) * ‖elemSym m d' (r + 2)‖ ≤
              (Nat.choose (m - 1) (r + 1) : ℝ) * R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖) := by
            have h := ih d' hR hd' (r + 2) (by omega)
            rwa [show r + 2 - 1 = r + 1 by omega] at h
          have hih2 : ((r + 1 : ℕ) : ℝ) * ‖elemSym m d' (r + 1)‖ ≤
              (Nat.choose (m - 1) r : ℝ) * R ^ r * (∑ i : Fin m, ‖d' i‖) := by
            have h := ih d' hR hd' (r + 1) (by omega)
            rwa [show r + 1 - 1 = r by omega] at h
          have hterm2 : ((r + 1 : ℕ) : ℝ) * (‖x‖ * ‖elemSym m d' (r + 1)‖) ≤
              (Nat.choose (m - 1) r : ℝ) * R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖) := by
            have hmul := mul_le_mul hx hih2
              (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hR
            have hl : ‖x‖ * (((r + 1 : ℕ) : ℝ) * ‖elemSym m d' (r + 1)‖) =
                ((r + 1 : ℕ) : ℝ) * (‖x‖ * ‖elemSym m d' (r + 1)‖) := by ring
            have hr_eq : R * ((Nat.choose (m - 1) r : ℝ) * R ^ r * (∑ i : Fin m, ‖d' i‖)) =
                (Nat.choose (m - 1) r : ℝ) * R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖) := by
              rw [pow_succ]; ring
            linarith
          have hterm3 : ‖x‖ * ‖elemSym m d' (r + 1)‖ ≤
              (Nat.choose m (r + 1) : ℝ) * R ^ (r + 1) * ‖x‖ := by
            have htriv := elemSym_norm_le_choose_mul_pow m d' hR hd' (r + 1)
            have hmul := mul_le_mul_of_nonneg_left htriv (norm_nonneg x)
            have hr_eq : ‖x‖ * ((Nat.choose m (r + 1) : ℝ) * R ^ (r + 1)) =
                (Nat.choose m (r + 1) : ℝ) * R ^ (r + 1) * ‖x‖ := by ring
            linarith
          have hpasc : (Nat.choose (m - 1) (r + 1) : ℝ) + (Nat.choose (m - 1) r : ℝ) =
              (Nat.choose m (r + 1) : ℝ) := by
            have hnat : Nat.choose m (r + 1) =
                Nat.choose (m - 1) r + Nat.choose (m - 1) (r + 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              exact Nat.choose_succ_succ (m - 1) r
            rw [hnat, Nat.cast_add]
            ring
          have hcast_r : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hsub_m : m + 1 - 1 = m := by omega
          have hsub_r : r + 2 - 1 = r + 1 := by omega
          rw [hsub_m, hsub_r, hL_split]
          have hmul_tri : ((r + 2 : ℕ) : ℝ) * ‖elemSym (m + 1) d (r + 2)‖ ≤
              ((r + 2 : ℕ) : ℝ) * ‖elemSym m d' (r + 2)‖ +
              ((r + 1 : ℕ) : ℝ) * (‖x‖ * ‖elemSym m d' (r + 1)‖) +
              ‖x‖ * ‖elemSym m d' (r + 1)‖ := by
            have h := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (r + 2))
            rw [mul_add] at h
            have hsplit_t : ((r + 2 : ℕ) : ℝ) * (‖x‖ * ‖elemSym m d' (r + 1)‖) =
                ((r + 1 : ℕ) : ℝ) * (‖x‖ * ‖elemSym m d' (r + 1)‖) +
                  ‖x‖ * ‖elemSym m d' (r + 1)‖ := by
              rw [hcast_r]; ring
            linarith
          have hcomb :
              (Nat.choose (m - 1) (r + 1) : ℝ) * R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖) +
              (Nat.choose (m - 1) r : ℝ) * R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖) +
              (Nat.choose m (r + 1) : ℝ) * R ^ (r + 1) * ‖x‖ =
              (Nat.choose m (r + 1) : ℝ) * R ^ (r + 1) * ((∑ i : Fin m, ‖d' i‖) + ‖x‖) := by
            linear_combination hpasc * (R ^ (r + 1) * (∑ i : Fin m, ‖d' i‖))
          linarith

/-- Helper: `2 * a * ∑ i, b i ≤ m * a ^ 2 + ∑ i, b i ^ 2`. -/
private lemma two_mul_sum_le_sq_add_sum_sq {m : ℕ} (a : ℝ) (b : Fin m → ℝ) :
    2 * a * (∑ i : Fin m, b i) ≤ (m : ℝ) * a ^ 2 + ∑ i : Fin m, b i ^ 2 := by
  rw [Finset.mul_sum]
  calc ∑ i : Fin m, 2 * a * b i
      ≤ ∑ i : Fin m, (a ^ 2 + b i ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (a - b i)]
    _ = (m : ℝ) * a ^ 2 + ∑ i : Fin m, b i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Stage 3 (Quadratic double-counting elementary symmetric bound, cleared-denominator form):
    for `2 ≤ r`, `0 ≤ R`, and `∀ k, ‖d k‖ ≤ R`,
      `r * ‖elemSym m d r‖ ≤ choose (m - 1) (r - 1) * R ^ (r - 2) * ∑ k, ‖d k‖ ^ 2`. -/
lemma elemSym_norm_quad_bound :
    ∀ (m : ℕ) (d : Fin m → ℂ) {R : ℝ}, 0 ≤ R → (∀ k : Fin m, ‖d k‖ ≤ R) →
      ∀ r : ℕ, 2 ≤ r →
        (r : ℝ) * ‖elemSym m d r‖ ≤
          (Nat.choose (m - 1) (r - 1) : ℝ) * R ^ (r - 2) * (∑ k : Fin m, ‖d k‖ ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro d R hR _ r hr
    rw [elemSym_eq_zero_of_lt 0 d r (by omega), norm_zero, mul_zero]
    positivity
  | succ m ih =>
    intro d R hR hd r hr
    by_cases hm0 : m = 0
    · subst hm0
      rw [elemSym_eq_zero_of_lt 1 d r (by omega), norm_zero, mul_zero]
      positivity
    · let d' : Fin m → ℂ := fun i => d i.castSucc
      let x : ℂ := d (Fin.last m)
      have hd' : ∀ i : Fin m, ‖d' i‖ ≤ R := fun i => hd i.castSucc
      have hx : ‖x‖ ≤ R := hd (Fin.last m)
      have hS_split : ∑ k : Fin (m + 1), ‖d k‖ ^ 2 = (∑ i : Fin m, ‖d' i‖ ^ 2) + ‖x‖ ^ 2 :=
        Fin.sum_univ_castSucc (fun k => ‖d k‖ ^ 2)
      by_cases hr2 : r = 2
      · subst hr2
        have hsub_m : m + 1 - 1 = m := by omega
        rw [hsub_m, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
          Nat.choose_one_right, pow_zero, mul_one, hS_split]
        have htri : ‖elemSym (m + 1) d 2‖ ≤
            ‖elemSym m d' 2‖ + ‖x‖ * ∑ i : Fin m, ‖d' i‖ := by
          have heq : elemSym (m + 1) d 2 = elemSym m d' 2 + x * elemSym m d' 1 := rfl
          rw [heq, elemSym_one_right]
          calc ‖elemSym m d' 2 + x * ∑ i : Fin m, d' i‖
              ≤ ‖elemSym m d' 2‖ + ‖x * ∑ i : Fin m, d' i‖ := norm_add_le _ _
            _ = ‖elemSym m d' 2‖ + ‖x‖ * ‖∑ i : Fin m, d' i‖ := by rw [norm_mul]
            _ ≤ ‖elemSym m d' 2‖ + ‖x‖ * ∑ i : Fin m, ‖d' i‖ := by
                linarith [mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ d') (norm_nonneg x)]
        have hih2 := ih d' hR hd' 2 (by omega)
        rw [show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
          Nat.choose_one_right, pow_zero, mul_one] at hih2
        have h2x := two_mul_sum_le_sq_add_sum_sq ‖x‖ (fun i : Fin m => ‖d' i‖)
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (show (m - 1) + 1 = m by omega)
        have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [hcast2] at hih2 ⊢
        have hmul : 2 * ‖elemSym (m + 1) d 2‖ ≤
            2 * ‖elemSym m d' 2‖ + 2 * ‖x‖ * ∑ i : Fin m, ‖d' i‖ := by linarith
        have hS'_comb : ((m - 1 : ℕ) : ℝ) * (∑ i : Fin m, ‖d' i‖ ^ 2) +
            (∑ i : Fin m, ‖d' i‖ ^ 2) = (m : ℝ) * (∑ i : Fin m, ‖d' i‖ ^ 2) := by
          linear_combination hm_cast * (∑ i : Fin m, ‖d' i‖ ^ 2)
        have hm_dist : (m : ℝ) * ((∑ i : Fin m, ‖d' i‖ ^ 2) + ‖x‖ ^ 2) =
            (m : ℝ) * (∑ i : Fin m, ‖d' i‖ ^ 2) + (m : ℝ) * ‖x‖ ^ 2 := by ring
        linarith
      · -- Here `r ≥ 3`, write `r = k + 1` with `k = r - 1 ≥ 2`.
        set k : ℕ := r - 1
        have hk2 : 2 ≤ k := by omega
        have hr_eq : r = k + 1 := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have htri : ‖elemSym (m + 1) d (k + 1)‖ ≤
            ‖elemSym m d' (k + 1)‖ + ‖x‖ * ‖elemSym m d' k‖ := by
          have heq : elemSym (m + 1) d (k + 1) =
              elemSym m d' (k + 1) + x * elemSym m d' k := rfl
          rw [heq]
          calc ‖elemSym m d' (k + 1) + x * elemSym m d' k‖
              ≤ ‖elemSym m d' (k + 1)‖ + ‖x * elemSym m d' k‖ := norm_add_le _ _
            _ = ‖elemSym m d' (k + 1)‖ + ‖x‖ * ‖elemSym m d' k‖ := by rw [norm_mul]
        have hih1 : ((k + 1 : ℕ) : ℝ) * ‖elemSym m d' (k + 1)‖ ≤
            (Nat.choose (m - 1) k : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2) := by
          have h := ih d' hR hd' (k + 1) (by omega)
          have hs1 : k + 1 - 1 = k := by omega
          have hs2 : k + 1 - 2 = k - 1 := by omega
          rw [hs1, hs2] at h
          exact h
        have hih2 : (k : ℝ) * ‖elemSym m d' k‖ ≤
            (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 2) * (∑ i : Fin m, ‖d' i‖ ^ 2) :=
          ih d' hR hd' k hk2
        have hlin : (k : ℝ) * ‖elemSym m d' k‖ ≤
            (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖) :=
          elemSym_norm_linear_bound m d' hR hd' k (by omega)
        have ht1 : (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym m d' (k + 1)‖) ≤
            (k : ℝ) * ((Nat.choose (m - 1) k : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hih1 (le_of_lt hk_pos)
        have ht2 : ((k : ℝ) - 1) * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) ≤
            ((k : ℝ) - 1) * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
              (∑ i : Fin m, ‖d' i‖ ^ 2)) := by
          have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have hmul_x : ‖x‖ * ((k : ℝ) * ‖elemSym m d' k‖) ≤
              R * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 2) * (∑ i : Fin m, ‖d' i‖ ^ 2)) :=
            mul_le_mul hx hih2 (mul_nonneg (le_of_lt hk_pos) (norm_nonneg _)) hR
          have hpow_k : R * R ^ (k - 2) = R ^ (k - 1) := by
            conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          have hstep : (k : ℝ) * (‖x‖ * ‖elemSym m d' k‖) ≤
              (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2) := by
            have hl : ‖x‖ * ((k : ℝ) * ‖elemSym m d' k‖) = (k : ℝ) * (‖x‖ * ‖elemSym m d' k‖) := by
              ring
            have hr_eq : R * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 2) *
                  (∑ i : Fin m, ‖d' i‖ ^ 2)) =
                (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2) := by
              calc R * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 2) * (∑ i : Fin m, ‖d' i‖ ^ 2))
                  = (Nat.choose (m - 1) (k - 1) : ℝ) * (R * R ^ (k - 2)) *
                      (∑ i : Fin m, ‖d' i‖ ^ 2) := by ring
                _ = (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                      (∑ i : Fin m, ‖d' i‖ ^ 2) := by rw [hpow_k]
            linarith
          exact mul_le_mul_of_nonneg_left hstep hk1_nn
        have ht3 : 2 * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) ≤
            (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
              ((m : ℝ) * ‖x‖ ^ 2 + ∑ i : Fin m, ‖d' i‖ ^ 2) := by
          have h1 : 2 * ‖x‖ * ((k : ℝ) * ‖elemSym m d' k‖) ≤
              2 * ‖x‖ * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                (∑ i : Fin m, ‖d' i‖)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
          have h2 := two_mul_sum_le_sq_add_sum_sq ‖x‖ (fun i : Fin m => ‖d' i‖)
          have hc_nn : 0 ≤ (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 hc_nn
          have hl1 : 2 * ‖x‖ * ((k : ℝ) * ‖elemSym m d' k‖) =
              2 * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) := by ring
          have hr1 : 2 * ‖x‖ * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                (∑ i : Fin m, ‖d' i‖)) =
              (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                (2 * ‖x‖ * ∑ i : Fin m, ‖d' i‖) := by ring
          linarith
        have hpasc : (Nat.choose (m - 1) k : ℝ) + (Nat.choose (m - 1) (k - 1) : ℝ) =
            (Nat.choose m k : ℝ) := by
          have hnat : Nat.choose m k = Nat.choose (m - 1) (k - 1) + Nat.choose (m - 1) k := by
            have h1 := Nat.choose_succ_succ (m - 1) (k - 1)
            rwa [show (m - 1).succ = m by omega, show (k - 1).succ = k by omega] at h1
          rw [hnat, Nat.cast_add]
          ring
        have habs : (m : ℝ) * (Nat.choose (m - 1) (k - 1) : ℝ) =
            (k : ℝ) * (Nat.choose m k : ℝ) := by
          exact_mod_cast (mul_choose_eq_mul_choose_pred (by omega : 1 ≤ m) (by omega : 1 ≤ k)).symm
        have hmul_tri : (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym (m + 1) d (k + 1)‖) ≤
            (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym m d' (k + 1)‖) +
            ((k : ℝ) - 1) * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) +
            2 * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) := by
          have h := mul_le_mul_of_nonneg_left htri
            (mul_nonneg (le_of_lt hk_pos) (Nat.cast_nonneg (k + 1)))
          have hl0 : (k : ℝ) * ((k + 1 : ℕ) : ℝ) * ‖elemSym (m + 1) d (k + 1)‖ =
              (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym (m + 1) d (k + 1)‖) := by ring
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          have hl : (k : ℝ) * ((k + 1 : ℕ) : ℝ) * (‖elemSym m d' (k + 1)‖ +
                ‖x‖ * ‖elemSym m d' k‖) =
              (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym m d' (k + 1)‖) +
              ((k : ℝ) - 1) * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) +
              2 * ((k : ℝ) * (‖x‖ * ‖elemSym m d' k‖)) := by
            rw [hcast]; ring
          linarith
        have htotal : (k : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖elemSym (m + 1) d (k + 1)‖) ≤
            (k : ℝ) * ((Nat.choose m k : ℝ) * R ^ (k - 1) *
              ((∑ i : Fin m, ‖d' i‖ ^ 2) + ‖x‖ ^ 2)) := by
          have hrhs_eq :
              (k : ℝ) * ((Nat.choose (m - 1) k : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2)) +
              ((k : ℝ) - 1) * ((Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                (∑ i : Fin m, ‖d' i‖ ^ 2)) +
              (Nat.choose (m - 1) (k - 1) : ℝ) * R ^ (k - 1) *
                ((m : ℝ) * ‖x‖ ^ 2 + ∑ i : Fin m, ‖d' i‖ ^ 2) =
              (k : ℝ) * ((Nat.choose m k : ℝ) * R ^ (k - 1) *
                ((∑ i : Fin m, ‖d' i‖ ^ 2) + ‖x‖ ^ 2)) := by
            linear_combination
              (k : ℝ) * R ^ (k - 1) * (∑ i : Fin m, ‖d' i‖ ^ 2) * hpasc +
              R ^ (k - 1) * ‖x‖ ^ 2 * habs
          linarith
        have hres := le_of_mul_le_mul_left htotal hk_pos
        rw [hr_eq, show m + 1 - 1 = m by omega,
          show k + 1 - 2 = k - 1 by omega, hS_split]
        exact hres

/-- **Double-Counting Elementary Symmetric Bound** (Lemma 4.1, `ρ = 1 / 4`):
    If `∀ k : Fin m, ‖d k‖ ≤ 1 / 4` and `2 ≤ r`, then
      `‖elemSym m d r‖ / (Nat.choose m r : ℝ) ≤ (1 / 4 : ℝ) ^ (r - 2) * (∑ k, ‖d k‖ ^ 2) / (m : ℝ)`. -/
theorem elemSym_norm_div_choose_le {m : ℕ} (d : Fin m → ℂ)
    (hd : ∀ k : Fin m, ‖d k‖ ≤ 1 / 4) {r : ℕ} (hr : 2 ≤ r) :
    ‖elemSym m d r‖ / (Nat.choose m r : ℝ) ≤
      (1 / 4 : ℝ) ^ (r - 2) * (∑ k : Fin m, ‖d k‖ ^ 2) / (m : ℝ) := by
  by_cases hmr : m < r
  · rw [elemSym_eq_zero_of_lt m d r hmr, norm_zero, zero_div]
    have hsum_nn : 0 ≤ ∑ k : Fin m, ‖d k‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    positivity
  · have hm_ge : r ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose m r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hm_ge)
    have hq := elemSym_norm_quad_bound m d (by norm_num : (0 : ℝ) ≤ 1 / 4) hd r hr
    have habs : (m : ℝ) * (Nat.choose (m - 1) (r - 1) : ℝ) =
        (r : ℝ) * (Nat.choose m r : ℝ) := by
      exact_mod_cast (mul_choose_eq_mul_choose_pred (by omega : 1 ≤ m) (by omega : 1 ≤ r)).symm
    have hmul : (r : ℝ) * ((m : ℝ) * ‖elemSym m d r‖) ≤
        (r : ℝ) * ((Nat.choose m r : ℝ) * ((1 / 4 : ℝ) ^ (r - 2) * ∑ k : Fin m, ‖d k‖ ^ 2)) := by
      have hm_hq := mul_le_mul_of_nonneg_left hq (le_of_lt hm_pos)
      have hl : (m : ℝ) * ((r : ℝ) * ‖elemSym m d r‖) =
          (r : ℝ) * ((m : ℝ) * ‖elemSym m d r‖) := by ring
      have hr_eq : (m : ℝ) * ((Nat.choose (m - 1) (r - 1) : ℝ) * (1 / 4 : ℝ) ^ (r - 2) *
            ∑ k : Fin m, ‖d k‖ ^ 2) =
          (r : ℝ) * ((Nat.choose m r : ℝ) * ((1 / 4 : ℝ) ^ (r - 2) * ∑ k : Fin m, ‖d k‖ ^ 2)) := by
        linear_combination ((1 / 4 : ℝ) ^ (r - 2) * ∑ k : Fin m, ‖d k‖ ^ 2) * habs
      linarith
    have hcancel := le_of_mul_le_mul_left hmul hr_pos
    rw [div_le_div_iff₀ hch_pos hm_pos]
    have hl : ‖elemSym m d r‖ * (m : ℝ) = (m : ℝ) * ‖elemSym m d r‖ := by ring
    have hr_eq : (1 / 4 : ℝ) ^ (r - 2) * (∑ k : Fin m, ‖d k‖ ^ 2) * (Nat.choose m r : ℝ) =
        (Nat.choose m r : ℝ) * ((1 / 4 : ℝ) ^ (r - 2) * ∑ k : Fin m, ‖d k‖ ^ 2) := by ring
    linarith

/-! ### Part 2: Centered Core Factor Bound (`n ≥ 15`) -/

/-- Exact Newton identity `(∑ k, d k) ^ 2 = (∑ k, d k ^ 2) + 2 * elemSym m d 2`. -/
theorem sum_sq_eq_sum_pow_two_add_two_elemSym :
    ∀ (m : ℕ) (d : Fin m → ℂ),
      (∑ k : Fin m, d k) ^ 2 = (∑ k : Fin m, d k ^ 2) + 2 * elemSym m d 2 := by
  intro m
  induction m with
  | zero =>
    intro d
    simp [elemSym]
  | succ m ih =>
    intro d
    let d' : Fin m → ℂ := fun i => d i.castSucc
    have h1 : ∑ k : Fin (m + 1), d k = (∑ i : Fin m, d' i) + d (Fin.last m) :=
      Fin.sum_univ_castSucc d
    have h2 : ∑ k : Fin (m + 1), d k ^ 2 = (∑ i : Fin m, d' i ^ 2) + d (Fin.last m) ^ 2 :=
      Fin.sum_univ_castSucc (fun k => d k ^ 2)
    have h3 : elemSym (m + 1) d 2 = elemSym m d' 2 + d (Fin.last m) * ∑ i : Fin m, d' i := by
      have heq : elemSym (m + 1) d 2 = elemSym m d' 2 + d (Fin.last m) * elemSym m d' 1 := rfl
      rw [heq, elemSym_one_right]
    rw [h1, h2, h3]
    linear_combination ih d'

/-- Centered degree-2 elementary symmetric bound:
    if `2 ≤ m` and `∑ k, d k = 0`, then
      `‖elemSym m d 2‖ / (Nat.choose m 2 : ℝ) ≤ (∑ k, ‖d k‖ ^ 2) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ))`. -/
theorem elemSym_two_centered_bound {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℂ)
    (hsum : ∑ k : Fin m, d k = 0) :
    ‖elemSym m d 2‖ / (Nat.choose m 2 : ℝ) ≤
      (∑ k : Fin m, ‖d k‖ ^ 2) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
  have hnewt := sum_sq_eq_sum_pow_two_add_two_elemSym m d
  rw [hsum, zero_pow (by norm_num : 2 ≠ 0)] at hnewt
  have he2 : (2 : ℂ) * elemSym m d 2 = -(∑ k : Fin m, d k ^ 2) := by
    linear_combination -hnewt
  have hnorm_e2 : 2 * ‖elemSym m d 2‖ ≤ ∑ k : Fin m, ‖d k‖ ^ 2 := by
    have h1 : ‖(2 : ℂ) * elemSym m d 2‖ = 2 * ‖elemSym m d 2‖ := by
      rw [norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← h1, he2, norm_neg]
    calc ‖∑ k : Fin m, d k ^ 2‖
        ≤ ∑ k : Fin m, ‖d k ^ 2‖ := norm_sum_le Finset.univ (fun k => d k ^ 2)
      _ = ∑ k : Fin m, ‖d k‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro k _; exact norm_pow (d k) 2
  have hch2 : 2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two m
  have hch_pos : (0 : ℝ) < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hch_pos (mul_pos hm_pos hm1_pos), ← hch2]
  have hmul := mul_le_mul_of_nonneg_right hnorm_e2 (le_of_lt hch_pos)
  have hl : ‖elemSym m d 2‖ * (2 * (Nat.choose m 2 : ℝ)) =
      2 * ‖elemSym m d 2‖ * (Nat.choose m 2 : ℝ) := by ring
  linarith

/-- Centered core factor `C_n(d) = 1 + ∑_{r=2}^{n-1} (-1)^r e_r(d) / choose(n-1, r)` (Lemma 4.1). -/
noncomputable def centeredCoreFactor (n : ℕ) (d : Fin (n - 1) → ℂ) : ℂ :=
  1 + ∑ r ∈ Finset.Icc 2 (n - 1),
    ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r

private lemma geom_quarter_sum_exact :
    ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ (k + 1) = (1 - (1 / 4 : ℝ) ^ M) / 3 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_quarter_sum_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 3 := by
  rw [geom_quarter_sum_exact M]
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ M := by positivity
  linarith

/-- **Centered Core Factor Bound** (Lemma 4.1, `n ≥ 15`):
    If `15 ≤ n`, `∑ k, d k = 0`, and `∀ k, ‖d k‖ ≤ 1 / 4`, then
      `‖centeredCoreFactor n d - 1‖ ≤ (16 / 39 : ℝ) * (∑ k, ‖d k‖ ^ 2) / (n - 1)`. -/
theorem centeredCoreFactor_sub_one_norm_le {n : ℕ} (hn : 15 ≤ n)
    (d : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), d k = 0)
    (hd : ∀ k : Fin (n - 1), ‖d k‖ ≤ 1 / 4) :
    ‖centeredCoreFactor n d - 1‖ ≤
      (16 / 39 : ℝ) * (∑ k : Fin (n - 1), ‖d k‖ ^ 2) / ((n - 1 : ℕ) : ℝ) := by
  set V : ℝ := ∑ k : Fin (n - 1), ‖d k‖ ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : centeredCoreFactor n d - 1 =
      ∑ r ∈ Finset.Icc 2 (n - 1),
        ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r := by
    unfold centeredCoreFactor
    ring
  rw [hsub]
  have htri : ‖∑ r ∈ Finset.Icc 2 (n - 1),
      ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r‖ ≤
      ∑ r ∈ Finset.Icc 2 (n - 1), ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) := by
    calc ‖∑ r ∈ Finset.Icc 2 (n - 1),
            ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r‖
        ≤ ∑ r ∈ Finset.Icc 2 (n - 1),
            ‖((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r‖ :=
          norm_sum_le _ _
      _ = ∑ r ∈ Finset.Icc 2 (n - 1), ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          ring
  have hsplit_set : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2_not_mem : (2 : ℕ) ∉ Finset.Icc 3 (n - 1) := by
    simp [Finset.mem_Icc]
  have hsplit : ∑ r ∈ Finset.Icc 2 (n - 1), ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) =
      ‖elemSym (n - 1) d 2‖ / (Nat.choose (n - 1) 2 : ℝ) +
      ∑ r ∈ Finset.Icc 3 (n - 1), ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) := by
    rw [hsplit_set, Finset.sum_insert h2_not_mem]
  -- Bound the `r = 2` term by `(1 / 13) * (V / (n - 1))`:
  have hr2_le : ‖elemSym (n - 1) d 2‖ / (Nat.choose (n - 1) 2 : ℝ) ≤
      (1 / 13 : ℝ) * (V / ((n - 1 : ℕ) : ℝ)) := by
    have h2 := elemSym_two_centered_bound (by omega : 2 ≤ n - 1) d hsum
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    rw [hsub2] at h2
    have h13 : (13 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 13 ≤ n - 2 by omega)
    have hden_le : 13 * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h13 (le_of_lt hm_pos)
      linarith
    have hdiv_le : V / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ≤
        V / (13 * ((n - 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hm_pos (by linarith)) (by positivity)]
      exact mul_le_mul_of_nonneg_left hden_le hV_nn
    have hrhs_eq : V / (13 * ((n - 1 : ℕ) : ℝ)) = (1 / 13 : ℝ) * (V / ((n - 1 : ℕ) : ℝ)) := by
      ring
    linarith
  -- Bound the `r ≥ 3` tail sum by `(1 / 3) * (V / (n - 1))`:
  have htail_le : ∑ r ∈ Finset.Icc 3 (n - 1),
      ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) ≤
      (1 / 3 : ℝ) * (V / ((n - 1 : ℕ) : ℝ)) := by
    have hsum_le : ∑ r ∈ Finset.Icc 3 (n - 1),
        ‖elemSym (n - 1) d r‖ / (Nat.choose (n - 1) r : ℝ) ≤
        ∑ r ∈ Finset.Icc 3 (n - 1), (1 / 4 : ℝ) ^ (r - 2) * (V / ((n - 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hbound := elemSym_norm_div_choose_le d hd (by omega : 2 ≤ r)
      have heq : (1 / 4 : ℝ) ^ (r - 2) * V / ((n - 1 : ℕ) : ℝ) =
          (1 / 4 : ℝ) ^ (r - 2) * (V / ((n - 1 : ℕ) : ℝ)) := by ring
      linarith
    rw [← Finset.sum_mul] at hsum_le
    have hreindex : ∑ r ∈ Finset.Icc 3 (n - 1), (1 / 4 : ℝ) ^ (r - 2) =
        ∑ k ∈ Finset.range (n - 3), (1 / 4 : ℝ) ^ (k + 1) := by
      symm
      refine Finset.sum_bij (fun k _ => k + 3) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ heq; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 3, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    have hgeom : ∑ r ∈ Finset.Icc 3 (n - 1), (1 / 4 : ℝ) ^ (r - 2) ≤ 1 / 3 := by
      rw [hreindex]
      exact geom_quarter_sum_le (n - 3)
    have hmul := mul_le_mul_of_nonneg_right hgeom (div_nonneg hV_nn (le_of_lt hm_pos))
    linarith
  have hrhs_eq : (1 / 13 : ℝ) * (V / ((n - 1 : ℕ) : ℝ)) + (1 / 3 : ℝ) * (V / ((n - 1 : ℕ) : ℝ)) =
      (16 / 39 : ℝ) * V / ((n - 1 : ℕ) : ℝ) := by ring
  linarith

/-- Consequent modulus bounds `‖C_n(d)‖ ≤ 40 / 39` and `1 - (32 / 39) * (V / (n - 1)) ≤ ‖C_n(d)‖ ^ 2`. -/
theorem centeredCoreFactor_norm_bounds {n : ℕ} (hn : 15 ≤ n)
    (d : Fin (n - 1) → ℂ) (hsum : ∑ k : Fin (n - 1), d k = 0)
    (hd : ∀ k : Fin (n - 1), ‖d k‖ ≤ 1 / 4) :
    ‖centeredCoreFactor n d‖ ≤ 40 / 39 ∧
    1 - (32 / 39 : ℝ) * ((∑ k : Fin (n - 1), ‖d k‖ ^ 2) / ((n - 1 : ℕ) : ℝ)) ≤
      ‖centeredCoreFactor n d‖ ^ 2 := by
  set V : ℝ := ∑ k : Fin (n - 1), ‖d k‖ ^ 2
  set v : ℝ := V / ((n - 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_le : V ≤ ((n - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) := by
    calc V = ∑ k : Fin (n - 1), ‖d k‖ ^ 2 := rfl
      _ ≤ ∑ _k : Fin (n - 1), (1 / 16 : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          calc ‖d k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd k) 2
            _ = 1 / 16 := by norm_num
      _ = ((n - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv_le : v ≤ 1 / 16 := by
    dsimp only [v]
    rw [div_le_iff₀ hm_pos]
    linarith
  have hC1 : ‖centeredCoreFactor n d - 1‖ ≤ (16 / 39 : ℝ) * v := by
    have h := centeredCoreFactor_sub_one_norm_le hn d hsum hd
    dsimp only [v, V]
    rwa [mul_div_assoc] at h
  constructor
  · have htri : ‖centeredCoreFactor n d‖ ≤ 1 + ‖centeredCoreFactor n d - 1‖ := by
      calc ‖centeredCoreFactor n d‖
          = ‖(1 : ℂ) + (centeredCoreFactor n d - 1)‖ := by rw [add_sub_cancel]
        _ ≤ ‖(1 : ℂ)‖ + ‖centeredCoreFactor n d - 1‖ := norm_add_le _ _
        _ = 1 + ‖centeredCoreFactor n d - 1‖ := by rw [norm_one]
    linarith
  · have htri_lo : 1 - ‖centeredCoreFactor n d - 1‖ ≤ ‖centeredCoreFactor n d‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖centeredCoreFactor n d‖ + ‖1 - centeredCoreFactor n d‖ := by
        calc ‖(1 : ℂ)‖
            = ‖centeredCoreFactor n d + (1 - centeredCoreFactor n d)‖ := by rw [add_sub_cancel]
          _ ≤ ‖centeredCoreFactor n d‖ + ‖1 - centeredCoreFactor n d‖ := norm_add_le _ _
      rw [norm_one, norm_sub_rev] at h1
      linarith
    have hlo : 1 - (16 / 39 : ℝ) * v ≤ ‖centeredCoreFactor n d‖ := by linarith
    have hlo_nn : 0 ≤ 1 - (16 / 39 : ℝ) * v := by linarith
    have hsq := pow_le_pow_left₀ hlo_nn hlo 2
    have hexp : (1 - (16 / 39 : ℝ) * v) ^ 2 =
        1 - (32 / 39 : ℝ) * v + ((16 / 39 : ℝ) * v) ^ 2 := by ring
    have hnn : 0 ≤ ((16 / 39 : ℝ) * v) ^ 2 := sq_nonneg _
    linarith

/-! ### Part 3: Segment Remainder Factor Bound -/

/-- **Segment Remainder Factor Bound** (Lemma 4.1):
    For `s ∈ [0, 1]`, `‖dj‖ ≤ 1 / 4`, and `‖dk‖ ≤ 1 / 4`,
      `‖((s : ℂ) * dj - dk * (1 + ((1 - s : ℝ) : ℂ) * dj)) / (1 + dj)‖ ≤ 2 / 3`. -/
theorem segment_remainder_factor_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {dj dk : ℂ} (hdj : ‖dj‖ ≤ 1 / 4) (hdk : ‖dk‖ ≤ 1 / 4) :
    ‖((s : ℂ) * dj - dk * (1 + ((1 - s : ℝ) : ℂ) * dj)) / (1 + dj)‖ ≤ 2 / 3 := by
  have hden_ge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + dj‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + dj‖ + ‖-dj‖ := by
      calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) + dj) + (-dj)‖ := by rw [add_neg_cancel_right]
        _ ≤ ‖(1 : ℂ) + dj‖ + ‖-dj‖ := norm_add_le _ _
    rw [norm_one, norm_neg] at h1
    linarith
  have hden_pos : 0 < ‖(1 : ℂ) + dj‖ := by linarith
  have h1ms_nn : 0 ≤ 1 - s := by linarith
  have hterm1 : ‖(s : ℂ) * dj‖ ≤ (1 / 4 : ℝ) * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have := mul_le_mul_of_nonneg_left hdj hs0
    linarith
  have hinner : ‖(1 : ℂ) + ((1 - s : ℝ) : ℂ) * dj‖ ≤ 1 + (1 / 4 : ℝ) * (1 - s) := by
    calc ‖(1 : ℂ) + ((1 - s : ℝ) : ℂ) * dj‖
        ≤ ‖(1 : ℂ)‖ + ‖((1 - s : ℝ) : ℂ) * dj‖ := norm_add_le _ _
      _ = 1 + (1 - s) * ‖dj‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1ms_nn]
      _ ≤ 1 + (1 / 4 : ℝ) * (1 - s) := by
          have := mul_le_mul_of_nonneg_left hdj h1ms_nn
          linarith
  have hterm2 : ‖dk * (1 + ((1 - s : ℝ) : ℂ) * dj)‖ ≤
      (1 / 4 : ℝ) * (1 + (1 / 4 : ℝ) * (1 - s)) := by
    rw [norm_mul]
    exact mul_le_mul hdk hinner (norm_nonneg _) (by norm_num)
  have hnum : ‖(s : ℂ) * dj - dk * (1 + ((1 - s : ℝ) : ℂ) * dj)‖ ≤ 1 / 2 := by
    have htri := norm_sub_le ((s : ℂ) * dj) (dk * (1 + ((1 - s : ℝ) : ℂ) * dj))
    linarith
  rw [norm_div, div_le_iff₀ hden_pos]
  linarith

/-! ### Part 4: Final Variance-Positivity Arithmetic (`n ≥ 15`) -/

/-- For every `n ≥ 15`, `10 * (n : ℝ) * (2 / 3 : ℝ) ^ (n - 2) < 1`. -/
theorem ten_mul_n_mul_two_thirds_pow_lt_one {n : ℕ} (hn : 15 ≤ n) :
    10 * (n : ℝ) * (2 / 3 : ℝ) ^ (n - 2) < 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 14
    · subst hk
      norm_num
    · have hk15 : 15 ≤ k := by omega
      have hih := ih hk15
      have hk_ge : (15 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk15
      have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
      have hpow_nn : 0 ≤ 10 * (2 / 3 : ℝ) ^ (k - 2) := by positivity
      have hstep : 10 * ((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (k + 1 - 2) ≤
          10 * (k : ℝ) * (2 / 3 : ℝ) ^ (k - 2) := by
        rw [hsub, pow_succ, Nat.cast_add, Nat.cast_one]
        have hlin : ((k : ℝ) + 1) * (2 / 3 : ℝ) ≤ (k : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlin hpow_nn
        have hl : 10 * ((k : ℝ) + 1) * ((2 / 3 : ℝ) ^ (k - 2) * (2 / 3 : ℝ)) =
            10 * (2 / 3 : ℝ) ^ (k - 2) * (((k : ℝ) + 1) * (2 / 3 : ℝ)) := by ring
        have hr : 10 * (k : ℝ) * (2 / 3 : ℝ) ^ (k - 2) =
            10 * (2 / 3 : ℝ) ^ (k - 2) * (k : ℝ) := by ring
        linarith
      linarith

private lemma norm_sub_sq_ge (a b : ℂ) : ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ ≤ ‖a - b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
  have h1 : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by linarith
  by_cases hsign : 0 ≤ ‖a‖ - ‖b‖
  · have hsq : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 := pow_le_pow_left₀ hsign h1 2
    nlinarith [sq_nonneg ‖b‖]
  · have hneg : ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ ≤ 0 := by
      nlinarith [norm_nonneg a, norm_nonneg b]
    linarith [sq_nonneg ‖a - b‖]

/-- **Final Variance-Positivity Inequality of Lemma 4.1 (`n ≥ 15`)**:
    Under the centered ball hypotheses `∑ d_k = 0`, `‖d_k‖ ≤ 1 / 4`, `V = ∑ ‖d_k‖^2 > 0`,
    and the decomposition `nQ j = (1 + d j) * centeredCoreFactor n d - Δ j` with
    `‖Δ j‖ ≤ (n / 2) * (2 / 3) ^ (n - 2) * ‖d j‖ ^ 2`, we have
      `1 < (1 / (n - 1)) * ∑ j, ‖nQ j‖ ^ 2`
    and hence `∃ j, 1 < ‖nQ j‖`. -/
theorem centered_local_ball_mean_sq_gt_one {n : ℕ} (hn : 15 ≤ n)
    (d nQ Δ : Fin (n - 1) → ℂ)
    (hsum : ∑ k : Fin (n - 1), d k = 0)
    (hd : ∀ k : Fin (n - 1), ‖d k‖ ≤ 1 / 4)
    (hV_pos : 0 < ∑ k : Fin (n - 1), ‖d k‖ ^ 2)
    (hdecomp : ∀ j : Fin (n - 1), nQ j = (1 + d j) * centeredCoreFactor n d - Δ j)
    (hΔ : ∀ j : Fin (n - 1), ‖Δ j‖ ≤ ((n : ℝ) / 2) * (2 / 3 : ℝ) ^ (n - 2) * ‖d j‖ ^ 2) :
    1 < (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 ∧
    ∃ j : Fin (n - 1), 1 < ‖nQ j‖ := by
  set V : ℝ := ∑ k : Fin (n - 1), ‖d k‖ ^ 2
  set v : ℝ := V / ((n - 1 : ℕ) : ℝ)
  set C : ℂ := centeredCoreFactor n d
  set α : ℝ := (n : ℝ) * (2 / 3 : ℝ) ^ (n - 2)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hv_pos : 0 < v := div_pos hV_pos hm_pos
  have hv_le : v ≤ 1 / 16 := by
    have hV_le : V ≤ ((n - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) := by
      calc V = ∑ k : Fin (n - 1), ‖d k‖ ^ 2 := rfl
        _ ≤ ∑ _k : Fin (n - 1), (1 / 16 : ℝ) := by
            apply Finset.sum_le_sum
            intro k _
            calc ‖d k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd k) 2
              _ = 1 / 16 := by norm_num
        _ = ((n - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [v]
    rw [div_le_iff₀ hm_pos]
    linarith
  have hC_bounds := centeredCoreFactor_norm_bounds hn d hsum hd
  have hC_ub : ‖C‖ ≤ 40 / 39 := hC_bounds.1
  have hC_sq_lb : 1 - (32 / 39 : ℝ) * v ≤ ‖C‖ ^ 2 := hC_bounds.2
  have hα_lt : 10 * α < 1 := by
    dsimp only [α]
    rw [← mul_assoc]
    exact ten_mul_n_mul_two_thirds_pow_lt_one hn
  -- Exact sum `∑ j, ‖1 + d j‖ ^ 2 = (n - 1) + V`:
  have hsum_1d : ∑ j : Fin (n - 1), ‖(1 : ℂ) + d j‖ ^ 2 = ((n - 1 : ℕ) : ℝ) + V := by
    have hterm : ∀ j : Fin (n - 1), ‖(1 : ℂ) + d j‖ ^ 2 = 1 + 2 * (d j).re + ‖d j‖ ^ 2 := by
      intro j
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_add]
      ring
    have hre_zero : ∑ j : Fin (n - 1), (d j).re = 0 := by
      rw [← Complex.re_sum, hsum, Complex.zero_re]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre_zero, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Pointwise lower bound on `‖nQ j‖ ^ 2`:
  have hpt : ∀ j : Fin (n - 1),
      ‖(1 : ℂ) + d j‖ ^ 2 * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * ‖d j‖ ^ 2 ≤ ‖nQ j‖ ^ 2 := by
    intro j
    rw [hdecomp j]
    have hsq := norm_sub_sq_ge ((1 + d j) * C) (Δ j)
    have h1dj_ub : ‖(1 : ℂ) + d j‖ ≤ 5 / 4 := by
      calc ‖(1 : ℂ) + d j‖ ≤ ‖(1 : ℂ)‖ + ‖d j‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith [hd j]
    have ha_ub : ‖(1 + d j) * C‖ ≤ 50 / 39 := by
      rw [norm_mul]
      calc ‖(1 : ℂ) + d j‖ * ‖C‖ ≤ (5 / 4 : ℝ) * (40 / 39 : ℝ) :=
            mul_le_mul h1dj_ub hC_ub (norm_nonneg C) (by norm_num)
        _ = 50 / 39 := by norm_num
    have h2ab : 2 * ‖(1 + d j) * C‖ * ‖Δ j‖ ≤ (50 / 39 : ℝ) * α * ‖d j‖ ^ 2 := by
      have h1 : 2 * ‖(1 + d j) * C‖ ≤ 100 / 39 := by linarith
      have hΔj : ‖Δ j‖ ≤ (α / 2) * ‖d j‖ ^ 2 := by
        have h := hΔ j
        have heq : ((n : ℝ) / 2) * (2 / 3 : ℝ) ^ (n - 2) * ‖d j‖ ^ 2 = (α / 2) * ‖d j‖ ^ 2 := by
          dsimp only [α]; ring
        linarith
      calc 2 * ‖(1 + d j) * C‖ * ‖Δ j‖
          ≤ (100 / 39 : ℝ) * ((α / 2) * ‖d j‖ ^ 2) :=
            mul_le_mul h1 hΔj (norm_nonneg (Δ j)) (by norm_num)
        _ = (50 / 39 : ℝ) * α * ‖d j‖ ^ 2 := by ring
    have ha_sq : ‖(1 + d j) * C‖ ^ 2 = ‖(1 : ℂ) + d j‖ ^ 2 * ‖C‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    linarith
  -- Sum over `j` and average by `1 / (n - 1)`:
  have hsum_lb : (((n - 1 : ℕ) : ℝ) + V) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * V ≤
      ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpt j)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_1d] at h1
    exact h1
  have havg_lb : (1 + v) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * v ≤
      (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ))
    have hlhs : (1 / ((n - 1 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ) + V) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * V) =
        (1 + v) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * v := by
      dsimp only [v]
      have h1 : (1 / ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) + V) = 1 + V / ((n - 1 : ℕ) : ℝ) := by
        rw [mul_add, one_div, inv_mul_cancel₀ hm_ne, ← one_div]
        ring
      calc (1 / ((n - 1 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ) + V) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * V)
          = ((1 / ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) + V)) * ‖C‖ ^ 2 -
              (50 / 39 : ℝ) * α * ((1 / ((n - 1 : ℕ) : ℝ)) * V) := by ring
        _ = (1 + V / ((n - 1 : ℕ) : ℝ)) * ‖C‖ ^ 2 - (50 / 39 : ℝ) * α * (V / ((n - 1 : ℕ) : ℝ)) := by
              rw [h1]; ring
    linarith
  have hC_step : (1 + v) * (1 - (32 / 39 : ℝ) * v) ≤ (1 + v) * ‖C‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hC_sq_lb (by linarith)
  have hquad_lb : 1 + (5 / 39 : ℝ) * (1 - 10 * α) * v ≤
      (1 + v) * (1 - (32 / 39 : ℝ) * v) - (50 / 39 : ℝ) * α * v := by
    have hcoeff : (5 / 39 : ℝ) ≤ (7 / 39 : ℝ) - (32 / 39 : ℝ) * v := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hv_pos)
    have hid : (1 + v) * (1 - (32 / 39 : ℝ) * v) - (50 / 39 : ℝ) * α * v =
        1 + ((7 / 39 : ℝ) - (32 / 39 : ℝ) * v) * v - (50 / 39 : ℝ) * α * v := by ring
    have hid2 : 1 + (5 / 39 : ℝ) * (1 - 10 * α) * v =
        1 + (5 / 39 : ℝ) * v - (50 / 39 : ℝ) * α * v := by ring
    linarith
  have hstrict : 0 < (5 / 39 : ℝ) * (1 - 10 * α) * v := by
    have h1m : 0 < 1 - 10 * α := by linarith
    exact mul_pos (mul_pos (by norm_num) h1m) hv_pos
  have hmean_gt : 1 < (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 := by
    linarith
  refine ⟨hmean_gt, ?_⟩
  by_contra hno
  have hall : ∀ j : Fin (n - 1), ‖nQ j‖ ≤ 1 := by
    intro j
    by_contra hgt
    exact hno ⟨j, lt_of_not_ge hgt⟩
  have hsum_le : ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    calc ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2
        ≤ ∑ _j : Fin (n - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          calc ‖nQ j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hall j) 2
            _ = 1 := by norm_num
      _ = ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have havg_le : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ j : Fin (n - 1), ‖nQ j‖ ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ))
    have h1 : (1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [one_div, inv_mul_cancel₀ hm_ne]
    linarith
  linarith

end DualSmaleAsymptotic
