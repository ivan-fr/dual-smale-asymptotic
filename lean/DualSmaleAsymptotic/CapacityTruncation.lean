/-
  DualSmaleAsymptotic/CapacityTruncation.lean

  Core finite-`n` algebraic truncation and elimination lemmas for Section 3 (Lock 3,
  Main Theorem 1.4 — Explicit Finite-`n` Zero-Mean Capacity Lower Bound):
    1. Exact Built-In Truncation Inequality (eq. (6)):
         `∏ k, (‖w k‖ * L) ≥ (max (δ * L) 1) ^ K ≥ (δ * L) ^ K`,
       valid unconditionally regardless of whether `δ * L ≥ 1` or `δ * L < 1`,
       with zero finite-logarithmic-energy hypothesis.
    2. Exact Algebraic Elimination of `L` from the Lemniscate Capacity Inequality
       `(L / (n * R)) * ∏ k, (‖w k‖ * L) ≤ 4 ^ n` and `n * R ≤ M * L`:
         `M ^ (K + 1) ≥ 4 ^ (-n) * (δ * n * R) ^ K`
       and its `(K + 1)`-th root form
         `M ≥ 4 ^ (-n / (K + 1)) * (δ * n * R) ^ (K / (K + 1))`.
    3. Direct substitution of the Principal Univalence Lower Bound (Lemma 3.2)
       yielding eq. (3) of Main Theorem 1.4.
-/

import DualSmaleAsymptotic.Basic

open scoped BigOperators
open Complex

namespace DualSmaleAsymptotic

/-! ### Part 1: Built-In Truncation Inequality -/

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx1 : 1 ≤ f x := hf x (Finset.mem_insert_self x t)
    have ht1 : 1 ≤ ∏ i ∈ t, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Dropping factors `≥ 1` from a finite product cannot increase it. -/
lemma prod_le_prod_of_subset_of_one_le {ι : Type*} {t s : Finset ι} (hts : t ⊆ s)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff hts]
  have h1 : 1 ≤ ∏ i ∈ s \ t, f i :=
    one_le_prod_of_one_le (s \ t) f (fun i hi => hf i (Finset.sdiff_subset hi))
  have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
    Finset.prod_nonneg (fun i hi => by linarith [hf i (hts hi)])
  nlinarith

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ k ∈ s, 0 ≤ f k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hfs : 0 ≤ ∏ k ∈ s, f k :=
      Finset.prod_nonneg (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hih : ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k :=
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
         (fun k hk => hfg k (Finset.mem_insert_of_mem hk))
    exact mul_le_mul hfga hih hfs hga

/-- **Built-In Truncation via `max (δ * L) 1`**:
    If `∀ k, 1 ≤ ‖w k‖ * L` and `S = {k | δ ≤ ‖w k‖}`, then
      `(max (δ * L) 1) ^ S.card ≤ ∏ k ∈ S, (‖w k‖ * L) ≤ ∏ k, (‖w k‖ * L)`. -/
theorem built_in_truncation_max {m : ℕ} (w : Fin m → ℂ) {L δ : ℝ}
    (hL : 0 ≤ L) (hL_ge : ∀ k : Fin m, 1 ≤ ‖w k‖ * L) :
    let S : Finset (Fin m) := Finset.univ.filter (fun k => δ ≤ ‖w k‖)
    (max (δ * L) 1) ^ S.card ≤ ∏ k ∈ S, (‖w k‖ * L) ∧
    ∏ k ∈ S, (‖w k‖ * L) ≤ ∏ k : Fin m, (‖w k‖ * L) := by
  intro S
  constructor
  · have hconst : (max (δ * L) 1) ^ S.card = ∏ _k ∈ S, max (δ * L) 1 := by
      rw [Finset.prod_const]
    rw [hconst]
    exact prod_le_prod_real S (fun _ => max (δ * L) 1) (fun k => ‖w k‖ * L)
      (fun _ _ => le_trans zero_le_one (le_max_right _ _))
      (fun k hk => max_le (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hk).2 hL) (hL_ge k))
  · exact prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun k => ‖w k‖ * L) (fun k _ => hL_ge k)

/-- **Exact Built-In Truncation Inequality** (eq. (6), handling both `δ * L ≥ 1` and `δ * L < 1`):
    If `0 ≤ δ`, `0 ≤ L`, `∀ k, 1 ≤ ‖w k‖ * L`, and `K = #{k | δ ≤ ‖w k‖}`, then
      `(δ * L) ^ K ≤ ∏ k, (‖w k‖ * L)`. -/
theorem built_in_truncation {m : ℕ} (w : Fin m → ℂ) {L δ : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hL_ge : ∀ k : Fin m, 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin m => δ ≤ ‖w k‖)).card = K) :
    (δ * L) ^ K ≤ ∏ k : Fin m, (‖w k‖ * L) := by
  have hmax := built_in_truncation_max w (δ := δ) hL hL_ge
  dsimp only at hmax
  rw [hK] at hmax
  have hpow : (δ * L) ^ K ≤ (max (δ * L) 1) ^ K :=
    pow_le_pow_left₀ (mul_nonneg hδ hL) (le_max_left (δ * L) 1) K
  linarith [hmax.1, hmax.2]

/-- Explicit case-split form showing both regimes `1 ≤ δ * L` and `δ * L < 1`. -/
theorem built_in_truncation_cases {m : ℕ} (w : Fin m → ℂ) {L δ : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hL_ge : ∀ k : Fin m, 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin m => δ ≤ ‖w k‖)).card = K) :
    (1 ≤ δ * L → (δ * L) ^ K ≤ ∏ k : Fin m, (‖w k‖ * L)) ∧
    (δ * L < 1 → (δ * L) ^ K ≤ 1 ∧ 1 ≤ ∏ k : Fin m, (‖w k‖ * L)) := by
  refine ⟨fun _ => built_in_truncation w hδ hL hL_ge hK, fun hlt => ?_⟩
  constructor
  · calc (δ * L) ^ K ≤ (1 : ℝ) ^ K := pow_le_pow_left₀ (mul_nonneg hδ hL) (le_of_lt hlt) K
      _ = 1 := one_pow K
  · exact one_le_prod_of_one_le Finset.univ (fun k => ‖w k‖ * L) (fun k _ => hL_ge k)

/-! ### Part 2: Algebraic Elimination Yielding `M ^ (K + 1) ≥ 4 ^ (-n) * (δ * n * R) ^ K` -/

/-- **Algebraic Elimination of `L`** (polynomial power form, proof of Main Theorem 1.4):
    From `(L / (n * R)) * ∏ k, (‖w k‖ * L) ≤ 4 ^ n` and `n * R ≤ M * L`, together with
    `∀ k, 1 ≤ ‖w k‖ * L` and `K = #{k | δ ≤ ‖w k‖}`, deduce
      `4 ^ (-(n : ℤ)) * (δ * n * R) ^ K ≤ M ^ (K + 1)`. -/
theorem capacity_elimination_pow {n K : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {L R M δ : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R) (hM_pos : 0 < M) (hδ_nn : 0 ≤ δ)
    (hL_ge : ∀ k : Fin (n - 1), 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖w k‖)).card = K)
    (hcap : (L / ((n : ℝ) * R)) * ∏ k : Fin (n - 1), (‖w k‖ * L) ≤ (4 : ℝ) ^ n)
    (hRmax : (n : ℝ) * R ≤ M * L) :
    (4 : ℝ) ^ (-(n : ℤ)) * (δ * (n : ℝ) * R) ^ K ≤ M ^ (K + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR_pos : 0 < (n : ℝ) * R := mul_pos hn_pos hR_pos
  have htrunc : (δ * L) ^ K ≤ ∏ k : Fin (n - 1), (‖w k‖ * L) :=
    built_in_truncation w hδ_nn (le_of_lt hL_pos) hL_ge hK
  -- Step 1: Substitute truncation into capacity bound -> `δ^K * L^(K+1) ≤ 4^n * (n * R)`:
  have hstep1 : (L / ((n : ℝ) * R)) * (δ * L) ^ K ≤ (4 : ℝ) ^ n :=
    le_trans (mul_le_mul_of_nonneg_left htrunc (div_nonneg (le_of_lt hL_pos) (le_of_lt hnR_pos))) hcap
  have hstep2 : δ ^ K * L ^ (K + 1) ≤ (4 : ℝ) ^ n * ((n : ℝ) * R) := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hnR_pos)
    have hlhs : (L / ((n : ℝ) * R)) * (δ * L) ^ K * ((n : ℝ) * R) = δ ^ K * L ^ (K + 1) := by
      rw [mul_pow, pow_succ']
      field_simp [ne_of_gt hnR_pos]
    linarith
  -- Step 2: Multiply by `M ^ (K + 1)` and insert `(n * R) ^ (K + 1) ≤ (M * L) ^ (K + 1)`:
  have hstep3 : δ ^ K * (M * L) ^ (K + 1) ≤ (4 : ℝ) ^ n * ((n : ℝ) * R) * M ^ (K + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hstep2 (pow_nonneg (le_of_lt hM_pos) (K + 1))
    have hlhs : δ ^ K * L ^ (K + 1) * M ^ (K + 1) = δ ^ K * (M * L) ^ (K + 1) := by
      rw [mul_pow]; ring
    linarith
  have hstep4 : δ ^ K * ((n : ℝ) * R) ^ (K + 1) ≤ (4 : ℝ) ^ n * ((n : ℝ) * R) * M ^ (K + 1) := by
    have hpow := pow_le_pow_left₀ (le_of_lt hnR_pos) hRmax (K + 1)
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hδ_nn K)
    linarith
  -- Step 3: Cancel one positive factor `n * R > 0`:
  have hstep5 : (δ * (n : ℝ) * R) ^ K ≤ (4 : ℝ) ^ n * M ^ (K + 1) := by
    have hlhs : δ ^ K * ((n : ℝ) * R) ^ (K + 1) = ((n : ℝ) * R) * (δ * (n : ℝ) * R) ^ K := by
      rw [pow_succ', mul_assoc, mul_pow]; ring
    have hrhs : (4 : ℝ) ^ n * ((n : ℝ) * R) * M ^ (K + 1) =
        ((n : ℝ) * R) * ((4 : ℝ) ^ n * M ^ (K + 1)) := by ring
    rw [hlhs, hrhs] at hstep4
    exact le_of_mul_le_mul_left hstep4 hnR_pos
  -- Step 4: Divide by `4 ^ n > 0`:
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  rw [zpow_neg, zpow_natCast]
  calc ((4 : ℝ) ^ n)⁻¹ * (δ * (n : ℝ) * R) ^ K
      ≤ ((4 : ℝ) ^ n)⁻¹ * ((4 : ℝ) ^ n * M ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left hstep5 (inv_nonneg.mpr (le_of_lt h4n_pos))
    _ = M ^ (K + 1) := by field_simp [ne_of_gt h4n_pos]

/-- **Algebraic Elimination of `L` (Fractional-Power Form, Main Theorem 1.4)**:
    Taking the `(K + 1)`-th root of `capacity_elimination_pow` yields
      `4 ^ (-(n : ℝ) / (K + 1)) * (δ * n * R) ^ (K / (K + 1)) ≤ M`. -/
theorem capacity_elimination_rpow {n K : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {L R M δ : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R) (hM_pos : 0 < M) (hδ_nn : 0 ≤ δ)
    (hL_ge : ∀ k : Fin (n - 1), 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖w k‖)).card = K)
    (hcap : (L / ((n : ℝ) * R)) * ∏ k : Fin (n - 1), (‖w k‖ * L) ≤ (4 : ℝ) ^ n)
    (hRmax : (n : ℝ) * R ≤ M * L) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      (δ * (n : ℝ) * R) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ M := by
  have hpow := capacity_elimination_pow hn w hL_pos hR_pos hM_pos hδ_nn hL_ge hK hcap hRmax
  rw [zpow_neg, zpow_natCast] at hpow
  set p : ℝ := 1 / ((K + 1 : ℕ) : ℝ)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hK1_ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hK1_pos
  have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
  have hlhs_nn : 0 ≤ ((4 : ℝ) ^ n)⁻¹ * (δ * (n : ℝ) * R) ^ K := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  have hrpow := Real.rpow_le_rpow hlhs_nn hpow hp_nn
  have hrhs_eq : (M ^ (K + 1)) ^ p = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos)]
    dsimp only [p]
    have hmul : ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) = 1 := by field_simp [hK1_ne]
    rw [hmul, Real.rpow_one]
  have h4_eq : (((4 : ℝ) ^ n)⁻¹) ^ p = (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    dsimp only [p]
    congr 1; ring
  have hbase_nn : 0 ≤ δ * (n : ℝ) * R := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  have hnum_eq : ((δ * (n : ℝ) * R) ^ K) ^ p = (δ * (n : ℝ) * R) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    dsimp only [p]
    congr 1; ring
  rw [Real.mul_rpow (by positivity) (pow_nonneg hbase_nn K), h4_eq, hnum_eq, hrhs_eq] at hrpow
  exact hrpow

/-- Direct substitution of the univalence lower bound `((n - 1) : ℝ) * R ≥ (1 / 10) * B`
    into `capacity_elimination_rpow` (eq. (3) of Main Theorem 1.4). -/
theorem capacity_elimination_univalence_bound {n K : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {L R M δ B : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R) (hM_pos : 0 < M)
    (hδ_nn : 0 ≤ δ) (hB_nn : 0 ≤ B)
    (hL_ge : ∀ k : Fin (n - 1), 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖w k‖)).card = K)
    (hcap : (L / ((n : ℝ) * R)) * ∏ k : Fin (n - 1), (‖w k‖ * L) ≤ (4 : ℝ) ^ n)
    (hRmax : (n : ℝ) * R ≤ M * L)
    (huniv : (1 / 10 : ℝ) * B ≤ ((n - 1 : ℕ) : ℝ) * R) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      (δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ)) * B) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ M := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_lb : B / (10 * ((n - 1 : ℕ) : ℝ)) ≤ R := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 * ((n - 1 : ℕ) : ℝ))]
    linarith
  have hbase_le : δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ)) * B ≤ δ * (n : ℝ) * R := by
    have hmul := mul_le_mul_of_nonneg_left hR_lb (mul_nonneg hδ_nn (Nat.cast_nonneg n))
    have hlhs : δ * (n : ℝ) * (B / (10 * ((n - 1 : ℕ) : ℝ))) =
        δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ)) * B := by ring
    linarith
  have hbase_nn : 0 ≤ δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ)) * B := by positivity
  have hexp_nn : 0 ≤ (K : ℝ) / ((K + 1 : ℕ) : ℝ) := by positivity
  have hmono := Real.rpow_le_rpow hbase_nn hbase_le hexp_nn
  have h4_nn : 0 ≤ (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  have helim := capacity_elimination_rpow hn w hL_pos hR_pos hM_pos hδ_nn hL_ge hK hcap hRmax
  exact le_trans (mul_le_mul_of_nonneg_left hmono h4_nn) helim

end DualSmaleAsymptotic
