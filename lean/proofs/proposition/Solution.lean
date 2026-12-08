-- trureturing-ref: 2c59c13aa5f9f7bccf16b802de9a1d3fc22cc71f
import Target
import D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)
open D5.S1.Recurrence.Residue.IterateProductFourFiveEighthModEight (generatingSeries)
open private coeff_eq_of_dvd iterate_constant product_contract from
  D5.S1.Recurrence.Invariants.ThreeFourIterateProductModSix
open private iterate_normal iterate_top from
  D5.S1.Recurrence.Parity.DiagonalIterateEven

private theorem a396798_iterate_eq (A : PowerSeries ℤ) (k : ℕ) :
    oeisA396798OriginalIterate A k = iterate A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (oeisA396798OriginalIterate A k).subst A = (iterate A k).subst A
    rw [ih]

/-- The stabilized series satisfies the defining equation, by agreement in every degree.
The stabilization argument adapts the one inside TrureTuring's eighth-iterate result
at the pinned revision. That code is licensed under Apache 2.0. -/
private theorem a396798_source :
    constantCoeff generatingSeries = 0 ∧
      generatingSeries = X + iterate generatingSeries 4 * iterate generatingSeries 5 := by
  let step (f : PowerSeries ℤ) := X + iterate f 4 * iterate f 5
  let approx (d : ℕ) := step^[d] 0
  have approx_succ (d : ℕ) : approx (d + 1) = step (approx d) :=
    Function.iterate_succ_apply' step d 0
  have approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
    induction d with
    | zero => simp [approx]
    | succ d ih =>
      rw [approx_succ]
      simp [step, iterate_constant _ ih]
  have approx_stable {d e : ℕ} (hle : d ≤ e) :
      (X : PowerSeries ℤ) ^ d ∣ approx d - approx e := by
    induction d generalizing e with
    | zero => simp
    | succ d ih =>
      cases e with
      | zero => omega
      | succ e =>
        rw [approx_succ, approx_succ]
        exact product_contract (approx_zero d) (approx_zero e) (ih (by omega)) 4 5
  have source_approx (d : ℕ) :
      (X : PowerSeries ℤ) ^ d ∣ generatingSeries - approx d := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simp only [map_sub, sub_eq_zero, generatingSeries, coeff_mk]
    exact coeff_eq_of_dvd (approx_stable (Nat.succ_le_of_lt hn)) (Nat.lt_succ_self n)
  have source_zero : constantCoeff generatingSeries = 0 := by
    rw [← coeff_zero_eq_constantCoeff,
      coeff_eq_of_dvd (source_approx 1) (by omega : 0 < 1), coeff_zero_eq_constantCoeff]
    exact approx_zero 1
  refine ⟨source_zero, ?_⟩
  ext n
  have h := coeff_eq_of_dvd (source_approx (n + 2)) (by omega : n < n + 2)
  rw [approx_succ] at h
  exact h.trans (coeff_eq_of_dvd
    (product_contract source_zero (approx_zero (n + 1)) (source_approx (n + 1)) 4 5)
    (by omega : n < n + 1 + 1)).symm

private theorem a396798_coeff_three (A : PowerSeries ℤ)
    (h₀ : constantCoeff A = 0) (heq : A = X + iterate A 4 * iterate A 5) :
    coeff 3 A = 9 := by
  have iterate_zero (k : ℕ) : constantCoeff (iterate A k) = 0 :=
    iterate_constant A h₀ k
  have h₁ : coeff 1 A = 1 := by
    simpa only [map_add, coeff_one_X, coeff_one_mul, iterate_zero, mul_zero, zero_mul, add_zero]
      using congrArg (coeff 1) heq
  have iterate_one (k : ℕ) : coeff 1 (iterate A k) = 1 := (iterate_normal h₀ h₁ k).2
  have h₂ : coeff 2 A = 1 := by
    have h := congrArg (coeff 2) heq
    simpa [coeff_X, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_zero_eq_constantCoeff, iterate_zero, iterate_one] using h
  have iterate_two (k : ℕ) : coeff 2 (iterate A k) = k := by
    have x_zero : constantCoeff (X : PowerSeries ℤ) = 0 := constantCoeff_X
    have x_one : coeff 1 (X : PowerSeries ℤ) = 1 := coeff_one_X
    have x_iterate (j : ℕ) : iterate (X : PowerSeries ℤ) j = X := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [iterate, ih, subst_X (.of_constantCoeff_zero x_zero)]
    have agree (n : ℕ) (hn : n < 2) : coeff n A = coeff n (X : PowerSeries ℤ) := by
      interval_cases n
      · simpa only [coeff_zero_eq_constantCoeff, x_zero] using h₀
      · simpa only [x_one] using h₁
    have h := iterate_top (by decide : 1 < 2) h₀ x_zero h₁ x_one agree k
    simpa [x_iterate, h₂, coeff_X] using h
  have h := congrArg (coeff 3) heq
  simpa [coeff_X, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_zero_eq_constantCoeff, iterate_zero, iterate_one, iterate_two]
    using h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have heq := a396798_source.2
  have h₃ := a396798_coeff_three generatingSeries a396798_source.1 heq
  have hmod := h generatingSeries a396798_source.1
    (by simpa only [a396798_iterate_eq] using heq) 3 (by decide)
  rw [h₃] at hmod
  exact (by decide : ¬ ((8 : ℤ) ∣ 9 - oeisA396798OriginalResidue 3)) hmod
