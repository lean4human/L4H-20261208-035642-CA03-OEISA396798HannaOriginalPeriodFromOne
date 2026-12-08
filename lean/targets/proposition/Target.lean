import Mathlib.RingTheory.PowerSeries.Substitution

/-- Iteration by substitution, with the identity series at step zero. -/
noncomputable def oeisA396798OriginalIterate (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => PowerSeries.X
  | k + 1 => (oeisA396798OriginalIterate A k).subst A

/-- The period 1, 1, 5, 5 beginning at n = 1. -/
def oeisA396798OriginalResidue (n : ℕ) : ℤ :=
  if (n - 1) % 4 < 2 then 1 else 5

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 0 →
    A = PowerSeries.X + oeisA396798OriginalIterate A 4 * oeisA396798OriginalIterate A 5 →
    ∀ n : ℕ, 1 ≤ n → (8 : ℤ) ∣ PowerSeries.coeff n A - oeisA396798OriginalResidue n
