import CStarRow

set_option autoImplicit false
noncomputable section
namespace CStarRamp
open scoped CStarAlgebra

/-- The product of `n+1` copies of `x`, requiring no identity element. -/
def positivePower {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x
  | n+1 => positivePower x n * x

variable {A : Type*} [NonUnitalCStarAlgebra A]

theorem positivePower_inr (x : A) (n : ℕ) :
    ((positivePower x n : A) : A⁺¹) = (x : A⁺¹) ^ (n+1) := by
  induction n with
  | zero => exact (pow_one _).symm
  | succ n ih => rw [positivePower, Unitization.inr_mul, ih, pow_succ _ (n+1)]

theorem nilpotent_inr_iff (x : A) :
    IsNilpotent (x : A⁺¹) ↔ ∃ n : ℕ, positivePower x n = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Unitization.inr_injective (R := ℂ) ?_⟩
    rw [positivePower_inr, pow_succ, hn, zero_mul, Unitization.inr_zero]
  · rintro ⟨n, hn⟩
    exact ⟨n+1, by rw [← positivePower_inr, hn, Unitization.inr_zero]⟩

/-- A nilpotent in the unitization has zero scalar part. Pulling it back
to the ideal preserves its exact distance from every element of the ideal. -/
theorem nilpotent_pullback (z : A⁺¹) (hz : IsNilpotent z) :
    ∃ b : A, (b : A⁺¹) = z ∧ (∃ n : ℕ, positivePower b n = 0) ∧
      ∀ a : A, ‖a-b‖ = ‖(a : A⁺¹)-z‖ := by
  have hzero : z.fst = 0 := by
    obtain ⟨n, hn⟩ := hz.map (Unitization.fstHom ℂ A)
    by_contra hne
    exact pow_ne_zero n hne hn
  have heq : (z.snd : A⁺¹) = z := Unitization.ext hzero.symm rfl
  refine ⟨z.snd, heq, (nilpotent_inr_iff _).mp (heq.symm ▸ hz), fun a => ?_⟩
  calc
    _ = ‖((a - z.snd : A) : A⁺¹)‖ := (Unitization.norm_inr _).symm
    _ = _ := by rw [Unitization.inr_sub, heq]

/-- Use the unital result with the canonical spectral order. There is no
order or nontriviality assumption on the original algebra. -/
theorem from_unitization
    (approx : ∀ [PartialOrder A⁺¹] [StarOrderedRing A⁺¹] [Nontrivial A⁺¹],
      ∀ x : A⁺¹, ∀ r : ℝ, spectralRadius ℂ x < ENNReal.ofReal r →
        ∃ z : A⁺¹, IsNilpotent z ∧ ‖x-z‖ < r)
    (a : A) (r : ℝ) (hr : spectralRadius ℂ (a : A⁺¹) < ENNReal.ofReal r) :
    ∃ b : A, (∃ n : ℕ, positivePower b n = 0) ∧ ‖a-b‖ < r := by
  letI := CStarAlgebra.spectralOrder A⁺¹
  letI := CStarAlgebra.spectralOrderedRing A⁺¹
  obtain ⟨z, hz, hdist⟩ := approx a r hr
  obtain ⟨b, _, hb, heq⟩ := nilpotent_pullback z hz
  exact ⟨b, hb, (heq a).trans_lt hdist⟩

#print axioms positivePower_inr
#print axioms nilpotent_inr_iff
#print axioms nilpotent_pullback
#print axioms from_unitization
end CStarRamp
