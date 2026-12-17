import OrbitEnergyMax

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy

variable {E : ℕ → Type} {N L m : ℕ} {p t B : ℝ}

/-- Plugging the two read terms of the geometric estimate (22) into the
finite-p ledger gives a length-independent Lipschitz bound. For pair inputs,
`g` is the normalized distance and `f` is the output difference. -/
theorem finite_p_A22 (s : Frame E N L p t) (f : ∀ m, E m → ℝ) (err : ℕ → ℝ)
    (hm : N ≤ m) (x : E m) (hB : 0 ≤ B)
    (nonneg : ∀ j y, 0 ≤ f j y) (decreasing : Antitone err)
    (base : ∀ y, f N y = 0)
    (A22 : ∀ j, N ≤ j → j < N+L → ∀ y : E (j+1),
      f (j+1) y ≤
        mix p t (f j (s.u j y)) (f j (s.v j y)) +
          (4*B/L) * (s.read j (j+1) y + Real.exp 2 * s.g (j+1) y) +
          (err j - err (j+1)) * s.g (j+1) y)
    (later : ∀ j, N+L ≤ j → ∀ K : ℝ, 0 ≤ K →
      (∀ y, f j y ≤ K * s.g j y) → ∀ y,
        f (j+1) y ≤ (K+(err j-err (j+1))) * s.g (j+1) y)
    (errStart : err N ≤ 1) (errNonneg : ∀ j, 0 ≤ err j) :
    f m x ≤ (8*Real.exp 2*B + 1) * s.g m x := by
  have hA : 0 ≤ 4*B/L := by positivity
  have hD : 0 ≤ 4*Real.exp 2*B/L := by positivity
  
  have hh := s.uniform f err hm x nonneg hA hD decreasing base
    (fun j hj hj' y => by
      have hc := A22 j hj hj' y
      have hr := s.charge j y
      rw [hr] at hc
      exact hc.trans_eq (by ring))
    (fun j hj K hK hy y => later j hj K hK hy y)
  have hsize : (0:ℝ) < L := by exact_mod_cast Frame.length_pos s.size.1
  have hbound : (4*B/L) * (Real.exp 2*L) +
      (4*Real.exp 2*B/L)*L + (err N - err m) ≤ 8*Real.exp 2*B + 1 := by
    have h₁ : (4*B/L) * (Real.exp 2*L) = 4*Real.exp 2*B := by
      field_simp; ring
    have h₂ : (4*Real.exp 2*B/L)*L = 4*Real.exp 2*B := by
      field_simp
    rw [h₁,h₂]
    have h₃ : err N - err m ≤ err N := sub_le_self _ (errNonneg m)
    linarith only [h₃,errStart]
  have hcoef : 0 ≤ s.g m x := s.pos m x
  exact (hh.trans (mul_le_mul_of_nonneg_right hbound hcoef))

#print axioms finite_p_A22
#check @finite_p_A22
end OrbitClosed.Energy
