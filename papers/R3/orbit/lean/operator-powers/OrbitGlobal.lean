import OrbitAffine

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Module Finset
variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]

def oldError (Y D : Op (X ⊕ Z)) (A B : ℂ) (c : ℕ) (x : X) : X ⊕ Z → ℂ :=
  (Y^c) (unitCol (.inl x)) - (A • unitCol (.inl x) + B • D (unitCol (.inl x)))

theorem ref_error {Y D : Op (X ⊕ Z)} {A B : ℂ} {c : ℕ} {r δ : ℝ}
    (h : Bound (oldError Y Y A B c) r) (hd : Good (Y-D) δ) :
    Bound (oldError Y D A B c) (r + ‖B‖ * δ) := by
  let f : X ↪ X ⊕ Z := ⟨Sum.inl,Sum.inl_injective⟩
  have k := h.add ((Bound.restrict hd f).scale B)
  convert k using 1
  funext x
  change oldError Y D A B c x = oldError Y Y A B c x +
    B • (Y (unitCol (.inl x)) - D (unitCol (.inl x)))
  rw [oldError,oldError,smul_sub]
  abel

theorem global_bound {Y D : Op (X ⊕ Z)} {A B : ℂ} {c : ℕ}
    (hab : ‖A‖+‖B‖ ≤ 2) (he : Bound (oldError Y D A B c) 1)
    (hd : Bound (fun x : X => D (unitCol (.inl x))) (3/2))
    (hn : Bound (fun z : Z => (Y^c) (unitCol (.inr z))) 10) :
    Good (Y^c) 20 := by
  let f : X ↪ X ⊕ Z := ⟨Sum.inl,Sum.inl_injective⟩
  let g : Z ↪ X ⊕ Z := ⟨Sum.inr,Sum.inr_injective⟩
  have one : Bound (fun x : X => unitCol (f x)) 1 :=
    Bound.atoms f (fun _ => 1) zero_le_one (by simp)
  have ho : Bound (columns (Y^c) ∘ f) 4 := by
    have h := he.add ((one.scale A).add (hd.scale B))
    have le : 1 + (‖A‖ * 1 + ‖B‖ * (3/2)) ≤ 4 := by linarith [norm_nonneg A]
    convert h.mono le using 1
    funext x
    exact (sub_add_cancel _ _).symm
  refine Bound.mono (Bound.cover (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 10)
    f g ho hn ?_) (by norm_num)
  rintro (x|z)
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr (Or.inl ⟨z,rfl⟩)

#print axioms ref_error
#print axioms global_bound
end OrbitRows
