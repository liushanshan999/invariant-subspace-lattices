import OrbitCarryCopy
import OrbitLanePhysical

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module Build OrbitField OrbitInsert Finset

variable {J X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {d B : ℕ} {δ : ℝ} {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {C C' : Op Y} {D D' : (Bool → Op X) → Op Y} {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}

theorem lift_of_copies {H : Op Y} (hc : Copies G H D D')
    (hpos : 0 ≤ δ)
    (poly : ∀ U, Admissible b T (Ico B d) U →
      ∀ M : ℝ, 0 ≤ M → (∀ k, Good (U k) M) →
        let cost := ∑ j ∈ s, ‖P U j‖
        cost ≤ M*(δ/4/2) ∧
        Good ((∑ j ∈ s, P U j • C^j) - D U) (M*δ-cost) ∧
        Good ((∑ j ∈ s, P U j • C'^j) - D' U) (M*δ-cost)) :
    Lift b T B s P C C' D D' δ := by
  refine ⟨hpos,hc.sub,hc.sub',?_⟩
  intro f hf M hm h
  obtain ⟨t,u,v⟩ := poly f hf M hm h
  exact ⟨t.trans (mul_le_mul_of_nonneg_left (by linarith) hm),u,v⟩

section
variable {Z₁ Z₂ Z₃ : Type} [Fintype Z₁] [DecidableEq Z₁]
    [Fintype Z₂] [DecidableEq Z₂] [Fintype Z₃] [DecidableEq Z₃]
    [Fintype J] {a : ℂ} (ha : a ≠ 0)

theorem physical_layer_copies (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    (ht : Extends b T) :
    Copies G
      (paired (paired (paired (physicalChange G ha).toLinearMap (LinearMap.id : Op Z₁))
        (LinearMap.id : Op Z₂)) (LinearMap.id : Op Z₃))
      (fun f => paired (paired (paired (physCopy b G ha ht f) 0) 0) 0)
      (fun f => paired (paired (paired (auxCopy b G ha ht f) 0) 0) 0) := by
  exact Copies.pad Z₃ (Copies.pad Z₂ (Copies.pad Z₁ (copies b G ha ht)))

end

theorem Lift.auxiliary_bound (lift : Lift b T B s P C C' D D' δ)
    (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (hc : Copies G H.toLinearMap D D')
    (comm : ∀ x, H (C x) = C' (H x))
    {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (f : Bool → Act X) (hf : ∀ k, Window b T B (f k)) (size : ∀ k, ‖f k‖ ≤ A)
    (bound : ∀ k, Good (G.conj (raw f k)) M)
    {t : ℝ} (small : ‖t‖ ≤ 1) :
    Good (H.conj ((t : ℂ) • (eval s P C f).toLinearMap))
      (M + Fintype.card X * A * δ) := by
  have hd := lift.pos
  have err := (lift.errors f hf ha size).2.2
  have eq : H.conj (eval s P C f).toLinearMap = (eval s P C' f).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    change H ((∑ j ∈ s, P (raw f) j • C^j) (H.symm x)) = (∑ j ∈ s, P (raw f) j • C'^j) x
    exact (commute_sum H.toLinearMap comm (P (raw f)) s (H.symm x)).trans
      (congrArg (fun z => (∑ j ∈ s, P (raw f) j • C'^j) z) (H.apply_symm_apply x))
  have g := Good.plus (hc.aux (raw f) M hm bound) err
  rw [remOp,add_sub_cancel] at g
  rw [map_smul,eq]
  exact Bound.mono (Bound.scale g (t : ℂ))
    (mul_le_of_le_one_left (by positivity) (by rwa [Complex.norm_real]))

#print axioms lift_of_copies
#print axioms physical_layer_copies
#print axioms Lift.auxiliary_bound
#check @Lift.auxiliary_bound
end OrbitRows.Splice.Geo.Carry
