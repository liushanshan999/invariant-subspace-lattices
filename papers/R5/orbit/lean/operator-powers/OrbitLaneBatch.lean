import OrbitLanePrepare
import OrbitLaneSum

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert OrbitField
variable {J X Y E : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype Y] [PseudoMetricSpace E] {d c B m : ℕ}

/-- All relations for one target in one writing step, on the actual
finite layer. The precomputed A does not depend on the new chain basis. -/
theorem write_ready [Nonempty (Place J Y d c B m)]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (q : Fin m → Rule J)
    (s : Finset (Fin m)) (u v : E → X → ℂ) {A : ℝ} (plan : Ready b q s u v A)
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (T : Op (Place J Y d c B m))
    (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Place J Y d c B m → ℂ))
    (ht : Extends p T) (hn : 0 < d*c) {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 < ε)
    (out : Output b f q c B (d*c+2) (B+2*(d*c-1)) δ T p)
    (F : (Place J Y d c B m → ℂ) →ₗ[ℂ] (X → ℂ))
    (kill : ∀ a, ∀ w ∈ tail p a 0, F ((T^(d*c)) w) = 0)
    (pres : ∀ a, ∀ w ∈ tail p a 0, F w ∈ tail b a 0)
    (z : E → Place J Y d c B m → ℂ) (hz : BoundedField z)
    (read : ∀ x, v x ≠ 0 → F (z x) = u x) :
    ∃ U : E → Act (Place J Y d c B m), Action p T B U ∧
      (∀ x, v x = 0 → U x = 0) ∧
      TinyVector (fun x => includeOld _ _ (putEnd b f c B true (v x)) - U x (z x))
        (ε + δ*A) := by
  obtain ⟨τ,hτ,w,M,hM,rfl,total,off,src,sep⟩ := plan
  apply assemble s p T z v ((includeOld _ _).comp (putEnd b f c B true)) w total off M he
  intro i hi
  apply write_output b f q T p ht hn hd out F kill pres z hz i (w i)
    (hM i).1 (hM i).2 (src i hi) hτ (by positivity)
  intro a ha x hx
  rw [read x (fun h => hx (off i x h))]
  exact sep i hi a ha x hx

#print axioms write_ready
#check @write_ready
end OrbitRows.Splice.Geo
