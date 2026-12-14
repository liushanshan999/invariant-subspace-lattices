import OrbitLaneRelation

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert OrbitField
variable {J X Y E : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype Y] [PseudoMetricSpace E] {d c B m : ℕ}

abbrev Place (J Y : Type) (d c B m : ℕ) :=
  Dock J Y d c B ⊕ Slots J m (d*c+2)

abbrev sizeOfStep (d c B m : ℕ) := Length (d*c) B + m*(d*c+2)

def team (r : Rule J) := insert r.root r.others

/-- The lower bounds are on the old components of the front reading.
The output is one operator on the full new space, with no preimages
or polynomial coefficients to supply. -/
theorem write_output [Nonempty (Place J Y d c B m)]
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (q : Fin m → Rule J) (T : Op (Place J Y d c B m))
    (p : Basis (J × Fin (sizeOfStep d c B m)) ℂ (Place J Y d c B m → ℂ))
    (ht : Extends p T) (hn : 0 < d*c) {δ : ℝ} (hd : 0 ≤ δ)
    (out : Output b f q c B (d*c+2) (B+2*(d*c-1)) δ T p)
    (F : (Place J Y d c B m → ℂ) →ₗ[ℂ] (X → ℂ))
    (kill : ∀ a, ∀ u ∈ tail p a 0, F ((T^(d*c)) u) = 0)
    (pres : ∀ a, ∀ u ∈ tail p a 0, F u ∈ tail b a 0)
    (z : E → Place J Y d c B m → ℂ) (hz : BoundedField z)
    (r : Fin m) (v : E → X → ℂ) {M τ ε : ℝ} (hm : 0 ≤ M) (hv : TinyVector v M)
    (src : ∀ x, v x ∈ tail b (q r).src 0) (hτ : 0 < τ) (he : 0 < ε)
    (sep : ∀ a ∈ team (q r), ∀ x, v x ≠ 0 → τ ≤ ‖proj b a (F (z x))‖) :
    ∃ U : E → Act (Place J Y d c B m), Action p T B U ∧
      (∀ x, v x = 0 → U x = 0) ∧
      TinyVector (fun x => includeOld _ _ (putEnd b f c B true (v x)) - U x (z x))
        (ε + δ * M) := by
  obtain ⟨R,bound,_,D,inside,hit⟩ := out
  have hk : d*c-1 < sizeOfStep d c B m := by unfold sizeOfStep Length; omega
  have erase : ∀ a, ∀ u ∈ tail p a 0, F ((T^(d*c-1+1)) u) = 0 := by
    rw [Nat.sub_add_cancel hn]
    exact kill
  have sep' : ∀ a ∈ team (q r), ∀ x, v x ≠ 0 → τ ≤ ‖F (proj p a (z x))‖ := by
    intro a ha x hx
    rw [proj_read b p F pres]
    exact sep a ha x hx
  obtain ⟨U,hu,off,e⟩ := write_relation p T ht hk (B := B) le_rfl F erase z v hz
    ⟨M,hm,hv⟩ hτ he (team (q r)) (fun a => D a r) (fun a => inside a r) sep'
  have eq (x : E) := hit r (v x) (src x)
  refine ⟨U,hu,off,?_⟩
  have total := field_sub e (field_error (R r) hd (bound r) hv)
  simpa only [team,eq,add_sub_right_comm,sub_add_cancel] using total

#print axioms write_output
#check @write_output
end OrbitRows.Splice.Geo
