import OrbitSeqLift
import OrbitCarryEstimate

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq Finset

variable (p : Scale) {X Y : Type} [Fintype X] [Fintype Y]

def gauge (X : Type) : (X → ℂ) →ₗ[ℂ] PiLp p.val (fun _ : X => ℂ) :=
  (WithLp.linearEquiv p.val ℂ (X → ℂ)).symm.toLinearMap

theorem gauge_norm (v : X → ℂ) : ‖gauge p X v‖ = size p v := rfl

theorem sup_le_size (v : X → ℂ) : ‖v‖ ≤ size p v :=
  (pi_norm_le_iff_of_nonneg (size_nonneg _ _)).mpr fun i =>
    PiLp.norm_apply_le (gauge p X v) i

theorem size_le_sup (v : X → ℂ) : size p v ≤ Fintype.card X * ‖v‖ := by
  let i : X ↪ ℕ := ⟨fun x => (Fintype.equivFin X x).val,
    Fin.val_injective.comp (Fintype.equivFin X).injective⟩
  rw [← put_norm p i]
  change ‖∑ j, v j • vec p (i j)‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ : X => ‖v‖) ?_).trans
  · simp
  intro j _
  rw [norm_smul,vec_norm,mul_one]
  exact norm_le_pi_norm v _

variable [DecidableEq Y] {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {C C' : Op Y} {D D' : (Bool → Op X) → Op Y}

theorem gauge_tests : Tests (gauge p Y) s P C C' D D' :=
  tests_physical _ (fun R _ hm hr => good_size p R hm hr)

theorem gauge_tests_chart (H : Op Y) (comm : ∀ v, H (C v) = C' (H v))
    (hd : ∀ f v, H (D f v) = D' f (H v)) :
    Tests ((gauge p Y).comp H) s P C C' D D' :=
  tests_chart H comm hd _ (fun R _ hm hr => good_size p R hm hr)

#print axioms gauge_norm
#print axioms sup_le_size
#print axioms size_le_sup
#print axioms gauge_tests
#print axioms gauge_tests_chart
#check @gauge_tests_chart
end OrbitRows.Splice.Geo.Carry
