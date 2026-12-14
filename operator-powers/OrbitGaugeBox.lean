import OrbitGaugeStep

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module Finset
variable {J X Y : Type} [Fintype X] [Fintype Y] {d B : ℕ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {A N R L C M r : ℝ} {U V : (X → ℂ) → Act X}

/-- The same two finite numbers work for all fields admitted at a layer,
including fields for distinct exponents. Neither number is a tail bound. -/
structure Box (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (B : ℕ)
    (U : (X → ℂ) → Act X) (A R : ℝ) : Prop where
  tiny : TinyVector U A
  band : ∀ x, Window b T B (U x)
  support : ∀ z, U z ≠ 0 → ‖z‖ ≤ R

theorem Box.zero (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (B : ℕ)
    (ha : 0 ≤ A) (R : ℝ) : Box b T B (fun _ => 0) A R := by
  refine ⟨⟨fun _ => by simpa using ha,fun x y => ?_⟩,fun _ => ⟨fun _ _ => 0,?_⟩,
    fun _ h => (h rfl).elim⟩
  · simpa using mul_nonneg ha (dist_nonneg (x := x) (y := y))
  simp

theorem Box.add (hu : Box b T B U A R) (hv : Box b T B V N R) (ha : 0 ≤ A)
    (hn : 0 ≤ N) : Box b T B (fun z => U z + V z) (A+N) R := by
  have au : Action b T B U := ⟨⟨A,ha,hu.tiny⟩,hu.band⟩
  have av : Action b T B V := ⟨⟨N,hn,hv.tiny⟩,hv.band⟩
  refine ⟨⟨fun z => (norm_add_le _ _).trans (add_le_add (hu.tiny.1 z) (hv.tiny.1 z)),?_⟩,
    (action_add au av).2,?_⟩
  · intro x y
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu.tiny.2 x y) (hv.tiny.2 x y))
  intro z h
  by_cases hz : U z = 0
  · exact hv.support z (fun eq => h (by rw [hz,eq,add_zero]))
  exact hu.support z hz

theorem Box.mono (hu : Box b T B U A R) (h : A ≤ N) : Box b T B U N R :=
  ⟨⟨fun z => (hu.tiny.1 z).trans h,fun x y =>
    (hu.tiny.2 x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩,hu.band,hu.support⟩

theorem Box.value (hu : Box b T B U A R) (ha : 0 ≤ A) (hr : 0 ≤ R) (z : X → ℂ) :
    ‖U z z‖ ≤ A * R := by
  by_cases hz : U z = 0
  · rw [hz,ContinuousLinearMap.zero_apply,norm_zero]
    exact mul_nonneg ha hr
  exact ((U z).le_opNorm z).trans (mul_le_mul (hu.tiny.1 z) (hu.support z hz)
    (norm_nonneg _) ha)

theorem Box.clipped (p : Scale) (hr : 0 < r) (hu : Action b T B U)
    (ht : TinyVector U A) (off : ∀ z, radial p r z = 0 → U z = 0) :
    Box b T B U A (2*r) :=
  ⟨ht,hu.2,fun z hz => (sup_le_size p z).trans
    (radial_support p hr _ (fun he => hz (off z he)))⟩

variable [DecidableEq X] {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}

def Aux (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (U : (X → ℂ) → Act X) (M : ℝ) :=
  ∀ x, Good (G.conj (U x).toLinearMap) M

theorem Box.aux (hu : Box b T B U A R) (hc : Chart G C) :
    Aux G U (newCost X C * A) := by
  intro x
  have h := Good.times (Good.times hc.fwd (old_price _ (hu.tiny.1 x))) hc.rev
  rw [show newCost X C * A = C * (Fintype.card X * A) * C by unfold newCost; ring]
  exact h

theorem Aux.add (hu : Aux G U M) (hv : Aux G V N) :
    Aux G (fun z => U z + V z) (M+N) := by
  intro x
  change Good (G.conj ((U x).toLinearMap + (V x).toLinearMap)) _
  rw [map_add]
  exact Good.plus (hu x) (hv x)

#print axioms Box.zero
#print axioms Box.add
#print axioms Box.mono
#print axioms Box.value
#print axioms Box.clipped
#print axioms Box.aux
#print axioms Aux.add
#check @Box.aux
end OrbitRows.Splice.Geo.Carry
