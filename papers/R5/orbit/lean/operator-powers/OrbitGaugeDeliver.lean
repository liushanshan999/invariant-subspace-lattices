import OrbitGaugeAdvance
import OrbitGaugePure

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module OrbitInsert Finset Build
variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    {d : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)} {P : Finset J → Prop}
    {r L A C ε : ℝ}

theorem Menu.targets (table : Menu b) (hp : P ∅)
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)) (c B m : ℕ)
    [DecidableEq (Place J Y d c B m)]
    (H : (Place J Y d c B m → ℂ) ≃ₗ[ℂ] (Place J Y d c B m → ℂ))
    (hc : Chart H C) (hr : 0 < r) (hl : 0 < L) (ha : 0 ≤ A)
    (hf : ∀ z, ‖front b f c B m z‖ ≤ A * ‖z‖) (he : 0 < ε) :
    let S := Place J Y d c B m
    let F := front b f c B m
    let y := fun v => includeOld _ (Slots J m (d*c+2)) (putEnd b f c B true v)
    ∃ w : table.items → Target b P F, ∀ (T : Op S)
      (t : Basis (J × Fin (sizeOfStep d c B m)) ℂ (S → ℂ)),
      (∀ i, delivered b P f T t (w i)) →
      ∃ N : ℝ, 0 ≤ N ∧ ∀ j v, (j,v) ∈ table.items →
        ∀ (p : Scale) (k : ℝ), ‖k‖ ≤ 1 → ∀ g, Signal b P j L g →
          ∃ V, Box t T B V N (2*r) ∧
            Both p H (fun z => (pulse p r k F g z : ℂ) • y v - V z z) ε := by
  intro S F y
  choose w run using fun i : table.items =>
    all_scales b P hp f i.val.1 i.val.2 (table.pure _ _ i.property)
      c B m H hc hr hl ha hf he
  refine ⟨w,?_⟩
  intro T t deliveredAll
  choose U M nn all using fun i => run i T t (deliveredAll i)
  obtain ⟨N,hN,le⟩ := finite_max univ M
  refine ⟨N,hN,?_⟩
  intro j v hit p k hk g hg
  let i : table.items := ⟨(j,v),hit⟩
  obtain ⟨act,tiny,off,err⟩ := all i p k hk g hg
  exact ⟨_,(Box.clipped p hr act tiny off).mono (le i (mem_univ _)),err⟩

abbrev Side (J : Type) (d c B m : ℕ) :=
  (Extra (J × Bool) d c ⊕ Bank J (d*c) B) ⊕ Slots J m (d*c+2)

def route (J X : Type) (d c B m : ℕ) :
    ((X ⊕ X) ⊕ Side J d c B m) ≃ Place J (X ⊕ X) d c B m :=
  appendBlock (appendBlock (Equiv.refl _) (Bank J (d*c) B)) (Slots J m (d*c+2))

omit [Fintype J] [Fintype X] in
theorem route_end (b : Basis (J × Fin d) ℂ (X → ℂ))
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) (c B m : ℕ) (v : X → ℂ) :
    includeOld _ (Slots J m (d*c+2)) (putEnd b (doubleBasis b (physical G ha)) c B true v) =
      pairAt (route J X d c B m) G ha 0 v := by
  rw [pairAt,route,embed_append,embed_append,putEnd,LinearMap.comp_apply,LinearMap.comp_apply,
    (double_send b (physical G ha) 0 v).2]
  rfl

omit [Fintype J] [Fintype X] in
theorem route_old (b : Basis (J × Fin d) ℂ (X → ℂ))
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) (c B m : ℕ) :
    diagonalIn b (doubleBasis b (physical G ha)) c B m (d*c+2) =
      oldAt (route J X d c B m) := by
  apply LinearMap.ext
  intro x
  rw [physical_in,oldAt,LinearMap.comp_apply,route,embed_append,embed_append]
  rfl

#print axioms Menu.targets
#print axioms route_end
#print axioms route_old
#check @Menu.targets
end OrbitRows.Splice.Geo.Carry
