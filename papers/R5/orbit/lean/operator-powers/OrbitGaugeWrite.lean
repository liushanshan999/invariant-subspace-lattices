import OrbitGaugeSignal
import OrbitGaugeBudget

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module
variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] {d : ℕ}

def Signal (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (a : J) (L : ℝ) (g : (X → ℂ) → ℝ) : Prop :=
  (∀ x y, ‖g x - g y‖ ≤ L * dist x y) ∧ (∀ x, 0 ≤ g x) ∧
    (∀ I, P I → a ∉ I → ∀ x ∈ colours b I 0, g x = 0)

/-- One interpolation before the exponent, scalar weight and actual
readout are known. The size of the new layer is already fixed. -/
theorem all_scales (b : Basis (J × Fin d) ℂ (X → ℂ)) (P : Finset J → Prop)
    (hp : P ∅) (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))
    (a : J) (v : X → ℂ) (hv : v ∈ tail b a 0) (c B m : ℕ)
    [DecidableEq (Place J Y d c B m)]
    (H : (Place J Y d c B m → ℂ) ≃ₗ[ℂ] (Place J Y d c B m → ℂ))
    {r L A C ε : ℝ} (hc : Chart H C) (hr : 0 < r) (hl : 0 < L) (ha : 0 ≤ A)
    (hf : ∀ z, ‖front b f c B m z‖ ≤ A * ‖z‖) (he : 0 < ε) :
    let S := Place J Y d c B m
    let F := front b f c B m
    let y := includeOld _ (Slots J m (d*c+2)) (putEnd b f c B true v)
    ∃ W : Target b P F, ∀ (T : Op S)
      (t : Basis (J × Fin (sizeOfStep d c B m)) ℂ (S → ℂ)), delivered b P f T t W →
      ∃ U : (S → ℂ) → Act S, ∃ M : ℝ, 0 ≤ M ∧
        ∀ (p : Scale) (w : ℝ), ‖w‖ ≤ 1 → ∀ g, Signal b P a L g →
          let φ := pulse p r w F g
          let V := weight φ U
          Action t T B V ∧ TinyVector V M ∧
          (∀ z, radial p r z = 0 → V z = 0) ∧
          Both p H (fun z => (φ z : ℂ) • y - V z z) ε := by
  intro S F y
  obtain ⟨δ,hd,pay⟩ := choose (newCost S C) he
  have hk : 0 ≤ pulseCost S r L A := by unfold pulseCost radialCost; positivity
  obtain ⟨W,run⟩ := shared_delivery b P f a v hp hv c B m
    (show 0 < 2*r by positivity) hl (show (0:ℝ) < 1/2 by norm_num) hk hd
  refine ⟨W,?_⟩
  intro T t ht
  obtain ⟨U,M,hm,all⟩ := run T t ht
  refine ⟨U,M,hm,?_⟩
  intro p w hw g hg φ V
  obtain ⟨act,small,off,err⟩ := all φ
    (pulse_supported p b P a hr hl.le ha hw hf hg.1 hg.2.1 hg.2.2)
  exact ⟨act,small,fun z hz => off z (by unfold φ; rw [pulse,hz,zero_mul]),
    hc.convert p hd.le err (pay _ hd.le le_rfl)⟩

#print axioms all_scales
#check @all_scales
end OrbitRows.Splice.Geo.Carry
