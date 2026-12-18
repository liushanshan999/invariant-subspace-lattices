import OrbitGaugeBudget

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open Module OrbitSeq OrbitField Finset

variable {X Y J : Type} [Fintype X] [Fintype Y] {d B : ℕ}
    {A L C r δ ε : ℝ}

/-- All three costs use only the old layer and the bounds for the
unpadded change of basis and endpoint maps. -/
structure Fees (X : Type) [Fintype X] (A L C r δ ε : ℝ) : Prop where
  coeff : Fintype.card X * A * δ ≤ ε
  physical : price X A L (1/r) (2*r) * δ ≤ ε
  auxiliary : price X A (L*C) (C/r) (C*(2*r)) * δ ≤ ε

theorem fees_exist (X : Type) [Fintype X] (A L C r : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ d → Fees X A L C r δ ε := by
  obtain ⟨u,hu,a⟩ := choose (Fintype.card X * A) he
  obtain ⟨v,hv,b⟩ := choose (price X A L (1/r) (2*r)) he
  obtain ⟨w,hw,c⟩ := choose (price X A (L*C) (C/r) (C*(2*r))) he
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro δ hd le
  rw [le_min_iff,le_min_iff] at le
  exact ⟨a _ hd le.1,b _ hd le.2.1,c _ hd le.2.2⟩

variable [DecidableEq X] [DecidableEq Y]
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {s : Finset ℕ} {P : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {W W' : Op Y} {D D' : (Bool → Op X) → Op Y}
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {U : (X → ℂ) → Act X}

def copyValue (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)) (D : (Bool → Op X) → Op Y)
    (U : (X → ℂ) → Act X) (x : Y → ℂ) :=
  D (raw (ends (fun k => F k) U x)) x

theorem Lift.both (h : Lift b T B s P W W' D D' δ)
    (hc : Chart H C) (hf : Readers F L) (comm : ∀ x, H (W x) = W' (H x))
    (diag : ∀ f x, H (D f x) = D' f (H x))
    (hr : 0 < r) (ha : 0 ≤ A) (hu : TinyVector U A) (win : ∀ z, Window b T B (U z))
    (pay : Fees X A L C r δ ε) (p : Scale) :
    Both p H (fun x => field s P W (fun k => F k) (radial p r) U x x -
      (radial p r x : ℂ) • copyValue F D U x) ε := by
  have hn := zero_le_one.trans hc.one
  exact ⟨h.estimate (gauge_tests p) (fun k => F k) hf.1 (hf.phys p) ha hu win
      (radial p r) (by positivity : 0 ≤ 1/r) (by positivity : 0 ≤ 2*r)
      (radial_norm p r) (radial_lip p hr) (radial_support p hr) pay.physical,
    h.estimate (gauge_tests_chart p H.toLinearMap comm diag) (fun k => F k)
      (mul_nonneg hf.1 hn) (hf.aux hc p) ha hu win (radial p r)
      (by positivity : 0 ≤ C/r) (by positivity : 0 ≤ C*(2*r))
      (radial_norm p r) (hc.radial_lip p hr) (hc.radial_support p hr) pay.auxiliary⟩

#print axioms fees_exist
#print axioms Lift.both
#check @Lift.both
end OrbitRows.Splice.Geo.Carry
