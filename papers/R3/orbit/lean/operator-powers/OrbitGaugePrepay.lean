import OrbitGaugeAdvance

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField Module OrbitInsert Finset Build
variable {J X Y Z K : Type} [Fintype J] [Fintype X] [DecidableEq X]
    {d : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {table : Menu b} {n : ℕ} {A R C ε : ℝ}

def bare (b : Basis (J × Fin d) ℂ (X → ℂ))
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0) :=
  takeEnd b (doubleBasis b (physical G ha))

structure Prepay (table : Menu b) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (n : ℕ) (C A R ε : ℝ) where
  M : ℝ
  pos : 0 ≤ M
  bound : ∀ j v, (j,v) ∈ table.items → ‖v‖ ≤ M
  D : ℝ
  change : Chart (physicalChange G ha) D
  u : ℝ
  endpts : Readers (bare b G ha) u
  r : ℝ
  hr : 0 < r
  hn : (n:ℝ)+2 ≤ r
  radial : D/r * ceiling X C A R M ≤ ε/3
  δ : ℝ
  small : 0 < δ
  fees : Fees X A u D r δ (ε/3)

omit [Fintype J] in
theorem prepay (table : Menu b) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (n : ℕ) (C A R : ℝ) (he : 0 < ε) :
    Nonempty (Prepay table G ha n C A R ε) := by
  obtain ⟨M,hm,le⟩ := table.bound
  obtain ⟨D,hD⟩ := chart_exists (physicalChange G ha)
  obtain ⟨u,hu⟩ := readers_exist (bare b G ha)
  have h : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hn,pay⟩ := radius n D (ceiling X C A R M) h
  obtain ⟨δ,hd,fees⟩ := fees_exist X A u D r h
  exact ⟨⟨M,hm,le,D,hD,u,hu,r,hr,hn,pay,δ,hd,fees δ hd.le le_rfl⟩⟩

variable [Fintype Y] [DecidableEq Y] {l B B' : ℕ} {P : Finset J → Prop}
    {T : Op X} {W W' : Op Y} {L : ℝ} {on : Prop}
    {s : Finset ℕ} {Q : (Bool → Op X) →ₗ[ℂ] (ℕ → ℂ)}
    {D D' : (Bool → Op X) → Op Y} {e : ((X ⊕ X) ⊕ Z) ≃ Y}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)}
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)} {t : Basis (K × Fin l) ℂ (Y → ℂ)}

omit [Fintype J] in
theorem Prepay.run (p : Prepay table G ha n C A R ε)
    (wa : ‖a‖ ≤ 1) (hc : Chart G C) (hA : 0 ≤ A) (hR : 0 ≤ R) (he : 0 < ε)
    (h : Lift b T B s Q W W' D D' p.δ) (hs : ∀ k ∈ s, B' < k ∧ k < l)
    (w : Wiring e G ha H F D D') (hc' : Chart H p.D) (hf : Readers F p.u)
    (comm : ∀ x, H (W x) = W' (H x)) (copy : Copies G H.toLinearMap D D')
    (srv : on → ∃ N, 0 ≤ N ∧ Serves table P L e G ha H F t W B' p.r (ε/3) N) :
    ∃ A', 0 ≤ A' ∧ Advances table P L on e G ha H F t T W B B' n A R A' (2*p.r) ε := by
  have h₁ : ∃ N, 0 ≤ N ∧ (on → Serves table P L e G ha H F t W B' p.r (ε/3) N) := by
    by_cases ho : on
    · obtain ⟨N,nn,hN⟩ := srv ho
      exact ⟨N,nn,fun _ => hN⟩
    exact ⟨0,le_rfl,fun h => (ho h).elim⟩
  obtain ⟨N,nn,serve⟩ := h₁
  exact h.advance hs w wa hc hc' hf comm copy hA hR p.pos p.bound p.hr p.hn p.radial
    he p.fees nn serve

#print axioms prepay
#print axioms Prepay.run
#check @Prepay.run
end OrbitRows.Splice.Geo.Carry
