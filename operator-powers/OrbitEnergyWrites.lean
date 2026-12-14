import OrbitEnergySupRounds

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Filter Topology OrbitLimit
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {p : ℝ}

/-- Assemble the exact write witness consumed by the invariant-set
classification. The rounds need to be scheduled only for nonzero colours. -/
theorem finite_writes (s : Slots w p) (S : Sections E) (color : P → Set E)
    (zero : ∀ y ∈ color ⊥, y = 0)
    (join : ∀ b i j, b ≤ i ⊔ j → color b ⊆
      closure (Submodule.span ℂ (color i ∪ color j) : Set E))
    (cover : ∀ n I, c.L n I ≤ Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ color i})
    (preserves : ∀ n I, ∀ᶠ m in atTop, ∀ x ∈ c.L n I, S.S m x ∈ c.L m I)
    (hu : ∀ j z, c.p j (s.u j z) = s.u j z)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (work : ∀ i, i ≠ ⊥ → ∀ y ∈ color i,
      ∃ (n L : ℕ → ℕ) (a A err e : ℕ → ℝ) (B : ℝ),
        Tendsto n atTop atTop ∧ Tendsto (fun r => a r * s.C (n r)) atTop (𝓝 0) ∧
        Tendsto e atTop (𝓝 0) ∧ 0 ≤ B ∧ Antitone err ∧ Tendsto err atTop (𝓝 0) ∧
        (∀ j, 0 ≤ err j) ∧
        ∀ᶠ r in atTop, Nonempty (Round s S i y (n r) (L r) (a r) B (A r) err e W)) :
    ∃ d : Heads.Writes c.heads.toHeads S, d.color = color := by
  refine ⟨⟨color,zero,join,cover,preserves,?_⟩,rfl⟩
  intro I x hx
  obtain ⟨i,hi,z,sep⟩ := s.separate I x hx
  have ne : i ≠ ⊥ := by intro h; subst i; exact hi I.property.1
  refine ⟨i,hi,?_⟩
  intro y hy
  obtain ⟨n,L,a,A,err,e,B,hn,ha,he,hb,dec,herr,low,rounds⟩ := work i ne y hy
  exact ⟨z,finite_achieved s S _ y hu cross sep n L a A err e B hn ha he hb dec herr low rounds⟩

theorem sup_writes (w : Readout c) (S : Sections E) (color : P → Set E)
    (zero : ∀ y ∈ color ⊥, y = 0)
    (join : ∀ b i j, b ≤ i ⊔ j → color b ⊆
      closure (Submodule.span ℂ (color i ∪ color j) : Set E))
    (cover : ∀ n I, c.L n I ≤ Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ color i})
    (preserves : ∀ n I, ∀ᶠ m in atTop, ∀ x ∈ c.L n I, S.S m x ∈ c.L m I)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (work : ∀ i, i ≠ ⊥ → ∀ y ∈ color i,
      ∃ (n L : ℕ → ℕ) (A err e : ℕ → ℝ) (B : ℝ),
        Tendsto n atTop atTop ∧ Tendsto L atTop atTop ∧
        Tendsto e atTop (𝓝 0) ∧ 0 ≤ B ∧ Antitone err ∧ Tendsto err atTop (𝓝 0) ∧
        (∀ j, 0 ≤ err j) ∧
        ∀ᶠ r in atTop, Nonempty (SupRound w S i y (n r) (L r) B (A r) err e)) :
    ∃ d : Heads.Writes c.heads.toHeads S, d.color = color := by
  refine ⟨⟨color,zero,join,cover,preserves,?_⟩,rfl⟩
  intro I x hx
  obtain ⟨i,hi,z,sep⟩ := w.max_separate I x hx
  have ne : i ≠ ⊥ := by intro h; subst i; exact hi I.property.1
  refine ⟨i,hi,?_⟩
  intro y hy
  obtain ⟨n,L,A,err,e,B,hn,hL,he,hb,dec,herr,low,rounds⟩ := work i ne y hy
  exact ⟨z,sup_achieved w S _ y cross sep n L A err e B hn hL he hb dec herr low rounds⟩

#print axioms finite_writes
#print axioms sup_writes
#check @finite_writes
#check @sup_writes
end OrbitClosed.Energy
