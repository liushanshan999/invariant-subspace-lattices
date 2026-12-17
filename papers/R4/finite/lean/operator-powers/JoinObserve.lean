import JoinWindow

set_option autoImplicit false
noncomputable section
namespace JoinObserve
open JoinLayer JoinSlots JoinWindow JoinLimit
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d n k : ℕ}
variable {L : Type} [SemilatticeSup L] [OrderBot L] {s : Stages}
  {g : Colours L s} {f : Frame}

def Observed (g : Colours L s) (f : Frame) (k : ℕ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ 4 * f.rem (k+1) * ((k:ℝ)+1) ≤ μ ∧
    ∀ z ∈ testSet g f k, ∃ A ∈ f.W (k+1), μ ≤ score A z.1 z.2

theorem checks (often : ∀ m, ∃ k ≥ m, Observed g f k) : Checks g f := by
  intro m
  obtain ⟨j,hj,μ,hm,he,detect⟩ := often m
  exact ⟨j,hj,μ,hm,he,fun x hx y hy hz a ha => detect (x,y) ⟨hx,hy,hz,a,ha⟩⟩

variable (p : Layer F K d) (label : ι → L)
  (e : K →ₗᵢ[ℂ] H) (j : Slots K n →ₗᵢ[ℂ] H)

/-- It suffices to pull global tests back to the actual finite model. -/
theorem pull (col : ∀ i, g.A k (label i) = (colour p i).map e.toLinearMap)
    (a : L) (x y : K) (ready : FiniteTest g k a (e x,e y)) :
    test p (fun i a => label i ≤ a) a (x,y) := by
  have sub : cut p (fun i a => label i ≤ a) a ≤ (old g k a).comap e.toLinearMap := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    rw [← Submodule.map_le_iff_le_comap, ← col]
    exact le_iSup₂ (f := fun b (_ : b ≤ a) => g.A k b) (label i) hi
  refine ⟨fun hx => ready.1 (sub hx),?_⟩
  intro i hi hy
  apply ready.2 (label i) hi
  rw [col]
  rintro _ ⟨u,hu,rfl⟩
  change ⟪e u,e y⟫_ℂ = 0
  rw [e.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).mp hy _ hu

variable [∀ i, FiniteDimensional ℂ (F i)] {γ δ : ℝ}
  {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n}

/-- No condition on the action outside the tested layer enters this argument. -/
theorem transfer (h : p.Lifted W γ δ)
    (col : ∀ i, g.A k (label i) = (colour p i).map e.toLinearMap)
    (onto : ∀ x ∈ f.K (k+1), ∃ u, j u = x)
    (hl : ∀ u, f.left k (j u) = e (JoinSlotFrame.left n u))
    (hr : ∀ u, f.right k (j u) = e (JoinSlotFrame.right n u))
    (lift : ∀ A, h.next.Allowed A → ∃ U ∈ f.W (k+1), ∀ u, U (j u) = j (A u))
    {μ : ℝ} (hm : 0 < μ) (he : 4 * f.rem (k+1) * ((k:ℝ)+1) ≤ μ)
    (localScore : ∀ z ∈ safe p (fun i a => label i ≤ a) n k,
      ∃ A, h.next.Allowed A ∧ μ ≤ score A z.1 z.2) : Observed g f k := by
  refine ⟨μ,hm,he,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hz,a,ha⟩
  obtain ⟨u,rfl⟩ := onto x hx
  obtain ⟨v,rfl⟩ := onto y hy
  have safePair : (u,v) ∈ safe p (fun i a => label i ≤ a) n k := by
    refine ⟨?_,a,?_⟩
    · simpa only [Prod.norm_def,j.norm_map] using hz
    · rintro ⟨b,c⟩ bad
      have bound := ha (e b,e c) (fun ok => bad (pull p label e col a b c ok))
      simpa only [hl,hr,Prod.dist_eq,e.isometry.dist_eq] using bound
  obtain ⟨A,hA,hpos⟩ := localScore _ safePair
  obtain ⟨U,hU,hu⟩ := lift A hA
  refine ⟨U,hU,?_⟩
  change μ ≤ (⟪U (j u), j v⟫_ℂ).re
  rw [hu,j.inner_map_map]
  exact hpos

#print axioms checks
#print axioms pull
#print axioms transfer
#check @transfer
end JoinObserve
