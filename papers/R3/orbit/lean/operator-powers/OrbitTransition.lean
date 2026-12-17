import OrbitReference

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Finset Filter Topology
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X] {d : ℕ}

theorem choose_gain (C R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ, 0 < g ∧ g ≤ ε ∧ C*g + R*g ≤ min ε 1 := by
  have id0 : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun g : ℝ => C*g + R*g) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((id0.const_mul C).add (id0.const_mul R))
  have pos : ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g := self_mem_nhdsWithin
  obtain ⟨g,hg,h1,h2⟩ := (pos.and ((id0.eventually (gt_mem_nhds he)).and
    (lim.eventually (gt_mem_nhds (lt_min he zero_lt_one))))).exists
  exact ⟨g,hg,le_of_lt h1,le_of_lt h2⟩

def Accurate (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (A B ρ : ℂ)
    {g u : ℝ} (n : ℕ) {c : ℕ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c)
    (hu : 0 < u) (ε : ℝ) : Prop :=
  let l := geometric b A B ρ n hg hr hc hu
  l.Y ^ ((n+2)*c) = 0 ∧ Good (l.Y-l.D) ε ∧ Good (l.Y^c) 20 ∧
    Bound (fun x : X => (l.Y^c) (unitCol (.inl x)) -
      includeOld X _ (A • unitCol x + B • T (unitCol x))) ε

theorem accurate_of_bounds (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (ht : Extends b T) (hold : Good T (3/2)) (A B ρ : ℂ)
    (hab : ‖A‖+‖B‖ ≤ 2) (hr : 1 < ‖ρ‖) {g u ε : ℝ} {n c : ℕ}
    (hg : 0 < g) (hc : d+2 < c) (hu : 0 < u) (ge : g ≤ ε)
    (small : (∑ i, price b i)*g + ‖B‖*g ≤ min ε 1)
    (h : let l := geometric b A B ρ n hg hr hc hu
         l.Y ^ ((n+2)*c) = 0 ∧ Good (l.Y-l.D) g ∧
         Bound (fun i : J × Fin d => (l.Y ^ c)
           (unitCol (freshIndex X J hc n n (.inl i)))) 6) :
    Accurate b T A B ρ n hg hr hc hu ε := by
  obtain ⟨nil,lo,last⟩ := h
  let l := geometric b A B ρ n hg hr hc hu
  have err := ref_error (Y := l.Y) (D := l.D) (A := A) (B := B) (c := c)
    (affine_old b A B ρ hg hr hc hu n) lo
  have tot := global_bound hab (err.mono (small.trans (min_le_right _ _)))
    (old_bound b A B ρ hg hr hc hu n T ht hold)
    (new_bound b A B ρ hg hr hc hu last)
  refine ⟨nil,Bound.mono lo ge,tot,?_⟩
  convert err.mono (small.trans (min_le_left _ _)) using 1
  funext x
  rw [oldError,map_add,map_smul,map_smul,← old_action b A B ρ hg hr hc hu n T ht,include_unit]

/-- A single concrete rectangle realizes the low-step error, the
affine approximation on the old space and the global power bound. -/
theorem transition (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X)
    (ht : Extends b T) (hold : Good T (3/2)) (A B ρ : ℂ)
    (hab : ‖A‖+‖B‖ ≤ 2) (hr : 1 < ‖ρ‖)
    (M : ℕ) (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ, ∃ hg : 0 < g, ∃ n : ℕ, ∃ u : ℝ, ∃ hu : 0 < u,
    ∃ c : ℕ, ∃ hc : d+2 < c, M ∣ c ∧
      let l := geometric b A B ρ n hg hr hc hu
      l.Y ^ ((n+2)*c) = 0 ∧ Good (l.Y-l.D) ε ∧ Good (l.Y^c) 20 ∧
      Bound (fun x : X => (l.Y^c) (unitCol (.inl x)) -
        includeOld X _ (A • unitCol x + B • T (unitCol x))) ε := by
  obtain ⟨g,hg,ge,small⟩ := choose_gain (∑ i, price b i) ‖B‖ he
  obtain ⟨n,u,hu,c,hc,div,nil,lo,last⟩ := rectangle_step b A B ρ hab hr hg M hm hg
  exact ⟨g,hg,n,u,hu,c,hc,div,accurate_of_bounds b T ht hold A B ρ hab hr (n := n)
    hg hc hu ge small ⟨nil,lo,last⟩⟩

#print axioms choose_gain
#print axioms accurate_of_bounds
#print axioms transition
#check @transition
end OrbitRows.Build
