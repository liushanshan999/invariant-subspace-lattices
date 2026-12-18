import OrbitReference
import Mathlib.LinearAlgebra.Basis.SMul

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Finset Build
variable {J X : Type} {d : ℕ}

/-- A zero weight marks a cut. The final position of each colour is never linked. -/
def shift (b : Basis (J × Fin d) ℂ (X → ℂ)) (w : J → ℕ → ℂ) : Op X :=
  b.constr ℂ fun p => if h : p.2.val+1 < d then
    w p.1 p.2.val • b (p.1,⟨p.2.val+1,h⟩) else 0

def patch (w : J → ℕ → ℂ) (t : ℂ) (a : J) (n : ℕ) :=
  if w a n = 0 then t else w a n

def holes (w : J → ℕ → ℂ) (a : J) (n : ℕ) : ℂ :=
  if w a n = 0 then 1 else 0

variable (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (w : J → ℕ → ℂ)

theorem action (a : J) (i : Fin d) :
    shift b w (b (a,i)) =
      if h : i.val+1 < d then w a i.val • b (a,⟨i.val+1,h⟩) else 0 := by
  rw [shift,Basis.constr_basis]

theorem perturb (t : ℂ) : shift b (patch w t) - shift b w = t • shift b (holes w) := by
  apply b.ext
  rintro ⟨a,i⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,action,action,action]
  by_cases h : i.val+1 < d
  · by_cases e : w a i.val = 0 <;> simp [h,patch,holes,e]
  simp [h]

theorem conjugate (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ p, S (b p) = b' p)
    (v : X → ℂ) : S (shift b w v) = shift b' w (S v) := by
  suffices S.toLinearMap.comp (shift b w) = (shift b' w).comp S.toLinearMap from
    LinearMap.congr_fun this v
  apply b.ext
  rintro ⟨a,i⟩
  change S (shift b w (b (a,i))) = shift b' w (S (b (a,i)))
  rw [hs,action,action]
  split <;> simp [hs]

variable {t : ℂ}

def factor (w : J → ℕ → ℂ) (t : ℂ) (p : J × Fin d) :=
  ∏ n ∈ range p.2.val, patch w t p.1 n

theorem regular (ht : t ≠ 0) (p : J × Fin d) : IsUnit (factor w t p) := by
  apply isUnit_iff_ne_zero.mpr
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold patch
  split <;> assumption

def chain (ht : t ≠ 0) : Basis (J × Fin d) ℂ (X → ℂ) :=
  b.isUnitSMul (regular w ht)

theorem chain_at (ht : t ≠ 0) (p : J × Fin d) :
    chain b w ht p = factor w t p • b p :=
  Basis.isUnitSMul_apply _ _

theorem full (ht : t ≠ 0) : Extends (chain b w ht) (shift b (patch w t)) := by
  intro a i
  rw [chain_at,map_smul,action]
  split
  · rw [chain_at,smul_smul]
    simp [factor,prod_range_succ]
  rw [smul_zero]

theorem match_chain (ht : t ≠ 0) (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    (hs : ∀ p, S (b p) = b' p) (p : J × Fin d) :
    S (chain b w ht p) = chain b' w ht p := by
  rw [chain_at,chain_at,map_smul,hs]

section Estimates
variable [Fintype X] [DecidableEq X]

def Stable (Y D : Op X) (N : ℕ) (ε : ℝ) : Prop :=
  (∀ k < N, Good (Y^k-D^k) ε) ∧
  ∀ I : Finset ℕ, I ⊆ range N → ∀ u : ℕ → ℂ,
    Good ((∑ k ∈ I, u k • Y^k) - ∑ k ∈ I, u k • D^k) (ε * ∑ k ∈ I, ‖u k‖)

theorem stable_of_range (Y D : Op X) (N : ℕ) (ε : ℝ)
    (h : ∀ u : ℕ → ℂ, Good ((∑ k ∈ range N, u k • Y^k) - ∑ k ∈ range N, u k • D^k)
      (ε * ∑ k ∈ range N, ‖u k‖)) : Stable Y D N ε := by
  constructor
  · intro k hk
    simpa [hk,apply_ite norm] using h (fun i => if i = k then 1 else 0)
  intro I hI u
  let v : ℕ → ℂ := fun k => if k ∈ I then u k else 0
  have eq (T : Op X) : (∑ k ∈ range N, v k • T^k) = ∑ k ∈ I, u k • T^k := by
    rw [← sum_subset hI (f := fun k => v k • T^k) (by
      intro k _ hn
      simp [v,hn])]
    exact sum_congr rfl (fun k hk => by simp [v,hk])
  have mass_eq : (∑ k ∈ range N, ‖v k‖) = ∑ k ∈ I, ‖u k‖ := by
    rw [← sum_subset hI (f := fun k => ‖v k‖) (by
      intro k _ hn
      simp [v,hn])]
    exact sum_congr rfl (fun k hk => by simp [v,hk])
  simpa only [eq,mass_eq] using h v

variable [Fintype J]

theorem bound_pair (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (T T' : Op X) :
    ∃ K : ℝ, 0 ≤ K ∧ Good T K ∧ Good T' K := by
  let C := ∑ i, price b i * mass (T (b i))
  let C' := ∑ i, price b' i * mass (T' (b' i))
  refine ⟨max 0 (max C C'),le_max_left _ _,Bound.mono (basis_budget b T) ?_,
    Bound.mono (basis_budget b' T') ?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  exact le_max_of_le_right (le_max_right _ _)

theorem small (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧
      Stable (shift b (patch w t)) (shift b w) N ε ∧
      Stable (shift b' (patch w t)) (shift b' w) N ε := by
  obtain ⟨K,hk,h1,h2⟩ := bound_pair b b' (shift b w) (shift b' w)
  obtain ⟨C,hc,h3,h4⟩ := bound_pair b b' (shift b (holes w)) (shift b' (holes w))
  obtain ⟨δ,hδ,hδε,H⟩ := low_polynomials N hk he
  let t := δ/(C+1)
  have ht : 0 < t := by unfold t; positivity
  have eq : t * (C+1) = δ := div_mul_cancel₀ δ (by positivity)
  rw [mul_add,mul_one] at eq
  have scaled (p : Basis (J × Fin d) ℂ (X → ℂ)) (hp : Good (shift p (holes w)) C) :
      Good (shift p (patch w t) - shift p w) δ := by
    rw [perturb]
    refine Bound.mono (Bound.scale hp (t : ℂ)) ?_
    rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact eq ▸ le_add_of_nonneg_right ht.le
  refine ⟨t,ht,by linarith only [eq,hδε,mul_nonneg ht.le hc],?_,?_⟩
  · exact stable_of_range _ _ _ _ (H X _ _ h1 (scaled b h3))
  exact stable_of_range _ _ _ _ (H X _ _ h2 (scaled b' h4))

/-- Once the two bases have been fixed, a common positive link can be
chosen for every cut, preserving both polynomial budgets up to degree N-1. -/
theorem joint_splice (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ p, S (b p) = b' p)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, ∃ ht : 0 < t, t < ε ∧
    let nz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    let Y := shift b (patch w t)
    let Y' := shift b' (patch w t)
    Extends (chain b w nz) Y ∧ Extends (chain b' w nz) Y' ∧
    (∀ p, S (chain b w nz p) = chain b' w nz p) ∧
    (∀ v, S (Y v) = Y' (S v)) ∧
    Stable Y (shift b w) N ε ∧ Stable Y' (shift b' w) N ε := by
  obtain ⟨t,ht,lt,h⟩ := small b b' w N he
  exact ⟨t,ht,lt,full _ _ _,full _ _ _,match_chain _ _ _ _ S hs,conjugate _ _ _ S hs,h⟩
end Estimates

#print axioms action
#print axioms perturb
#print axioms conjugate
#print axioms regular
#print axioms chain_at
#print axioms full
#print axioms match_chain
#print axioms stable_of_range
#print axioms bound_pair
#print axioms small
#print axioms joint_splice
end OrbitRows.Splice
