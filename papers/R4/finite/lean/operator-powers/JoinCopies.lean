import JoinSmallCopy
import JoinWindow
import JoinGraph
import JoinZero
import Mathlib.Analysis.InnerProductSpace.ProdL2

set_option autoImplicit false
noncomputable section
namespace JoinCopies
open JoinLayer JoinGraph JoinSmallCopy

abbrev Row (ι : Type) := ι × ι × ι
abbrev Ambient (K ι : Type) (d : ℕ) := H K (Model d) (Row ι)

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}
  {L : Type} [SemilatticeSup L] (p : Layer F K d) (label : ι → L)

def active (t : Row ι) : Prop := label t.1 ≤ label t.2.1 ⊔ label t.2.2

def includeColour (i : ι) : F i →ₗᵢ[ℂ] K where
  toLinearMap := (p.inc i).toLinearMap
  norm_map' := p.iso i

structure Copies (α β γ : ℝ) where
  X : Row ι → Model d →L[ℂ] K
  Z : Row ι → Model d →L[ℂ] Model d
  η : Row ι → ℝ
  pos : ∀ t, 0 < η t
  matchOp : ∀ t x, p.S (X t x) = X t (Z t x)
  nil : ∀ t, Z t ^ d = 0
  small : ∀ t, ‖Z t‖ ≤ α
  total : (∑ t, ‖X t‖) ≤ β
  off : ∀ t, ¬ active label t → X t = 0
  on : ∀ t, active label t → ∃ A : Model d ≃L[ℂ] F t.1,
    (∀ x, X t x = p.inc t.1 (A x)) ∧ η t * ‖A.symm.toContinuousLinearMap‖ ≤ γ

variable {α β γ : ℝ}

theorem make [∀ i, FiniteDimensional ℂ (F i)]
    (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) : Nonempty (Copies p label α β γ) := by
  classical
  obtain ⟨u,hu,hu'⟩ := exists_pos_mul_lt hb (Fintype.card (Row ι) : ℝ)
  choose A Z η hη act small norm inv using fun i =>
    small_copy (p.T i) (p.b i) (p.dim i) (p.nil i) (p.long i) ha hu hc
  let X : Row ι → Model d →L[ℂ] K := fun t =>
    if active label t then (p.inc t.1).comp (A t.1).toContinuousLinearMap else 0
  refine ⟨⟨X,fun t => Z t.1,fun t => η t.1,fun t => hη t.1,?_,?_,
    fun t => (small t.1).le,?_,fun t ht => if_neg ht,?_⟩⟩
  · intro t x
    by_cases ht : active label t
    · simp only [X,if_pos ht,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ← p.act,act]
    · simp [X,ht]
  · intro t
    let i := t.1
    apply ContinuousLinearMap.ext
    intro x
    apply (A i).injective
    have iter (j : ℕ) : A i ((Z i ^ j) x) = (p.T i ^ j) (A i x) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',pow_succ' (p.T i),ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.mul_apply,← act,ih]
    change A i ((Z i ^ d) x) = A i 0
    rw [iter,p.nil,ContinuousLinearMap.zero_apply,map_zero]
  · refine (Finset.sum_le_sum (g := fun _ => u) ?_).trans ?_
    · intro t _
      by_cases ht : active label t
      · refine ContinuousLinearMap.opNorm_le_bound _ hu.le fun x => ?_
        simp only [X,if_pos ht,ContinuousLinearMap.comp_apply,p.iso]
        exact (A t.1).toContinuousLinearMap.le_of_opNorm_le (norm t.1).le _
      · simpa [X,ht] using hu.le
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hu'.le
  · exact fun t ht => ⟨A t.1,fun x => by rw [show X t = _ from if_pos ht]; rfl,(inv t.1).le⟩

variable {p label} (r : Copies p label α β γ)

theorem covered (a : L) (t : Row ι) (hb : label t.2.1 ≤ a) (hc : label t.2.2 ≤ a)
    (x : Model d) : r.X t x ∈ JoinWindow.cut p (fun i b => label i ≤ b) a := by
  by_cases ht : active label t
  · obtain ⟨A,hA,_⟩ := r.on t ht
    rw [hA]
    have hi := le_trans ht (sup_le hb hc)
    exact (le_iSup₂ (f := fun j (_ : label j ≤ a) => JoinWindow.colour p j) t.1 hi :
      JoinWindow.colour p t.1 ≤ JoinWindow.cut p (fun i b => label i ≤ b) a)
        (show p.inc t.1 (A x) ∈ JoinWindow.colour p t.1 from ⟨_,rfl⟩)
  · rw [r.off t ht,ContinuousLinearMap.zero_apply]
    exact Submodule.zero_mem _

theorem pair [DecidableEq ι] (t : Row ι) (ht : active label t) (y : F t.1) :
    ∃ x, ‖columnU r.X t x - columnV r.η t x - pack (p.inc t.1 y) 0 0‖ ≤
      γ * ‖p.inc t.1 y‖ := by
  obtain ⟨A,hA,he⟩ := r.on t ht
  exact approximate r.X r.η r.pos t A (includeColour p t.1) hA y he

theorem block_nil [FiniteDimensional ℂ K] :
    IsNilpotent (block p.S r.Z) := by
  have hz : copies r.Z ^ d = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro t
    have iter (m : ℕ) : (copies r.Z ^ m) x t = (r.Z t ^ m) (x t) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',pow_succ' (r.Z t),ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.mul_apply,copies_apply,ih]
    rw [iter,r.nil]
    rfl
  have h0 := JoinZero.nil hz hz
  have h1 := JoinZero.nil p.nilpotent h0
  exact ⟨_,h1⟩

#print axioms make
#print axioms covered
#print axioms pair
#print axioms block_nil
#print Copies
end JoinCopies
