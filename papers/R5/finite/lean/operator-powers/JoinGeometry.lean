import JoinCopies
import JoinGrouping
import JoinGraphCut

set_option autoImplicit false
noncomputable section
namespace JoinGeometry
open JoinCopies JoinGraph JoinLayer JoinGrouping JoinWindow JoinSmallCopy

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}
  {L : Type} [SemilatticeSup L] (p : Layer F K d) (label : ι → L)
  {α β γ : ℝ}

def incl : K →ₗᵢ[ℂ] Ambient K ι d where
  toFun x := pack x 0 0
  map_add' _ _ := Prod.ext rfl (Prod.ext (zero_add _).symm (zero_add _).symm)
  map_smul' a _ := Prod.ext rfl (Prod.ext (smul_zero a).symm (smul_zero a).symm)
  norm_map' x := WithLp.norm_toLp_fst 2 K (WithLp 2 (R (Model d) (Row ι) × R (Model d) (Row ι))) x

def width (ι : Type) [Fintype ι] (d : ℕ) :=
  d + 2 * (Fintype.card ι)^2 * Module.finrank ℂ (Model d)

def below (label : ι → L) (i : ι) (a : L) := label i ≤ a

variable [FiniteDimensional ℂ K] {p label} (r : Copies p label α β γ)

abbrev New (i : ι) := ↥(space p r.X r.η r.pos i)

def back (a : L) : Ambient K ι d →L[ℂ] K :=
  JoinGraphCut.D r.X (fun t => label t.2.1 ≤ a) (fun t => label t.2.2 ≤ a)

theorem corrected (a : L) :
    ‖back r a‖ ≤ 1 + β ∧ (∀ x, back r a (incl x) = x) ∧
    ∀ i, label i ≤ a → ∀ z ∈ space p r.X r.η r.pos i,
      back r a z ∈ cut p (below label) a := by
  refine ⟨(JoinGraphCut.bound _ _ _).trans (by gcongr; exact r.total),
    JoinGraphCut.fixed _ _ _,?_⟩
  rintro i hi _ ⟨x,⟨hx,hu,hv⟩,rfl⟩
  refine JoinGraphCut.back r.X (fun t => label t.2.1 ≤ a) (fun t => label t.2.2 ≤ a)
    r.η r.pos _ (covered r a) x ?_ ?_ ?_
  · exact (le_iSup₂ (f := fun j (_ : label j ≤ a) => colour p j) i hi :
      colour p i ≤ cut p (below label) a) hx
  · exact fun t ht => hu t fun e => ht (show label t.2.1 ≤ a by rw [e]; exact hi)
  · exact fun t ht => hv t fun e => ht (show label t.2.2 ≤ a by rw [e]; exact hi)

theorem columns [DecidableEq ι] (i b c : ι) (hi : label i ≤ label b ⊔ label c)
    (x : K) (hx : x ∈ colour p i) :
    ∃ u e : Ambient K ι d, incl x + u ∈ space p r.X r.η r.pos b ∧
      -(u+e) ∈ space p r.X r.η r.pos c ∧ ‖e‖ ≤ γ * ‖x‖ := by
  obtain ⟨y,rfl⟩ := hx
  let t : Row ι := (i,b,c)
  obtain ⟨w,hw⟩ := pair r t hi y
  let u := columnU r.X t w - incl (p.inc i y)
  refine ⟨u,columnV r.η t w - u,?_,?_,?_⟩
  · change incl (p.inc i y) + (columnU r.X t w - incl (p.inc i y)) ∈ _
    rw [add_sub_cancel]
    exact u_mem p r.X r.η r.pos t w
  · rw [add_sub_cancel]
    exact Submodule.neg_mem _ (v_mem p r.X r.η r.pos t w)
  · rw [norm_sub_rev,show u - columnV r.η t w =
        columnU r.X t w - columnV r.η t w - incl (p.inc i y) from sub_right_comm _ _ _]
    exact hw

variable [∀ i, FiniteDimensional ℂ (F i)]

private theorem rebuild (A : ι → Submodule ℂ K)
    (s : JoinRechain.Decomp (fun i => ↥(A i)) K d) (T U : K →L[ℂ] K)
    (hr : ∀ i, LinearMap.range (s.inc i).toLinearMap = A i)
    (hs : ∀ i, JoinLimit.Invariant T (A i))
    (ht : ‖T‖ < 1) (hn : IsNilpotent T) (ha : 0 < α) (he : ‖T-U‖ ≤ α) :
    ∃ q : Layer (fun i => ↥(A i)) K d, (∀ i, colour q i = A i) ∧ ‖q.S-U‖ < 2*α := by
  obtain ⟨q,hq,_,herr⟩ := s.rechain T ht hn (fun i => by rw [hr i]; exact hs i) ha
  refine ⟨q,fun i => ?_,(norm_sub_le_norm_sub_add_norm_sub q.S T U).trans_lt ?_⟩
  · unfold colour
    rw [hq,hr]
  · rw [two_mul]
    exact add_lt_add_of_lt_of_le herr he

omit [∀ i, FiniteDimensional ℂ (F i)] in
private theorem narrow (ha' : α < 1) : ‖block p.S r.Z‖ < 1 :=
  (block_bound p.S r.Z (le_max_left _ α) (fun t =>
    (r.small t).trans (le_max_right _ _))).trans_lt (max_lt p.strict ha')

theorem chain (ha : 0 < α) (ha' : α < 1) :
    ∃ q : Layer (New r) (Ambient K ι d) (width ι d),
      (∀ i, colour q i = space p r.X r.η r.pos i) ∧
      ‖q.S - zeroExtend (K := K) (E := Model d) (σ := Row ι) p.S‖ < 2*α := by
  classical
  letI : FiniteDimensional ℂ (Ambient K ι d) := JoinGraph.finite
  exact rebuild (K := Ambient K ι d) (d := width ι d)
    (space p r.X r.η r.pos) (decomp p r.X r.η r.pos)
    (block p.S r.Z) (zeroExtend (K := K) (E := Model d) (σ := Row ι) p.S)
    (range_inc p r.X r.η r.pos) (stable p r.X r.η r.pos r.Z r.matchOp)
    (narrow r ha') (block_nil r) ha (block_close p.S r.Z ha.le r.small)

#print axioms corrected
#print axioms columns
#print axioms chain
#check @chain
end JoinGeometry
