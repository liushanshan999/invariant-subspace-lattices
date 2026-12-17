import OrbitTriLead
import OrbitJoint

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    {d c : ℕ} {g u ε R : ℝ}
    (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (w : J → ℂ) (ρ : ℂ)
    (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

def TriGood (T V : Op X) (W : Op (X ⊕ Extra J d c)) (ρ : ℂ) (R ε : ℝ) : Prop :=
  W ^ (d*c) = 0 ∧ Good (W - paired T (refTail J d d c (fun j => d-j) ρ)) ε ∧
    Good ((R:ℂ)⁻¹ • W^c - paired V 0) (2/R)

theorem tri_good (T V : Op X) (ht : Extends b T)
    (hv : ∀ a i, V (b (a,i)) = w a • T (b (a,i))) (hR : 0 < R) (he : ε ≤ 1)
    (input : let B := fun a => (R:ℂ)*w a
             let W := triOp b B ρ hg hr hd hc hu
             W ^ (d*c) = 0 ∧ Good (W - triRef b ρ hg hr hd hc hu) ε ∧
               Good (W^c - triLead b B ρ hg hr hd hc hu) ε) :
    TriGood T V (triOp b (fun a => (R:ℂ)*w a) ρ hg hr hd hc hu) ρ R ε := by
  obtain ⟨nil,step,long⟩ := input
  rw [tri_split b ρ hg hr hd hc hu T ht] at step
  refine ⟨nil,step,?_⟩
  have p := lead_bound b (fun a => (R:ℂ)*w a) ρ hg hr hd hc hu T V ht (R:ℂ)
    (fun a i => by rw [hv,mul_smul])
  have h := long.plus p
  rw [sub_add_sub_cancel] at h
  have e := Bound.mono h (by linarith : ε+1 ≤ 2)
  let W := triOp b (fun a => (R:ℂ)*w a) ρ hg hr hd hc hu
  have aux : Good ((R:ℂ)⁻¹ • (W^c - (R:ℂ) • paired V 0)) (‖(R:ℂ)⁻¹‖ * 2) :=
    Bound.scale e _
  rwa [smul_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hR.ne'),norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hR.le,← div_eq_inv_mul] at aux

omit [Fintype X] [DecidableEq J] [DecidableEq X] in
theorem tri_change (B : J → ℂ) (v : X ⊕ Extra J d c → ℂ) :
    extend _ b b' (triOp b B ρ hg hr hd hc hu v) =
    triOp b' B ρ hg hr hd hc hu (extend _ b b' v) := by
  let Z := Extra J d c
  let S := extend Z b b'
  let l := triRow b B ρ hg hr hd hc hu
  let k := triRow b' B ρ hg hr hd hc hu
  have base (p) : S (triBasis b hd hc p) = triBasis b' hd hc p := by
    rw [triBasis,triBasis,Basis.reindex_apply,Basis.reindex_apply,extend_basis]
  have atoms (a z : J) (j i : ℕ) : S ((l a).atom z j i) = (k a).atom z j i := by
    rw [atom,atom]
    split
    · split
      · apply base
      · exact map_zero _
    · exact map_zero _
  have heads (a z : J) (j i : ℕ) : S ((l a).h z j i) = (k a).h z j i := by
    induction j generalizing i with
    | zero =>
      rw [Layout.h,Layout.h]
      simp only [apply_ite S,map_smul,atoms]
      rfl
    | succ j ih =>
      rw [Layout.h,Layout.h]
      simp only [apply_ite S,map_smul,map_add,ih,atoms]
      rfl
  suffices S.toLinearMap.comp (mix (triBasis b hd hc) l) =
      (mix (triBasis b' hd hc) k).comp S.toLinearMap from LinearMap.congr_fun this v
  apply (triBasis b hd hc).ext
  intro p
  change S (mix (triBasis b hd hc) l (triBasis b hd hc p)) =
    mix (triBasis b' hd hc) k (S (triBasis b hd hc p))
  rw [base,mix,mix,Basis.constr_basis,Basis.constr_basis,coupled_Y _ _ S (heads p.1),base]

#print axioms tri_good
#print axioms tri_change
end OrbitRows.Build
