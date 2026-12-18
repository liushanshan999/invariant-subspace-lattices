import OrbitTriJoint
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Layout
open Module Submodule
variable {J E : Type} [Fintype J] [AddCommGroup E] [Module ℂ E] {d c : ℕ}
    (b : Basis (J × Fin d × Fin c) ℂ E) (l : J → Layout J E d c)
    (hb : ∀ a, (l a).base = b)

def stream (p : J × Fin (d*c)) := (mix b l ^ p.2.val) ((l p.1).h p.1 0 0)

include hb
theorem stream_at (a : J) (j : Fin d) (i : Fin c) :
    stream b l (a,finProdFinEquiv (j,i)) = (l a).h a j.val i.val := by
  change (mix b l ^ (i.val+c*j.val)) ((l a).h a 0 0) = _
  rw [mix_power b l hb a _ ((Nat.zero_le _).trans_lt j.isLt) ((Nat.zero_le _).trans_lt i.isLt),
    add_comm,mul_comm]
  exact (l a).orbit a j.isLt i.isLt

theorem stream_span : ⊤ ≤ span ℂ (Set.range (stream b l)) := by
  let V := span ℂ (Set.range (stream b l))
  have mem (a : J) (j i : ℕ) (hj : j < d) (hi : i < c) : (l a).h a j i ∈ V :=
    subset_span ⟨_,stream_at b l hb a ⟨j,hj⟩ ⟨i,hi⟩⟩
  rw [← b.span_eq]
  apply span_le.mpr
  rintro _ ⟨⟨a,⟨j,hj⟩,⟨i,hi⟩⟩,rfl⟩
  change b (a,⟨j,hj⟩,⟨i,hi⟩) ∈ V
  rw [← show (l a).atom a j i = b (a,⟨j,hj⟩,⟨i,hi⟩) by rw [atom,dif_pos hj,dif_pos hi,hb]]
  have h := mem a j i hj hi
  by_cases hw : i < (l a).width j
  · cases j with
    | zero => rwa [Layout.h,if_pos hw] at h
    | succ j =>
      have room := (l a).room (j+1)
      have e := V.sub_mem h (V.add_mem (V.smul_mem (l a).A (mem a j i (by omega) hi))
        (V.smul_mem (l a).B (mem a j (i+1) (by omega) (by omega))))
      rw [(l a).head a hw] at e
      simpa only [inv_smul_smul₀ ((l a).hg j)] using V.smul_mem ((l a).g j)⁻¹ e
  rw [(l a).gap a (not_lt.mp hw)] at h
  have hn := mul_ne_zero (l a).hu (pow_ne_zero i (l a).hρ)
  simpa only [inv_smul_smul₀ hn] using V.smul_mem ((l a).u*(l a).ρ^i)⁻¹ h

def flat (hb : ∀ a, (l a).base = b) : Basis (J × Fin (d*c)) ℂ E :=
  basisOfTopLeSpanOfCardEqFinrank (stream b l) (stream_span b l hb)
    (by rw [finrank_eq_card_basis b]; simp)

theorem flat_at (p : J × Fin (d*c)) : flat b l hb p = stream b l p := by
  rw [flat,coe_basisOfTopLeSpanOfCardEqFinrank]

#print axioms stream_at
#print axioms stream_span
#print axioms flat_at
end OrbitRows.Layout

namespace OrbitRows.Build
open Layout Module
variable {J X : Type} [Fintype J] {d c : ℕ}
    (b : Basis (J × Fin d × Fin c) ℂ (X → ℂ)) (l : J → Layout J (X → ℂ) d c)
    (hb : ∀ a, (l a).base = b)

theorem flat_shift (hd : 0 < d) : Extends (flat b l hb) (mix b l) := by
  intro a i
  rw [flat_at,stream]
  change mix b l ((mix b l ^ i.val) ((l a).h a 0 0)) = _
  rw [← Module.End.mul_apply,← pow_succ']
  split
  · rw [flat_at]; rfl
  · rw [show i.val+1 = d*c by omega,mix_nil b l hb hd]; rfl

variable (f : Basis (J × Fin d) ℂ (X → ℂ)) (B : J → ℂ) (ρ : ℂ)
    {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hd : 0 < d) (hc : d+2 < c) (hu : 0 < u)

def rows := flat (triBasis f hd hc) (triRow f B ρ hg hr hd hc hu) (fun _ => rfl)

theorem rows_old (a : J) (i : Fin d) :
    rows f B ρ hg hr hd hc hu (a,finProdFinEquiv (⟨0,hd⟩,⟨i.val,by omega⟩)) =
      includeOld X _ (f (a,i)) := by
  rw [rows,flat_at,stream_at (triBasis f hd hc) (triRow f B ρ hg hr hd hc hu)
    (fun _ => rfl),include_basis]
  exact retains f (triangle d (B a)) (g:ℂ) ρ (Complex.ofReal_ne_zero.mpr hg.ne') hr hd hc hu a i

#print axioms flat_shift
#print axioms rows_old
end OrbitRows.Build
