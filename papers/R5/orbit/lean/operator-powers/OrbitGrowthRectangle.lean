import OrbitGrowthPhysical
import OrbitRefPowerTransfer

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Layout Build OrbitInsert Submodule
variable {J X : Type} [Fintype J] {m c d : ℕ}
    (l : Layout J (X → ℂ) m c)

def strip := flat l.base (fun _ => l) (fun _ => rfl)

theorem strip_at (a : J) (j : Fin m) (i : Fin c) :
    strip l (a,finProdFinEquiv (j,i)) = l.h a j.val i.val := by
  rw [strip,flat_at]
  exact stream_at l.base (fun _ => l) (fun _ => rfl) a j i

theorem strip_shift (hm : 0 < m) : Extends (strip l) l.Y := by
  have eq : mix l.base (fun _ => l) = l.Y := by
    apply l.base.ext
    intro p
    rw [mix,Basis.constr_basis]
  rw [← eq]
  exact Build.flat_shift l.base (fun _ => l) (fun _ => rfl) hm

variable (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (n : ℕ) {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

theorem strip_change (p : J × Fin ((n+2)*c)) :
    extend _ b b' (strip (geometric b A B ρ n hg hr hc hu) p) =
      strip (geometric b' A B ρ n hg hr hc hu) p := by
  obtain ⟨a,i⟩ := p
  obtain ⟨⟨j,k⟩,rfl⟩ := (@finProdFinEquiv (n+2) c).surjective i
  rw [strip_at,strip_at,change_h]

theorem strip_include (a : J) :
    (tail b a 0).map (includeOld X (Fresh J d (n+2) c)) ≤
      tail (strip (geometric b A B ρ n hg hr hc hu)) a 0 := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  let L := geometric b A B ρ n hg hr hc hu
  have hit : L.h a 0 i.val = includeOld X _ (b (a,i)) := by
    rw [Layout.h,if_pos (show i.val < L.width 0 from i.isLt)]
    exact old_atom b A B ρ hg hr hc hu n a i
  have e := strip_at L a ⟨0,by omega⟩ ⟨i.val,by omega⟩
  change includeOld X _ (b (a,i)) ∈ tail (strip L) a 0
  rw [← hit,← e]
  exact mem_tail _ _ _ (Nat.zero_le _)

#print axioms strip_at
#print axioms strip_shift
#print axioms strip_change
#print axioms strip_include
end OrbitRows.Splice.Geo.Growth
