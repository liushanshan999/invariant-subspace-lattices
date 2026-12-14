import JoinNode
import JoinBudget

set_option autoImplicit false
noncomputable section
namespace JoinSpatial
open JoinNode JoinWindow JoinLimit JoinBudget

abbrev Idx (L : Type) [LE L] [OrderBot L] := {i : L // i ≠ ⊥}

variable {L : Type} [SemilatticeSup L] [OrderBot L] [Fintype L] [DecidableEq L]
  (p : ℕ → Node (Idx L))
  (j : ∀ n, (p n).K →ₗᵢ[ℂ] (p (n+1)).K)
  (e : ∀ n, (p n).K →ₗᵢ[ℂ] H)
  (compat : ∀ n x, e (n+1) (j n x) = e n x)
  (rise : ∀ n, (p n).d < (p (n+1)).d)
  (grow : ∀ n, Preserves (p n) (p (n+1)) Subtype.val (j n) (β n))
  (often : ∀ m, ∃ n ≥ m, Pairs (p n) (p (n+1)) Subtype.val (j n) (tol n))

def A (n : ℕ) (i : L) : Space :=
  if hi : i = ⊥ then ⊥ else (colour (p n).p ⟨i,hi⟩).map (e n).toLinearMap

def M (n : ℕ) (a : L) : Space :=
  (cut (p n).p (below Subtype.val) a).map (e n).toLinearMap

theorem image (n : ℕ) (i : Idx L) :
    A p e n i.val = (colour (p n).p i).map (e n).toLinearMap :=
  dif_neg i.property

theorem bottom (n : ℕ) : A p e n ⊥ = ⊥ := dif_pos rfl

theorem inside (n : ℕ) (i : L) : A p e n i ≤ LinearMap.range (e n).toLinearMap := by
  by_cases hi : i = ⊥
  · rw [hi,bottom]
    exact bot_le
  rw [image p e n ⟨i,hi⟩]
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem lower (n : ℕ) (a : L) : A p e n a ≤ M p e n a := by
  by_cases ha : a = ⊥
  · rw [ha,bottom]
    exact bot_le
  rw [image p e n ⟨a,ha⟩]
  exact Submodule.map_mono
    (le_iSup₂ (f := fun i : Idx L => fun _ : i.val ≤ a => colour (p n).p i) ⟨a,ha⟩ le_rfl)

theorem direct (n : ℕ) (i a : L) (h : ¬i ≤ a) (x : H) (hx : x ∈ A p e n i)
    (hy : x ∈ M p e n a) : x = 0 := by
  let t : Idx L := ⟨i,fun hi => h (hi ▸ bot_le)⟩
  have sub : cut (p n).p (below Subtype.val) a ≤ LinearMap.ker ((p n).p.proj t).toLinearMap := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    rintro _ ⟨z,rfl⟩
    exact (p n).p.diff t s (fun hts => h (show t.val ≤ a by rw [hts]; exact hs)) z
  rw [image p e n t] at hx
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := hx
  obtain ⟨y,hy,he⟩ := hy
  have eq : y = (p n).p.inc t z := (e n).injective he
  have hz : (p n).p.proj t y = 0 := sub hy
  rw [eq,(p n).p.same] at hz
  change e n ((p n).p.inc t z) = 0
  rw [hz,map_zero,map_zero]

include rise in
theorem size (i : L) (hi : i ≠ ⊥) (D : ℕ) : ∃ n, D < Module.finrank ℂ (A p e n i) := by
  let t : Idx L := ⟨i,hi⟩
  have bound (n : ℕ) : n ≤ (p n).d := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (rise n))
  have inj (n : ℕ) : Function.Injective ((p n).p.inc t).toLinearMap := by
    exact Function.LeftInverse.injective (show Function.LeftInverse ((p n).p.proj t)
      ((p n).p.inc t).toLinearMap from (p n).p.same t)
  have comp (n : ℕ) : Function.Injective ((e n).toLinearMap.comp ((p n).p.inc t).toLinearMap) :=
    fun _ _ h => inj n ((e n).injective h)
  refine ⟨D+1,?_⟩
  rw [image p e (D+1) t,colour,← LinearMap.range_comp,
    LinearMap.finrank_range_of_inj (comp (D+1)), (p (D+1)).p.dim]
  exact bound (D+1)

include compat in
theorem inc : Monotone (fun n => LinearMap.range (e n).toLinearMap) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x,rfl⟩
  exact ⟨j n x,compat n x⟩

include compat grow in
theorem increase : Monotone (A p e) := by
  apply monotone_nat_of_le_succ
  intro n i
  by_cases hi : i = ⊥
  · rw [hi,bottom]
    exact bot_le
  let t : Idx L := ⟨i,hi⟩
  rw [image p e n t,image p e (n+1) t]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨j n x,(grow n).grow t x hx,compat n x⟩

include compat grow in
theorem advance (a : L) : Monotone (fun n => M p e n a) := by
  apply monotone_nat_of_le_succ
  intro n
  have sub : cut (p n).p (below Subtype.val) a ≤
      (cut (p (n+1)).p (below Subtype.val) a).comap (j n).toLinearMap := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro x hx
    exact (le_iSup₂ (f := fun s : Idx L => fun _ : s.val ≤ a => colour (p (n+1)).p s) i hi :
      colour (p (n+1)).p i ≤ cut (p (n+1)).p (below Subtype.val) a) ((grow n).grow i x hx)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨j n x,sub hx,compat n x⟩

include compat grow often in
theorem columns (i b c : L) (hi : i ≤ b ⊔ c) (iz : i ≠ ⊥) (bz : b ≠ ⊥) (cz : c ≠ ⊥) :
    Columns (fun n => A p e n i) (fun n => A p e n b) (fun n => A p e n c) := by
  constructor
  intro n x hx k hk
  obtain ⟨m,hm,hpair⟩ := often k
  have hv : x ∈ A p e m i := increase p j e compat grow (hk.trans hm) i hx
  rw [image p e m ⟨i,iz⟩] at hv
  obtain ⟨v,hv,rfl⟩ := hv
  obtain ⟨u,z,hu,hz,he⟩ := hpair ⟨i,iz⟩ ⟨b,bz⟩ ⟨c,cz⟩ hi v hv
  refine ⟨m+1,e (m+1) u,e (m+1) z,?_,?_,?_⟩
  · rw [image p e (m+1) ⟨b,bz⟩]
    refine ⟨_,hu,?_⟩
    change e (m+1) (j m v + u) = e m v + e (m+1) u
    rw [map_add,compat]
  · rw [image p e (m+1) ⟨c,cz⟩]
    refine ⟨_,hz,?_⟩
    change e (m+1) (-(u + z)) = -(e (m+1) u + e (m+1) z)
    rw [map_neg,map_add]
  · change ‖e (m+1) z‖ ≤ ‖e m v‖ / ((k:ℝ)+1)
    rw [(e (m+1)).norm_map,(e m).norm_map]
    refine he.trans ((mul_le_mul_of_nonneg_right (tol_anti hm) (norm_nonneg v)).trans ?_)
    rw [tol,one_div,mul_comm,div_eq_mul_inv]

#print axioms image
#print axioms bottom
#print axioms inside
#print axioms lower
#print axioms direct
#print axioms size
#print axioms inc
#print axioms increase
#print axioms advance
#print axioms columns
end JoinSpatial
