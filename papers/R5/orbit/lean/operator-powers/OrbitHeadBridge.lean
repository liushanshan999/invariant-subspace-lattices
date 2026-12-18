import OrbitHeadJoin

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitRows OrbitRows.Splice OrbitClosed Filter
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (a : Windows X)

theorem link_start (n : ℕ) (v : X n → ℂ) : link (a.i n) (a.i n) v = v := by
  rw [← read_link supScale,read_put]

theorem link_later {n m : ℕ} (h : n ≤ m) (l : ℕ) (v : X n → ℂ) :
    link (a.i m) (a.i l) (link (a.i n) (a.i m) v) = link (a.i n) (a.i l) v := by
  rw [← read_link supScale,put_link _ _ _ (a.nested h),read_link]

namespace Palette
variable {J : ℕ → Type} [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a} (f : a.Palette J P) (p : Scale)

/-- Stronger than inclusion of ideal sections: a pure colour stays pure. -/
def PureSteps : Prop :=
  ∀ n (j : J n), ∃ k : J (n+1), f.label (n+1) k = f.label n j ∧
    (tail (f.basis n) j 0).map (link (a.i n) (a.i (n+1))) ≤ tail (f.basis (n+1)) k 0

theorem pure_link (steps : f.PureSteps) {n m : ℕ} (h : n ≤ m) (j : J n) :
    ∃ k : J m, f.label m k = f.label n j ∧
      (tail (f.basis n) j 0).map (link (a.i n) (a.i m)) ≤ tail (f.basis m) k 0 := by
  induction m, h using Nat.le_induction with
  | base =>
    refine ⟨j,rfl,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rw [a.link_start]
    exact hv
  | succ m hm ih =>
    obtain ⟨k,hk,hv⟩ := ih
    obtain ⟨l,hl,hw⟩ := steps m k
    refine ⟨l,hl.trans hk,?_⟩
    rintro _ ⟨v,hy,rfl⟩
    exact hw ⟨_,hv ⟨v,hy,rfl⟩,a.link_later hm (m+1) v⟩

theorem pure_at (steps : f.PureSteps) {n m : ℕ} (h : n ≤ m)
    (j : J n) (k : J m) (eq : f.label m k = f.label n j) :
    (tail (f.basis n) j 0).map (link (a.i n) (a.i m)) ≤ tail (f.basis m) k 0 := by
  obtain ⟨l,hl,hw⟩ := f.pure_link steps h j
  rw [(f.label m).injective (eq.trans hl.symm)]
  exact hw

theorem pure_color (steps : f.PureSteps) (i : P) (y : Space p) (hy : y ∈ f.color p i) :
    ∀ᶠ m in atTop, cut p (a.i m) y = y ∧
      ∃ k : J m, f.label m k = i ∧ read p (a.i m) y ∈ tail (f.basis m) k 0 := by
  obtain ⟨n,j,l,rfl,rfl⟩ := hy
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,hk,hv⟩ := f.pure_link steps hm j
  rw [cut,ContinuousLinearMap.comp_apply,read_link,put_link _ _ _ (a.nested hm)]
  exact ⟨rfl,k,hk,hv ⟨_,mem_tail _ _ l (Nat.zero_le _),rfl⟩⟩

#print axioms link_start
#print axioms link_later
#print axioms pure_link
#print axioms pure_at
#print axioms pure_color
end Palette
end OrbitSeq.Windows
