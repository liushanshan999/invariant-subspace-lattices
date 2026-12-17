import OrbitHeadPalette

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitClosed Finset Filter
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P) (p : Scale)

def test (n : ℕ) (i : P) :=
  (lift p (a.i n) (pick (f.label n) (f.basis n) i)).toLinearMap

theorem test_at (n : ℕ) (i : P) (v : X n → ℂ) :
    f.test p n i (put p (a.i n) v) = put p (a.i n) (pick (f.label n) (f.basis n) i v) :=
  lift_put _ _ _ _

theorem miss (n : ℕ) (i : P) (I : Idl P) (hi : I.val i ≠ true) :
    ∀ x ∈ f.head p n I, f.test p n i x = 0 := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := (f.head_mem _ _ _ _).mp hx
  have hz := LinearMap.mem_ker.mp (pick_miss _ _ I i hi hv)
  rw [test_at,hz,map_zero]

theorem hit (I : Idl P) (i : P) (hi : I.val i = true) (hne : i ≠ ⊥) :
    ∀ᶠ n in atTop, ∃ x ∈ f.head p n I, f.test p n i x ≠ 0 := by
  obtain ⟨m,hm⟩ := f.full i hne
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨j,_,rfl⟩ := mem_map.mp (f.grow hn hm)
  let k : Fin (a.d n) := ⟨0,(Nat.zero_lt_one.trans a.first).trans_le (a.grow (Nat.zero_le n))⟩
  let v := f.basis n (j,k)
  refine ⟨put p (a.i n) v,⟨v,section_basis _ _ _ j hi k,rfl⟩,?_⟩
  rw [test_at]
  unfold v
  rw [pick_basis,if_pos rfl]
  intro e
  have h := congrArg (read p (a.i n)) e
  rw [read_put,map_zero] at h
  exact (f.basis n).ne_zero _ h

theorem decomp (n : ℕ) (I : Idl P) (x : Space p) :
    cut p (a.i n) x - ∑ i ∈ (f.traces n).filter (fun i => I.val i ≠ true),
      f.test p n i (cut p (a.i n) x) ∈ f.head p n I := by
  refine (f.head_mem _ _ _ _).mpr ⟨_,pick_rest _ _ I (read p (a.i n) x),?_⟩
  simp only [cut,ContinuousLinearMap.comp_apply,test_at,map_sub,map_sum,traces]

theorem test_bound (n : ℕ) (i : P) {A : ℝ} (ha : 0 ≤ A)
    (h : Good (pick (f.label n) (f.basis n) i) A) (x : Space p) :
    ‖f.test p n i x‖ ≤ A * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lift_norm p _ _ ha h) (norm_nonneg _))

#print axioms test_at
#print axioms miss
#print axioms hit
#print axioms decomp
#print axioms test_bound
end OrbitSeq.Windows.Palette
