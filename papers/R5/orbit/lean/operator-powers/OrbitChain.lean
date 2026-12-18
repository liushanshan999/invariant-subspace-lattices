import OrbitRows
import Mathlib.LinearAlgebra.Dimension.DivisionRing

set_option autoImplicit false
noncomputable section
namespace OrbitRows
open Module Submodule Finset

/-- `width j = d-j` gives the triangular heads with `A = 0` in (5);
`width j = d` gives the rectangular heads in (8). The initial basis
consists of the old chains and all the fresh coordinate vectors. -/
structure Layout (J E : Type*) [AddCommGroup E] [Module ℂ E] (m c : ℕ) where
  base : Basis (J × Fin m × Fin c) ℂ E
  width : ℕ → ℕ
  room : ∀ j, width j + 2 < c
  A : ℂ
  B : ℂ
  g : ℕ → ℂ
  u : ℂ
  ρ : ℂ
  hg : ∀ j, g j ≠ 0
  hu : u ≠ 0
  hρ : ρ ≠ 0

namespace Layout
variable {J E : Type*} [AddCommGroup E] [Module ℂ E] {m c : ℕ} (l : Layout J E m c)

def atom (a : J) (j i : ℕ) : E :=
  if hj : j < m then
    if hi : i < c then l.base (a, ⟨j,hj⟩, ⟨i,hi⟩) else 0
  else 0

def h (a : J) : ℕ → ℕ → E
  | 0, i => if i < l.width 0 then l.atom a 0 i else (l.u*l.ρ^i) • l.atom a 0 i
  | j+1, i => if i < l.width (j+1) then
      (l.A • h a j i + l.B • h a j (i+1)) + l.g j • l.atom a (j+1) i
    else (l.u*l.ρ^i) • l.atom a (j+1) i

def grid (p : J × Fin m × Fin c) : E := l.h p.1 p.2.1.val p.2.2.val

theorem gap (a : J) {j i : ℕ} (hi : l.width j ≤ i) :
    l.h a j i = (l.u*l.ρ^i) • l.atom a j i := by
  cases j <;> rw [h, if_neg (not_lt_of_ge hi)]

theorem head (a : J) {j i : ℕ} (hi : i < l.width (j+1)) :
    l.h a (j+1) i - (l.A • l.h a j i + l.B • l.h a j (i+1)) =
      l.g j • l.atom a (j+1) i := by
  rw [h, if_pos hi, add_sub_cancel_left]

theorem spanning : ⊤ ≤ span ℂ (Set.range l.grid) := by
  let V := span ℂ (Set.range l.grid)
  have mem (a : J) (j i : ℕ) (hj : j < m) (hi : i < c) : l.h a j i ∈ V :=
    subset_span ⟨(a, ⟨j,hj⟩, ⟨i,hi⟩), rfl⟩
  rw [← l.base.span_eq]
  apply span_le.mpr
  rintro _ ⟨⟨a,⟨j,hj⟩,⟨i,hi⟩⟩,rfl⟩
  change l.base (a, ⟨j,hj⟩, ⟨i,hi⟩) ∈ V
  rw [← show l.atom a j i = l.base (a, ⟨j,hj⟩, ⟨i,hi⟩) by simp [atom, hj, hi]]
  have hu := mem a j i hj hi
  by_cases hw : i < l.width j
  · cases j with
    | zero => rwa [h, if_pos hw] at hu
    | succ j =>
      have room := l.room (j+1)
      have ht := V.sub_mem hu (V.add_mem (V.smul_mem l.A (mem a j i (by omega) hi))
        (V.smul_mem l.B (mem a j (i+1) (by omega) (by omega))))
      rw [l.head a hw] at ht
      simpa only [inv_smul_smul₀ (l.hg j)] using V.smul_mem (l.g j)⁻¹ ht
  rw [l.gap a (not_lt.mp hw)] at hu
  have ht := mul_ne_zero l.hu (pow_ne_zero i l.hρ)
  simpa only [inv_smul_smul₀ ht] using V.smul_mem (l.u*l.ρ^i)⁻¹ hu

variable [Fintype J]

def chain : Basis (J × Fin m × Fin c) ℂ E :=
  basisOfTopLeSpanOfCardEqFinrank l.grid l.spanning (finrank_eq_card_basis l.base).symm

theorem chain_eq (p : J × Fin m × Fin c) : l.chain p = l.grid p := by
  rw [chain, coe_basisOfTopLeSpanOfCardEqFinrank]

def next (p : J × Fin m × Fin c) : E :=
  if p.2.2.val+1 < c then l.h p.1 p.2.1.val (p.2.2.val+1)
  else if p.2.1.val+1 < m then l.h p.1 (p.2.1.val+1) 0 else 0

def Y : Module.End ℂ E := l.chain.constr ℂ l.next

theorem shift (a : J) {j i : ℕ} (hj : j < m) (hi : i < c) :
    l.Y (l.h a j i) =
      if i+1 < c then l.h a j (i+1) else if j+1 < m then l.h a (j+1) 0 else 0 := by
  let p : J × Fin m × Fin c := (a, ⟨j,hj⟩, ⟨i,hi⟩)
  change l.Y (l.grid p) = l.next p
  rw [← l.chain_eq]
  exact l.chain.constr_basis ℂ l.next p

theorem along (a : J) {j i : ℕ} (hj : j < m) (hi : i < c) :
    (l.Y ^ i) (l.h a j 0) = l.h a j i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), l.shift a hj (by omega), if_pos hi]

theorem wrap (a : J) {j : ℕ} (hj : j < m) :
    (l.Y ^ c) (l.h a j 0) = if j+1 < m then l.h a (j+1) 0 else 0 := by
  have room := l.room j
  rw [show l.Y ^ c = l.Y * l.Y ^ (c-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
    Module.End.mul_apply, l.along a hj (by omega), l.shift a hj (by omega), if_neg (by omega)]

theorem start (a : J) {j : ℕ} (hj : j < m) :
    (l.Y ^ (j*c)) (l.h a 0 0) = l.h a j 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, add_comm, pow_add, Module.End.mul_apply, ih (by omega),
      l.wrap a (by omega), if_pos hj]

theorem orbit (a : J) {j i : ℕ} (hj : j < m) (hi : i < c) :
    row l.Y (l.h a 0 0) c j i = l.h a j i := by
  rw [row, add_comm, pow_add, Module.End.mul_apply, l.start a hj, l.along a hj hi]

theorem stop (a : J) (hm : 0 < m) :
    (l.Y ^ (m*c)) (l.h a 0 0) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_mul, add_comm, pow_add, Module.End.mul_apply, l.start a (by omega),
    l.wrap a (by omega), if_neg (by omega)]

theorem nil (hm : 0 < m) : l.Y ^ (m*c) = 0 := by
  apply l.chain.ext
  rintro ⟨a, j, i⟩
  rw [l.chain_eq, grid]
  change (l.Y ^ (m*c)) (l.h a j.val i.val) = 0
  rw [← l.orbit a j.isLt i.isLt, row, ← Module.End.mul_apply, ← pow_add, add_comm,
    pow_add, Module.End.mul_apply, l.stop a hm, map_zero]

/-- The head and gap are independent truncated shifts in the reference.
On row zero the head shift is the given old chain. -/
def ref (p : J × Fin m × Fin c) : E :=
  let j := p.2.1.val
  let i := p.2.2.val
  if i < l.width j then
    if i+1 < l.width j then l.atom p.1 j (i+1) else 0
  else if i+1 < c then l.ρ • l.atom p.1 j (i+1) else 0

def D : Module.End ℂ E := l.base.constr ℂ l.ref

omit [Fintype J] in
theorem ref_at (a : J) {j i : ℕ} (hj : j < m) (hi : i < c) :
    l.D (l.atom a j i) = if i < l.width j then
      if i+1 < l.width j then l.atom a j (i+1) else 0
    else if i+1 < c then l.ρ • l.atom a j (i+1) else 0 := by
  let p : J × Fin m × Fin c := (a, ⟨j,hj⟩, ⟨i,hi⟩)
  rw [atom, dif_pos hj, dif_pos hi]
  exact l.base.constr_basis ℂ l.ref p

theorem head_shift (a : J) {j i : ℕ} (hj : j+1 < m) (hi : i < l.width (j+1)) :
    l.g j • l.Y (l.atom a (j+1) i) =
      l.h a (j+1) (i+1) - (l.A • l.h a j (i+1) + l.B • l.h a j (i+2)) := by
  have room := l.room (j+1)
  rw [← map_smul, ← l.head a hi, map_sub, map_add, map_smul, map_smul,
    l.shift a hj (by omega), l.shift a (j := j) (i := i) (by omega) (by omega),
    l.shift a (j := j) (i := i+1) (by omega) (by omega),
    if_pos (by omega), if_pos (by omega), if_pos (by omega)]

theorem head_inside (a : J) {j i : ℕ} (hj : j < m) (hi : i+1 < l.width j) :
    (l.Y-l.D) (l.atom a j i) = 0 := by
  have room := l.room j
  rw [LinearMap.sub_apply, l.ref_at a hj (by omega), if_pos (by omega), if_pos hi,
    sub_eq_zero]
  cases j with
  | zero =>
    have hh := l.shift a hj (i := i) (by omega)
    rwa [if_pos (by omega), h, h, if_pos (by omega), if_pos hi] at hh
  | succ j =>
    apply smul_right_injective E (l.hg j)
    dsimp only
    rw [l.head_shift a hj (by omega), l.head a hi]

theorem old_edge (a : J) {i : ℕ} (hm : 0 < m) (hi : i+1 = l.width 0) :
    (l.Y-l.D) (l.atom a 0 i) = l.h a 0 (i+1) := by
  have room := l.room 0
  rw [LinearMap.sub_apply, l.ref_at a hm (by omega), if_pos (by omega), if_neg (by omega),
    sub_zero]
  have hh := l.shift a hm (i := i) (by omega)
  rwa [if_pos (by omega), h, if_pos (by omega)] at hh

theorem head_edge (a : J) {j i : ℕ} (hj : j+1 < m) (hi : i+1 = l.width (j+1)) :
    (l.Y-l.D) (l.atom a (j+1) i) =
      (l.g j)⁻¹ • (l.h a (j+1) (i+1) -
        (l.A • l.h a j (i+1) + l.B • l.h a j (i+2))) := by
  have room := l.room (j+1)
  rw [LinearMap.sub_apply, l.ref_at a hj (by omega), if_pos (by omega), if_neg (by omega),
    sub_zero, ← l.head_shift a hj (by omega), inv_smul_smul₀ (l.hg j)]

theorem gap_inside (a : J) {j i : ℕ} (hj : j < m) (hw : l.width j ≤ i) (hi : i+1 < c) :
    (l.Y-l.D) (l.atom a j i) = 0 := by
  rw [LinearMap.sub_apply, l.ref_at a hj (by omega), if_neg (by omega), if_pos hi, sub_eq_zero]
  have h' := l.shift a hj (i := i) (by omega)
  rw [if_pos hi, l.gap a hw, l.gap a (j := j) (i := i+1) (by omega),
    map_smul, pow_succ, ← mul_assoc, mul_smul (l.u*l.ρ^i)] at h'
  exact smul_right_injective E (mul_ne_zero l.hu (pow_ne_zero i l.hρ)) h'

theorem gap_edge (a : J) {j i : ℕ} (hj : j < m) (hi : i+1 = c) :
    (l.Y-l.D) (l.atom a j i) = (l.u*l.ρ^i)⁻¹ •
      (if j+1 < m then l.h a (j+1) 0 else 0) := by
  have room := l.room j
  have h' := l.shift a hj (i := i) (by omega)
  rw [if_neg (by omega), l.gap a (j := j) (i := i) (by omega), map_smul] at h'
  rw [LinearMap.sub_apply, l.ref_at a hj (by omega), if_neg (by omega), if_neg (by omega),
    sub_zero, ← h', inv_smul_smul₀ (mul_ne_zero l.hu (pow_ne_zero i l.hρ))]

end Layout

section Boundary
variable {I X : Type*} [Fintype X]

def mass (v : X → ℂ) := ∑ x, ‖v x‖

theorem mass_zero : mass (0 : X → ℂ) = 0 := by simp [mass]

theorem mass_smul (z : ℂ) (v : X → ℂ) : mass (z • v) = ‖z‖*mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_sum]

theorem mass_triangle (v w : X → ℂ) : mass (v - w) ≤ mass v + mass w := by
  rw [mass, mass, mass, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_sub_le _ _

theorem mass_plus (v w : X → ℂ) : mass (v + w) ≤ mass v + mass w := by
  rw [mass, mass, mass, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

variable [DecidableEq X]
def unitCol (i x : X) : ℂ := if x = i then 1 else 0

/-- A varying ambient dimension is harmless: only the rows of the
inverse basis at the exceptional columns enter the sum. -/
def price (b : Basis I ℂ (X → ℂ)) (i : I) : ℝ := ∑ x, ‖b.repr (unitCol x) i‖

theorem price_nonneg (b : Basis I ℂ (X → ℂ)) (i : I) : 0 ≤ price b i :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem basis_budget [Fintype I] (b : Basis I ℂ (X → ℂ)) (F : Op X) :
    Good F (∑ i, price b i * mass (F (b i))) := by
  have entry (x y : X) : ‖columns F x y‖ ≤ ∑ i, ‖b.repr (unitCol x) i‖ * ‖F (b i) y‖ := by
    change ‖F (unitCol x) y‖ ≤ _
    conv_lhs => rw [← b.sum_repr (unitCol x)]
    rw [map_sum, Finset.sum_apply]
    apply (norm_sum_le _ _).trans
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, le_refl]
  constructor
  · intro x
    apply (sum_le_sum fun y _ => entry x y).trans
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (fun t _ => norm_nonneg (b.repr (unitCol t) i)) (mem_univ x))
      (sum_nonneg fun _ _ => norm_nonneg _)
  intro y
  apply (sum_le_sum fun x _ => entry x y).trans
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun t _ => norm_nonneg (F (b i) t)) (mem_univ y)) (price_nonneg b i)

end Boundary

namespace Layout
variable {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X] {m c : ℕ}
    (l : Layout J (X → ℂ) m c)

/-- At most one head edge and one gap edge per row, independently of `c`. -/
theorem row_budget (a : J) (j : Fin m) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (headBill : ∀ i : Fin c, i.val+1 = l.width j.val →
      price l.base (a,j,i) * mass ((l.Y-l.D) (l.atom a j.val i.val)) ≤ r)
    (gapBill : ∀ i : Fin c, i.val+1 = c →
      price l.base (a,j,i) * mass ((l.Y-l.D) (l.atom a j.val i.val)) ≤ s) :
    ∑ i : Fin c, price l.base (a,j,i) * mass ((l.Y-l.D) (l.base (a,j,i))) ≤ r+s := by
  have room := l.room j.val
  let headPos : Fin c := ⟨l.width j.val - 1, by omega⟩
  let gapPos : Fin c := ⟨c-1, by omega⟩
  have right : r+s = ∑ i : Fin c, ((if i = headPos then r else 0) +
      (if i = gapPos then s else 0)) := by simp [sum_add_distrib]
  rw [right]
  refine sum_le_sum fun i _ => ?_
  rw [← show l.atom a j.val i.val = l.base (a,j,i) by simp [atom, j.isLt, i.isLt]]
  have hn : 0 ≤ (if i = headPos then r else 0) := by split <;> first | assumption | exact le_rfl
  have hn' : 0 ≤ (if i = gapPos then s else 0) := by split <;> first | assumption | exact le_rfl
  by_cases h : i.val+1 = l.width j.val
  · refine (headBill i h).trans ?_
    rw [if_pos (show i = headPos by apply Fin.ext; simp only [headPos]; omega)]
    exact le_add_of_nonneg_right hn'
  by_cases h' : i.val+1 = c
  · refine (gapBill i h').trans ?_
    rw [if_pos (show i = gapPos by apply Fin.ext; simp only [gapPos]; omega)]
    exact le_add_of_nonneg_left hn
  have hz : (l.Y-l.D) (l.atom a j.val i.val) = 0 := by
    by_cases hi : i.val < l.width j.val
    · exact l.head_inside a j.isLt (by omega)
    exact l.gap_inside a j.isLt (by omega) (by omega)
  rw [hz, mass_zero, mul_zero]
  exact add_nonneg hn hn'

theorem step_bound {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (headBill : ∀ a : J, ∀ j : Fin m, ∀ i : Fin c, i.val+1 = l.width j.val →
      price l.base (a,j,i) * mass ((l.Y-l.D) (l.atom a j.val i.val)) ≤ r)
    (gapBill : ∀ a : J, ∀ j : Fin m, ∀ i : Fin c, i.val+1 = c →
      price l.base (a,j,i) * mass ((l.Y-l.D) (l.atom a j.val i.val)) ≤ s) :
    Good (l.Y-l.D) (Fintype.card J * (m * (r+s))) := by
  apply Bound.mono (basis_budget l.base (l.Y-l.D))
  rw [Fintype.sum_prod_type]
  have h (a : J) : (∑ p : Fin m × Fin c,
      price l.base (a,p) * mass ((l.Y-l.D) (l.base (a,p)))) ≤ m * (r+s) := by
    rw [Fintype.sum_prod_type]
    exact (sum_le_sum (fun j _ => l.row_budget a j hr hs (headBill a j) (gapBill a j))).trans
      (by simp [mul_add])
  exact (sum_le_sum fun a _ => h a).trans (by simp)

end Layout

namespace Layout
variable {J X : Type*} [Fintype J] [Fintype X] [DecidableEq X]

def color {d : ℕ} : ((J × Fin d) ⊕ J) → J := Sum.elim Prod.fst id

def number (J : Type*) (d : ℕ) : ((J × Fin d) ⊕ J) → ℕ :=
  Sum.elim (fun p => p.2.val) (fun _ => d)

def successor (J : Type*) (d : ℕ) : J × Fin d ↪ ((J × Fin d) ⊕ J) where
  toFun := fun p => if h : p.2.val+1 < d then .inl (p.1, ⟨p.2.val+1,h⟩) else .inr p.1
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    dsimp only at h
    split_ifs at h <;> simp at h
    · exact Prod.ext h.1 (Fin.ext h.2)
    · exact Prod.ext h (Fin.ext (by dsimp only; omega))

omit [Fintype J] in
theorem same_color {d : ℕ} (p : J × Fin d) :
    color (successor J d p) = color (.inl p) := by
  simp only [successor, Function.Embedding.coeFn_mk]
  split <;> rfl

omit [Fintype J] in
theorem next_number {d : ℕ} (p : J × Fin d) :
    number J d (successor J d p) = number J d (.inl p) + 1 := by
  simp only [successor, Function.Embedding.coeFn_mk]
  split
  · rfl
  · change d = p.2.val+1
    omega

/-- The terminal-return estimate for the constructed shift. Only the
original coordinates and scalar choices appear in the hypotheses. -/
theorem terminal {n c d : ℕ} (l : Layout J (X → ℂ) (n+2) c)
    (rect : ∀ j, l.width j = d) (hab : ‖l.A‖ + ‖l.B‖ ≤ 2)
    {C g : ℝ} (hc : 0 ≤ C) (hg : 0 < g) (wide : 2^(n+1)*C ≤ g*4^n)
    (initial : Bound (fun r => l.h (color r) 0 (number J d r)) C)
    (f : ℕ → ((J × Fin d) ⊕ J ↪ X))
    (fresh : ∀ k ≤ n, ∀ r, l.atom (color r) (k+1) (number J d r) = unitCol (f k r))
    (scale : ∀ k ≤ n, l.g k = (↑(g*4^k : ℝ) : ℂ))
    (small : ‖l.u * l.ρ^d‖ ≤ g) :
    Bound (fun i : J × Fin d => (l.Y ^ c) (unitCol (f n (.inl i)))) 6 := by
  have room := l.room 0
  rw [rect] at room
  apply last_matrix l.Y c (fun a => l.h a 0 0) color (number J d) (successor J d)
    same_color next_number hab hc hg n wide _ f (fun _ _ => l.u * l.ρ^d)
  · intro k hk i
    change defect _ (l.h i.1 0 0) c _ _ k i.2.val = _
    rw [defect, l.orbit _ (by omega) (by omega), l.orbit _ (by omega) (by omega),
      l.orbit _ (by omega) (by omega), l.head _ (by rw [rect]; exact i.2.isLt), scale k hk]
    exact congrArg (_ • ·) (fresh k hk (.inl i))
  · intro k hk a
    change row _ (l.h a 0 0) c _ d = _
    have hx : l.atom a (k+1) d = unitCol (f k (.inr a)) := fresh k hk (.inr a)
    rw [l.orbit _ (by omega) (by omega), l.gap _ (by rw [rect]), hx]
    funext x
    by_cases h : x = f k (.inr a) <;> simp [unitCol,h]
  · intro k _ _
    exact small.trans (le_mul_of_one_le_right hg.le (one_le_pow₀ (by norm_num)))
  · intro a
    exact l.stop a (by omega)
  · convert initial using 1
    funext r
    refine l.orbit _ (by omega) ?_
    cases r with
    | inl i => change i.2.val < c; omega
    | inr a => exact (show d < c by omega)
end Layout

#print axioms Layout.gap
#print axioms Layout.head
#print axioms Layout.spanning
#print axioms Layout.chain_eq
#print axioms Layout.shift
#print axioms Layout.along
#print axioms Layout.wrap
#print axioms Layout.start
#print axioms Layout.orbit
#print axioms Layout.stop
#print axioms Layout.nil
#print axioms Layout.ref_at
#print axioms Layout.head_shift
#print axioms Layout.head_inside
#print axioms Layout.old_edge
#print axioms Layout.head_edge
#print axioms Layout.gap_inside
#print axioms Layout.gap_edge
#print axioms mass_zero
#print axioms mass_smul
#print axioms mass_triangle
#print axioms mass_plus
#print axioms price_nonneg
#print axioms basis_budget
#print axioms Layout.row_budget
#print axioms Layout.step_bound
#print axioms Layout.same_color
#print axioms Layout.next_number
#print axioms Layout.terminal
end OrbitRows
