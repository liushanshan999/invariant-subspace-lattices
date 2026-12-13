import Std

namespace SlopeSeparation

-- A least natural number without a decidability requirement on the predicate.
theorem least_nat (P : Nat → Prop) (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ s, P s → t ≤ s := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : ∃ s, s < t ∧ P s
    · obtain ⟨s, hs, ps⟩ := small
      exact ih s hs ps
    · refine ⟨t, ht, ?_⟩
      intro s ps
      exact Nat.le_of_not_gt (fun hlt => small ⟨s, hlt, ps⟩)

-- X u i means a nonzero chain entry, at coordinate deficit u and
-- distance i from its chain end. Break equal costs by the smaller u.
def Pick (X : Nat → Nat → Prop) (c u i : Nat) :=
  X u i ∧ ∀ a b, X a b →
   (i+c*u ≤ b+c*a ∧ (i+c*u = b+c*a → u ≤ a))

theorem pick_exists (X : Nat → Nat → Prop) (c : Nat) (hx : ∃ u i, X u i) :
    ∃ u i, Pick X c u i := by
  obtain ⟨x, y, h⟩ := hx
  obtain ⟨t, ⟨a, b, hab, he⟩, least⟩ := least_nat
    (fun t => ∃ a b, X a b ∧ b+c*a = t) ⟨_, x, y, h, rfl⟩
  obtain ⟨u, ⟨i, hui, eq⟩, tie⟩ := least_nat
    (fun u => ∃ i, X u i ∧ i+c*u = t) ⟨a, b, hab, he⟩
  refine ⟨u, i, hui, ?_⟩
  intro v j h'
  rw [eq]
  exact ⟨least _ ⟨v,j,h',rfl⟩, fun hcost => tie v ⟨j,h',hcost.symm⟩⟩

theorem near_end {X : Nat → Nat → Prop} {c u i a b : Nat}
    (best : Pick X c u i) (w : X a b) (near : b < c) : u ≤ a := by
  have low := (best.2 a b w).1
  apply Classical.byContradiction
  intro bad
  have prod := Nat.mul_le_mul_left c (show a+1 ≤ u by omega)
  rw [Nat.mul_succ] at prod
  omega

theorem no_other_pair {X Y : Nat → Nat → Prop} {c u i v j a b r s : Nat}
    (x : Pick X c u i) (y : Pick Y c v j)
    (ha : X a r) (hb : Y b s) (diag : a+b = u+v)
    (other : a ≠ u ∨ b ≠ v ∨ r ≠ i ∨ s ≠ j) : i+j < r+s := by
  obtain ⟨lx, tx⟩ := x.2 _ _ ha
  obtain ⟨ly, ty⟩ := y.2 _ _ hb
  have eq := congrArg (fun z => c*z) diag
  simp only [Nat.mul_add] at eq
  by_cases aeq : a = u
  · subst a
    have beq : b = v := by omega
    subst b
    omega
  · by_cases eqx : i+c*u = r+c*a
    · have h := tx eqx
      by_cases eqy : j+c*v = s+c*b
      · have h' := ty eqy
        omega
      · omega
    · omega

-- i and j count from opposite ends of a chain of length H.
-- The chosen entry hits the target exactly. Every other entry on
-- this diagonal overshoots its own target by at least one step.
theorem isolate (X Y : Nat → Nat → Prop) (c H B k m : Nat)
    (size : (k+2)*c + B ≤ H)
    (slots : m-1 ≤ k)
    (witness : ∃ a b r s, X a r ∧ Y b s ∧
                     a+b ≤ m-1 ∧ r < c ∧ s < c) :
    ∃ u v i j t, X u i ∧ Y v j ∧ u+v ≤ m-1 ∧
      B ≤ t ∧ t+i+j+1 = H ∧
      (∀ a b r s, X a r → Y b s → a+b = u+v →
         (a ≠ u ∨ b ≠ v ∨ r ≠ i ∨ s ≠ j) → H ≤ t+r+s) := by
  obtain ⟨a,b,r,s,hx,hy,hd,hr,hs⟩ := witness
  obtain ⟨u,i,px⟩ := pick_exists X c ⟨a,r,hx⟩
  obtain ⟨v,j,py⟩ := pick_exists Y c ⟨b,s,hy⟩
  have diag := Nat.add_le_add (near_end px hx hr) (near_end py hy hs)
  have lx := (px.2 a r hx).1
  have ly := (py.2 b s hy).1
  have cost := Nat.mul_le_mul_left c (Nat.le_trans hd slots)
  rw [Nat.mul_add] at cost
  rw [Nat.mul_comm (k+2) c, Nat.mul_add, Nat.mul_two] at size
  have bound : B+i+j+1 ≤ H := by omega
  refine ⟨u,v,i,j,H-1-i-j,px.1,py.1,Nat.le_trans diag hd,by omega,by omega,?_⟩
  intro a' b' r' s' hx' hy' eq other
  have gap := no_other_pair px py hx' hy' eq other
  omega

#print axioms least_nat
#print axioms pick_exists
#print axioms near_end
#print axioms no_other_pair
#print axioms isolate

end SlopeSeparation
