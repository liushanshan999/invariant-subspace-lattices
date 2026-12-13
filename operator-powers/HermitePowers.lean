import Std

namespace HermitePowers

-- A positive residue shifted past all differentiation orders.
def slot (e h K s : Nat) := h*K + 1 + (e-1)%h + h*s

theorem slot_bounds (e h K s R : Nat) (hh : 0 < h) (hs : s < R) :
    h*K < slot e h K s ∧ slot e h K s ≤ h*(K+R) := by
  have m := Nat.mod_lt (e-1) hh
  have l := Nat.mul_le_mul_left h hs
  rw [Nat.mul_succ] at l
  unfold slot
  rw [Nat.mul_add h K R]
  omega

theorem slot_residue (e h K s : Nat) (he : 0 < e) :
    e+h*(K+s) = slot e h K s+h*((e-1)/h) := by
  have eq := Nat.mod_add_div (e-1) h
  unfold slot
  rw [Nat.mul_add h K s]
  omega

theorem integral_degree (e h d K s : Nat) (he : 0 < e) (hd : 0 < d)
    (div : h ∣ d) : h ∣ e + (d-1)*slot e h K s := by
  have r := slot_residue e h K s he
  have mul : (d-1)*slot e h K s + slot e h K s = d*slot e h K s := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  have sum : h ∣ (e+(d-1)*slot e h K s) + h*(K+s) := by
    rw [show e+(d-1)*slot e h K s+h*(K+s) =
         d*slot e h K s+h*((e-1)/h) by omega]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd div _) (Nat.dvd_mul_right _ _)
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right h (K+s))).mpr sum

theorem uniform_remainder (e h K s R j d A : Nat) (hh : 0 < h) (hs : s < R)
    (ha : h ≤ A) (hj : j ≤ K) (lo : A*(R+2*K+2) ≤ e) (hi : e < d+h*K) :
    2*A + slot e h K s + h*j ≤ e ∧ e - slot e h K s - h*j < d := by
  obtain ⟨lower, upper⟩ := slot_bounds e h K s R hh hs
  have hjk := Nat.mul_le_mul_left h hj
  have b := Nat.mul_le_mul_right (K+R) ha
  have c := Nat.mul_le_mul_right K ha
  rw [Nat.mul_add h K R, Nat.mul_add A K R] at b
  rw [Nat.mul_add h K R] at upper
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm A 2 K, Nat.mul_two] at lo
  omega

theorem exact_block (e h a j d r : Nat) (hd : 0 < d)
    (degree : h*a = e+(d-1)*r) (lo : r+h*j ≤ e) (hi : e < d+r) :
    h*(a-j)/d = r ∧ h*(a-j)%d = e-r-h*j := by
  have mul : (d-1)*r + r = d*r := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  have small : e-r-h*j < d := by omega
  have eq : h*(a-j) = (e-r-h*j)+d*r := by
    rw [Nat.mul_sub]; omega
  rw [eq, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt small,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.zero_add]
  exact ⟨rfl,rfl⟩

-- With t the exponent on the old block, l is the first possible subdiagonal.
theorem leading_diagonal (s r d D : Nat) (hs : s < d) (hr : r < D) :
    let l := s+r+1-d
    l ≤ r ∧ s+r-l < d ∧ (∀ b, b < l → d ≤ s+r-b) ∧
    (0 < l → s+r-l = d-1 ∧ r-l = d-1-s ∧ r-l ≤ D-l-1) := by
  dsimp
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro b hb
    omega
  · intro pos
    omega

theorem suffix_count (d Z c l q : Nat)
    (zeros : c+2 ≤ Z) (past : d+Z < l+1)
    (good : q < d) (len : q ≤ (d+Z+c+2)-l-1) :
    let m := (d+Z+c+2)-l-1
    m ≤ d+Z ∧ q ≤ min m d := by
  dsimp
  omega

theorem two_terms (d L j r : Nat) (hd : 0 < d) (hj : j ≤ L) (hr : r ≤ 2) :
    (d-1)*r+L+2-j = d*r + (L+2-r-j) := by
  have mul : (d-1)*r + r = d*r := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  omega

#print axioms slot_bounds
#print axioms slot_residue
#print axioms integral_degree
#print axioms uniform_remainder
#print axioms exact_block
#print axioms leading_diagonal
#print axioms suffix_count
#print axioms two_terms
end HermitePowers
