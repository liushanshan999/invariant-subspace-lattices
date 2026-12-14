import CStarHighPower

set_option autoImplicit false
noncomputable section
namespace Recut
open Filter Topology
variable {A B I : Type*} [CStarAlgebra A] [CStarAlgebra B]
variable [Nontrivial A] [Nontrivial B] {l : Filter I}

def StrictLeft (π : A → B) (l : Filter I) (y : I → A) (x : A) : Prop :=
  ∀ j : A, π j = 0 → Tendsto (fun i => j * (y i - x)) l (𝓝 0)

theorem stable (π : A →⋆ₐ[ℂ] B) {K D : ℝ} (hk : 0 < K)
    (lift : ∀ b : B, ∃ a : A, π a = b ∧ ‖a‖ ≤ K * ‖b‖)
    (H : A) (V : I → A) (h : ‖H‖ < 1) (hd : ‖π H‖ < D) (hd' : D < 1)
    (sa : ∀ i, IsSelfAdjoint (V i)) (strict : StrictLeft π l V H)
    (small : ∀ᶠ i in l, ‖V i - H‖ < (1-D)/(4*K)) :
    ∀ᶠ i in l, ‖V i‖ < 1 := by
  have pos := (norm_nonneg _).trans_lt hd
  have per (k : ℕ) : ∀ᶠ i in l, ‖H^k * (V i-H)‖ ≤ (1-D)/2 * D^k := by
    obtain ⟨a,ha,hn⟩ := lift (π (H^k))
    have hz : π (H^k-a) = 0 := by rw [map_sub,ha,sub_self]
    have hp : 0 < (1-D)/4 * D^k := by have := sub_pos.mpr hd'; positivity
    have hn' : ‖a‖ ≤ K * D^k := by
      rw [map_pow] at hn
      exact hn.trans (mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) hd.le _)) hk.le)
    filter_upwards [small,(strict _ hz).norm.eventually
      (gt_mem_nhds (show ‖(0:A)‖ < (1-D)/4 * D^k by rwa [norm_zero]))] with i hi hi'
    have low := (norm_mul_le a (V i-H)).trans (mul_le_mul hn' hi.le (norm_nonneg _) (by positivity))
    have eq : K*D^k*((1-D)/(4*K)) = (1-D)/4 * D^k := by field_simp; ring
    rw [eq] at low
    have top : ‖(H^k-a)*(V i-H)‖ < (1-D)/4 * D^k := hi'
    rw [show H^k * (V i-H) = (H^k-a)*(V i-H) + a*(V i-H) by rw [sub_mul,sub_add_cancel]]
    exact (norm_add_le _ _).trans (by linarith only [low,top])
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) h
  let p := 2^N
  have little : ‖H‖ ^ p < 1/2 :=
    (pow_le_pow_of_le_one (norm_nonneg _) h.le (Nat.lt_two_pow_self (n := N)).le).trans_lt hN
  filter_upwards [(Filter.eventually_all_finset (Finset.range p)).mpr
    (fun k _ => per k)] with i hi
  by_contra! big
  have est := compare_powers (V i) H big pos.le hd' p
    (fun k hk => hi k (Finset.mem_range.mpr hk))
  have a := norm_le_norm_sub_add (V i ^ p) (H^p)
  rw [show ‖V i ^ p‖ = ‖V i‖ ^ p from square_powers _ (sa i) N] at a
  have b := (norm_pow_le H p).trans_lt little
  have c : 1 ≤ ‖V i‖ ^ p := one_le_pow₀ big
  have e : 0 ≤ D^p * ‖V i‖^p := by positivity
  linarith only [a,b,c,e,est]

#print axioms stable
end Recut
