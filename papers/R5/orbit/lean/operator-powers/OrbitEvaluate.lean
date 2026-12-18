import OrbitInterpolate

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows JoinPrice JoinInterpolation Finset
variable {ι X : Type} [Fintype ι] [DecidableEq ι]

def evalLift (u : ι → ℂ) (t : ℕ → ι → ℂ) (w : ℂ) (P : ℕ) (I : Finset ℕ) (W : Op X) : Op X :=
  ∑ j ∈ degrees I (Fintype.card ι) P, coeffMap u w P I t j • W^j

def model (u : ι → ℂ) (t : ℕ → ι → ℂ) (I : Finset ℕ) (D Z : Op X) : Op X :=
  ∑ l ∈ I, ∑ s ∈ slots (Fintype.card ι), weights u (t l) s • (D^(l-s) * Z^s)

theorem expand (u : ι → ℂ) (t : ℕ → ι → ℂ) (w : ℂ) {P : ℕ} (hp : 0 < P)
    (I : Finset ℕ) (hi : ∀ l ∈ I, Fintype.card ι ≤ l) (W : Op X) :
    evalLift u t w P I W = model u t I W (w⁻¹ • W^P) := by
  have hm : ∀ p ∈ terms I (Fintype.card ι), exponent P p ∈ degrees I (Fintype.card ι) P :=
    fun _ h => mem_image_of_mem _ h
  have raw_sum : evalLift u t w P I W =
      ∑ p ∈ terms I (Fintype.card ι), raw u t w p • W^(exponent P p) := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun j _ => ?_
    change coefficient u t w P I j • W^j = _
    rw [coefficient,sum_smul]
    refine sum_congr rfl fun p h => ?_
    rw [(mem_filter.mp h).2]
  rw [raw_sum,terms,sum_product,model]
  refine sum_congr rfl fun l hl => sum_congr rfl fun s hs => ?_
  have le := (slot_bounds hs).2.trans (hi l hl)
  have eq : exponent P (l,s) = l-s+P*s := by
    change l+(P-1)*s = _
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left s hp
    omega
  rw [eq,pow_add,pow_mul,smul_pow,mul_smul_comm,inv_pow,← mul_smul]
  rfl

theorem at_endpoint (u : ι → ℂ) (t : ℕ → ι → ℂ) (inj : Function.Injective u)
    (nz : ∀ i, u i ≠ 0) (I : Finset ℕ) (hi : ∀ l ∈ I, Fintype.card ι ≤ l)
    (i : ι) (D : Op X) : model u t I D (u i • D) = ∑ l ∈ I, t l i • D^l := by
  refine sum_congr rfl fun l hl => ?_
  calc
    _ = ∑ s ∈ slots (Fintype.card ι), (weights u (t l) s * (u i)^s) • D^l := by
      refine sum_congr rfl fun s hs => ?_
      rw [smul_pow, mul_smul_comm, ← pow_add, Nat.sub_add_cancel
        ((slot_bounds hs).2.trans (hi _ hl)), mul_smul]
    _ = _ := by rw [← sum_smul,interpolate u inj nz]

theorem off_endpoint (u : ι → ℂ) (t : ℕ → ι → ℂ) (I : Finset ℕ) (D : Op X) :
    model u t I D 0 = 0 := by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro s hs
  simp [zero_pow (slot_bounds hs).1.ne']

#print axioms expand
#print axioms at_endpoint
#print axioms off_endpoint
end OrbitInsert
