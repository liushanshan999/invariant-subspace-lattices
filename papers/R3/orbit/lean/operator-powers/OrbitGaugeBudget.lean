import OrbitGaugeCut

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField
variable {Y : Type} [Fintype Y] [DecidableEq Y] {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {C ε δ : ℝ} {f : (Y → ℂ) → Y → ℂ}

def Both (p : Scale) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (f : (Y → ℂ) → Y → ℂ) (ε : ℝ) : Prop :=
  Small (gauge p Y) f ε ∧ Small ((gauge p Y).comp H.toLinearMap) f ε

def newCost (Y : Type) [Fintype Y] (C : ℝ) := C * Fintype.card Y * C

theorem Chart.convert (h : Chart H C) (p : Scale) (hd : 0 ≤ δ)
    (hf : TinyVector f δ) (pay : newCost Y C * δ ≤ ε) : Both p H f ε := by
  have one := h.one
  have hc := zero_le_one.trans one
  let n := (Fintype.card Y : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have lo : n*δ ≤ C*(n*δ) := le_mul_of_one_le_left (by positivity) one
  have hi : C*(n*δ) ≤ ε := by
    apply le_trans _ pay
    have hh := le_mul_of_one_le_right (show 0 ≤ C*(n*δ) by positivity) one
    exact hh.trans_eq (by unfold newCost n; ring)
  have v (x) : size p (f x) ≤ n*δ :=
    (size_le_sup p _).trans (mul_le_mul_of_nonneg_left (hf.1 x) hn)
  have l (x y) : size p (f x - f y) ≤ n*δ*size p (x-y) := by
    rw [mul_assoc]
    apply (size_le_sup p _).trans
    apply mul_le_mul_of_nonneg_left _ hn
    apply (hf.2 x y).trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (sup_le_size p _) hd
  refine ⟨⟨fun x => (v x).trans (lo.trans hi),fun x y =>
    (l x y).trans (mul_le_mul_of_nonneg_right (lo.trans hi) (size_nonneg p _))⟩,?_,?_⟩
  · intro x
    exact (h.forward p _).trans ((mul_le_mul_of_nonneg_left (v x) hc).trans hi)
  intro x y
  calc
    size p (H (f x - f y)) ≤ C * size p (f x - f y) :=
      h.forward p (f x - f y)
    _ ≤ C * (n*δ*size p (x-y)) :=
      mul_le_mul_of_nonneg_left (l x y) hc
    _ ≤ C * (n*δ*(C*size p (H (x-y)))) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact mul_le_mul_of_nonneg_left (h.backward p (x-y))
        (show 0 ≤ n*δ by positivity)
    _ = newCost Y C * δ * size p (H (x-y)) := by unfold newCost n; ring
    _ ≤ ε * size p (H (x-y)) :=
      mul_le_mul_of_nonneg_right pay (size_nonneg p _)

omit [DecidableEq Y] in
theorem Both.sub {p : Scale} {g : (Y → ℂ) → Y → ℂ} (a : Both p H f ε)
    (b : Both p H g δ) : Both p H (fun z => f z - g z) (ε+δ) := by
  have neg {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
      (G : (Y → ℂ) →ₗ[ℂ] V) (h : Small G g δ) : Small G (fun z => -g z) δ := by
    constructor
    · intro x
      rw [map_neg,norm_neg]
      exact h.1 x
    intro x y
    rw [neg_sub_neg,map_sub,norm_sub_rev,← map_sub]
    exact h.2 x y
  simp only [sub_eq_add_neg]
  exact ⟨a.1.add (neg _ b.1),a.2.add (neg _ b.2)⟩

#print axioms Chart.convert
#print axioms Both.sub
#check @Chart.convert
end OrbitRows.Splice.Geo.Carry
