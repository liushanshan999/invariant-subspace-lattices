import JoinSlotBack
import JoinStable

set_option autoImplicit false
noncomputable section
namespace JoinNode
open JoinLayer JoinWindow JoinSlots JoinSlotFrame JoinEnds JoinColourLift
open scoped InnerProductSpace

structure Node (ι : Type) [Fintype ι] where
  K : Type
  [normK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℂ K]
  [finK : FiniteDimensional ℂ K]
  F : ι → Type
  [normF : ∀ i, NormedAddCommGroup (F i)]
  [spaceF : ∀ i, NormedSpace ℂ (F i)]
  [finF : ∀ i, FiniteDimensional ℂ (F i)]
  d : ℕ
  p : Layer F K d

attribute [instance] Node.normK Node.innerK Node.finK Node.normF Node.spaceF Node.finF

variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L]
  {K H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Pad (K H : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  j : K →ₗᵢ[ℂ] H
  out : H →L[ℂ] K
  small : ∀ y, ‖out y‖ ≤ ‖y‖
  fixed : ∀ x, out (j x) = x
  lift : (K →L[ℂ] K) →ₗᵢ[ℂ] (H →L[ℂ] H)
  mul : ∀ A B, lift (A * B) = lift A * lift B
  act : ∀ A x, lift A (j x) = j (A x)
  inner : ∀ A x y, ⟪lift A x,y⟫_ℂ = ⟪A (out x),out y⟫_ℂ

def trivialPad (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pad K K where
  j := LinearIsometry.id
  out := ContinuousLinearMap.id ℂ K
  small _ := le_rfl
  fixed _ := rfl
  lift := LinearIsometry.id
  mul _ _ := rfl
  act _ _ := rfl
  inner _ _ _ := rfl

def replicate (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (n : ℕ) :
    (K →L[ℂ] K) →ₗᵢ[ℂ] (Slots K n →L[ℂ] Slots K n) where
  toFun := X n
  map_add' A B := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, x_apply]
  map_smul' a A := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, x_apply, RingHom.id_apply]
  norm_map' A := by
    change ‖X n A‖ = ‖A‖
    refine le_antisymm (norm_x n A)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg (X n A)) ?_)
    intro x
    let f (y : K) : Slots K n := WithLp.toLp 2 (Pi.single 0 y)
    have hf (y : K) : ‖f y‖ = ‖y‖ := PiLp.norm_toLp_single 2 (fun _ : Fin (n+1) => K) 0 y
    have he : X n A (f x) = f (A x) := by
      apply PiLp.ext
      intro i
      rw [x_apply]
      by_cases h : i = 0
      · subst i; simp [f]
      · simp [f,h]
    simpa only [he,hf] using (X n A).le_opNorm (f x)

theorem replicate_mul (n : ℕ) (A B : K →L[ℂ] K) :
    replicate K n (A * B) = replicate K n A * replicate K n B := by
  change X n (A*B) = X n A * X n B
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  simp only [ContinuousLinearMap.mul_apply,x_apply]

theorem replicate_act {n : ℕ} (hn : 0 < n) (A : K →L[ℂ] K) (x : K) :
    replicate K n A (embed hn x) = embed hn (A x) := by
  apply PiLp.ext
  intro i
  change X n A (embed hn x) i = _
  rw [x_apply]
  let a : ℂ := (Real.sqrt 2 : ℝ)
  change A (a⁻¹ • ((if i = 0 then x else 0) + (if i = Fin.last n then x else 0))) =
    a⁻¹ • ((if i = 0 then A x else 0) + (if i = Fin.last n then A x else 0))
  split <;> split <;> simp

def below (label : ι → L) (i : ι) (a : L) := label i ≤ a

structure Preserves (p q : Node ι) (label : ι → L) (j : p.K →ₗᵢ[ℂ] q.K) (β : ℝ) : Prop where
  grow : ∀ i, ∀ x ∈ colour p.p i, j x ∈ colour q.p i
  retreat : ∀ a : L, ∃ R : q.K →L[ℂ] p.K, ‖R‖ ≤ 1 + β ∧ (∀ x, R (j x) = x) ∧
    ∀ z ∈ cut q.p (below label) a, R z ∈ cut p.p (below label) a

def Pairs (p q : Node ι) (label : ι → L) (j : p.K →ₗᵢ[ℂ] q.K) (ε : ℝ) :=
  ∀ i b c, label i ≤ label b ⊔ label c → ∀ x ∈ colour p.p i,
    ∃ u e : q.K, j x + u ∈ colour q.p b ∧ -(u+e) ∈ colour q.p c ∧ ‖e‖ ≤ ε * ‖x‖

def next (p : Node ι) {n : ℕ}
    {W : ∀ i, Slots (p.F i) n →L[ℂ] Slots (p.F i) n} {γ δ : ℝ}
    (h : p.p.Lifted W γ δ) : Node ι where
  K := Slots p.K n
  F := fun i => Slots (p.F i) n
  d := p.d * (n+1)
  p := h.next

#print axioms replicate_mul
#print axioms replicate_act
#print Node
#print Pad
end JoinNode
