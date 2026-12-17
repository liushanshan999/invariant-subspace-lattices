import JoinNode
import JoinBudget
import JoinObserve

set_option autoImplicit false
noncomputable section
namespace JoinLink
open JoinNode JoinLayer JoinWindow JoinLimit JoinBudget

variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L]

structure State (ι : Type) [Fintype ι] (k : ℕ) where
  v : Node ι
  r : ℝ
  width : ℝ
  hr : 0 < r
  hw : 0 < width
  upper : width ≤ tol k
  spectral : (v.d : ℝ) * width ≤ tol k ^ v.d

def Detect (p q : Node ι) (label : ι → L) (k : ℕ) (r : ℝ)
    (l t : q.K →L[ℂ] p.K) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ 4 * r * ((k:ℝ)+1) ≤ μ ∧
    ∀ z : q.K × q.K, ‖z‖ ≤ (k:ℝ)+1 → ∀ a : L,
      (∀ b, ¬ test p.p (below label) a b → tol k ≤ dist (l z.1,t z.2) b) →
      ∃ A, q.p.Allowed A ∧ μ ≤ score A z.1 z.2

def Fit (p q : Node ι) (l t : q.K →L[ℂ] p.K) (δ width cost : ℝ) : Prop :=
  ∀ U, p.p.Allowed U → ∀ V, p.p.Allowed V → ∃ D : q.K →L[ℂ] q.K,
    (∀ x y, score D x y = (score U (l x) (l y) + score V (t x) (t y))/2) ∧
    ∃ (J : Finset ℕ) (c : ℕ → ℂ), (∀ j ∈ J, 0 < j) ∧
      (∑ j ∈ J, ‖c j‖ * (j:ℝ)) * width ≤ cost ∧
      q.p.Allowed (∑ j ∈ J, c j • q.p.S^j) ∧
      ‖D - ∑ j ∈ J, c j • q.p.S^j‖ ≤ δ

structure Link (label : ι → L) (k : ℕ) (p : State ι k) (q : State ι (k+1)) where
  j : p.v.K →ₗᵢ[ℂ] q.v.K
  R : (p.v.K →L[ℂ] p.v.K) →ₗᵢ[ℂ] (q.v.K →L[ℂ] q.v.K)
  l : q.v.K →L[ℂ] p.v.K
  t : q.v.K →L[ℂ] p.v.K
  rise : p.v.d < q.v.d
  inc : Module.finrank ℂ p.v.K < Module.finrank ℂ q.v.K
  comm : ∀ U x, R U (j x) = j (U x)
  mul : ∀ U V, R (U*V) = R U * R V
  err : ‖q.v.p.S - R p.v.p.S‖ ≤ p.width - q.width
  fixed : ∀ x, l (j x) = x ∧ t (j x) = x
  energy : ∀ x, ‖l x‖^2 + ‖t x‖^2 ≤ 2 * ‖x‖^2
  dec : q.r ≤ p.r
  geom : Preserves p.v q.v label j (β k)
  fit : Fit p.v q.v l t (p.r - q.r) q.width (tol (k+1))
  probe : k % 2 = 0 → Detect p.v q.v label k q.r l t
  pair : k % 2 = 1 → Pairs p.v q.v label j (tol k)

structure Path (label : ι → L) where
  s : ∀ k, State ι k
  edge : ∀ k, Link label k (s k) (s (k+1))
  start : ‖(s 0).v.p.S‖ + (s 0).width < 1

theorem iterate (label : ι → L) (p : State ι 0) (hp : ‖p.v.p.S‖ + p.width < 1)
    (step : ∀ k (u : State ι k), ∃ v : State ι (k+1), Nonempty (Link label k u v)) :
    Nonempty (Path label) := by
  choose f hf using step
  let s : ∀ k, State ι k := Nat.rec (motive := fun k => State ι k) p f
  exact ⟨⟨s,fun k => Classical.choice (hf k (s k)),hp⟩⟩

#print axioms iterate
#print State
#print Link
#print Path
end JoinLink
