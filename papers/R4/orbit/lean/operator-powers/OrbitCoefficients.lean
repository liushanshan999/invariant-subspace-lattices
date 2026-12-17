import OrbitLane
import OrbitJoint

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build JoinPrice JoinInterpolation Module Finset
variable {J X Y : Type} {d : ℕ}

theorem propagate (S : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (W : Op X) (V : Op Y)
    (h : ∀ x, S (W x) = V (S x)) (k : ℕ) (x : X → ℂ) :
    S ((W^k) x) = (V^k) (S x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ' V,Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem transport_sum (S : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (W : Op X) (V : Op Y)
    (h : ∀ x, S (W x) = V (S x)) (I : Finset ℕ) (a : ℕ → ℂ) (x : X → ℂ) :
    S ((∑ k ∈ I, a k • W^k) x) = (∑ k ∈ I, a k • V^k) (S x) := by
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,propagate S W V h]

theorem repr_change (b : Basis J ℂ (X → ℂ)) (b' : Basis J ℂ (Y → ℂ))
    (S : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (hs : ∀ i, S (b i) = b' i) (x : X → ℂ) :
    b'.repr (S x) = b.repr x := by
  suffices b'.repr.toLinearMap.comp S.toLinearMap = b.repr.toLinearMap from
    LinearMap.congr_fun this x
  apply b.ext
  intro i
  change b'.repr (S (b i)) = b.repr (b i)
  rw [hs,Basis.repr_self,Basis.repr_self]

theorem read_change (b : Basis (J × Fin d) ℂ (X → ℂ))
    (b' : Basis (J × Fin d) ℂ (Y → ℂ)) (hd : 0 < d)
    (S : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ)) (hs : ∀ i, S (b i) = b' i)
    (U : Bool → Op X) (U' : Bool → Op Y) (hU : ∀ k x, S (U k x) = U' k (S x)) :
    readMap b' hd U' = readMap b hd U := by
  funext l i
  change (if h : l < d then b'.repr (U' i.2 (b' (i.1,⟨0,hd⟩))) (i.1,⟨l,h⟩) else 0) =
    (if h : l < d then b.repr (U i.2 (b (i.1,⟨0,hd⟩))) (i.1,⟨l,h⟩) else 0)
  rw [← hs,← hU,repr_change b b' S hs]

variable [Fintype J] [DecidableEq J]

/-- Both coordinate systems produce the same coefficients, term for term,
even when several pairs of interpolation indices give the same degree. -/
theorem common_coeff (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (hd : 0 < d)
    (S : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (hs : ∀ i, S (b i) = b' i)
    (U U' : Bool → Op X) (hU : ∀ k x, S (U k x) = U' k (S x))
    (R : ℂ) (P : ℕ) (I : Finset ℕ) :
    ((coeffMap nodes R P I).comp (readMap b' hd)) U' =
      ((coeffMap nodes R P I).comp (readMap b hd)) U := by
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_change b b' hd S hs U U' hU]

omit [DecidableEq J] in
theorem joint_eval (b b' : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ) (n : ℕ)
    {c : ℕ} {g u : ℝ} (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)
    (I : Finset ℕ) (a : ℕ → ℂ) (x : X ⊕ Fresh J d (n+2) c → ℂ) :
    let L := geometric b A B ρ n hg hr hc hu
    let L' := geometric b' A B ρ n hg hr hc hu
    let G := extend (Fresh J d (n+2) c) b b'
    G ((∑ k ∈ I, a k • L.Y^k) x) = (∑ k ∈ I, a k • L'.Y^k) (G x) ∧
    G ((∑ k ∈ I, a k • L.D^k) x) = (∑ k ∈ I, a k • L'.D^k) (G x) :=
  ⟨transport_sum (extend _ b b').toLinearMap _ _ (change_Y b b' A B ρ n hg hr hc hu) I a x,
   transport_sum (extend _ b b').toLinearMap _ _ (change_D b b' A B ρ n hg hr hc hu) I a x⟩

#print axioms propagate
#print axioms transport_sum
#print axioms repr_change
#print axioms read_change
#print axioms common_coeff
#print axioms joint_eval
end OrbitInsert
