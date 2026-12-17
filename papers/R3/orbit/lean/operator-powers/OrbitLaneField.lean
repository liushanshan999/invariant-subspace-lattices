import OrbitCyclicVector
import OrbitSpliceTail
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitField Submodule
variable {J X : Type} [Fintype X] {d : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
    (T : Op X) (ht : Extends b T)

def cont (T : Op X) := LinearMap.toContinuousLinearMap T

theorem cont_power (n : ℕ) (v : X → ℂ) : (cont T ^ n) v = (T ^ n) v := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' T,ContinuousLinearMap.mul_apply,Module.End.mul_apply,ih]
    rfl

include ht in
theorem cont_nil : cont T ^ d = 0 := by
  have h : T ^ d = 0 := by
    apply b.ext
    rintro ⟨a,i⟩
    rw [move b T ht a d i,dif_neg (by omega)]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [cont_power,h]
  rfl

include ht in
theorem cycle_stays (a : J) (u : Cyclic (cont T)) {v : X → ℂ} (hv : v ∈ tail b a 0) :
    onHead (cont T) v u ∈ tail b a 0 := by
  let L := tail b a 0
  have keep (U : (X → ℂ) →L[ℂ] (X → ℂ)) (hu : U ∈ Cyclic (cont T)) :
      ∀ x ∈ L, U x ∈ L := by
    induction hu using Algebra.adjoin_induction with
    | mem U h =>
      obtain rfl := Set.mem_singleton_iff.mp h
      intro x hx
      have hstep := (tail_map b T ht a 0 1).le
      rw [pow_one] at hstep
      exact tail_mono b a (Nat.zero_le _) (hstep ⟨x,hx,rfl⟩)
    | algebraMap r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact L.smul_mem _ hx
    | add _ _ _ _ h g => exact fun x hx => L.add_mem (h x hx) (g x hx)
    | mul _ _ _ _ h g => exact fun x hx => h _ (g _ hx)
  exact keep u u.property v hv

variable {E W : Type} [PseudoMetricSpace E] [NormedAddCommGroup W] [NormedSpace ℂ W]

include ht in
theorem lane_interpolation [Nonempty X] (a : J) {k B N : ℕ} (hk : k < d)
    (z y : ℕ → E → ℂ) (F : (X → ℂ) →ₗ[ℂ] W)
    (kill : ∀ x ∈ tail b a 0, F ((T^(k+1)) x) = 0)
    (hz : ∀ j < d, Regular (z j)) (hy : ∀ j < d, Regular (y j)) (hn : B + 2*k ≤ N)
    {τ ε : ℝ} (hτ : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, (∃ i < d, y i x ≠ 0) →
      τ ≤ ‖F (expansion (cont T) (b (a,⟨0,by omega⟩)) z d x)‖) :
    let v := b (a,⟨0,by omega⟩)
    ∃ U : E → Cyclic (cont T), Regular U ∧ (∀ x, (∀ i < d, y i x = 0) → U x = 0) ∧
      (∀ x, ∃ p : Polynomial ℂ, (↑(U x) : (X → ℂ) →L[ℂ] (X → ℂ)) =
        Polynomial.aeval (cont T) (Polynomial.X^B * p)) ∧
      TinyVector (fun x => (T^N) (expansion (cont T) v y d x) -
        (↑(U x) : (X → ℂ) →L[ℂ] (X → ℂ)) (expansion (cont T) v z d x)) ε := by
  intro v
  have hz' (u : Cyclic (cont T)) :
      F.toContinuousLinearMap ((cont T ^ (k+1)) (onHead (cont T) v u)) = 0 := by
    rw [cont_power]
    exact kill _ (cycle_stays b T ht a u (mem_tail b a _ (Nat.zero_le _)))
  obtain ⟨U,hu,off,p,e⟩ := vector_interpolation (cont T) v z y F.toContinuousLinearMap
    (cont_nil b T ht) hk hz' hz hy hn hτ he sep
  simp only [cont_power] at e
  exact ⟨U,hu,off,p,e⟩

#print axioms cont_power
#print axioms cont_nil
#print axioms cycle_stays
#print axioms lane_interpolation
#check @lane_interpolation
end OrbitRows.Splice.Geo
