import OrbitFieldPrefix
import OrbitFieldInterpolation

set_option autoImplicit false
noncomputable section
namespace OrbitField
variable {E R : Type*} [PseudoMetricSpace E] [NormedCommRing R]
    [NormedAlgebra ℂ R] [NormOneClass R] [NormedAlgebra ℝ R]
    (s : R) (z : ℕ → E → ℂ) {d k B N : ℕ}

omit [NormedAlgebra ℝ R] in
theorem make_ladder (nil : s^d = 0) (hk : k < d)
    (hz : ∀ j < d, Regular (z j)) :
    Ladder s (pre s z d) (pre s z) k := by
  refine ⟨fun x => by simp [pre],fun j hj => pre_regular s z hz j (by omega),?_⟩
  intro j hj τ ht
  let r := τ / (4*(1+‖s^j‖))
  have hr : 0 < r := by unfold r; positivity
  let m := d-(j+1)
  have nd : j+(m+1) = d := by unfold m; omega
  refine ⟨high s z j (m+1),fun x => series d s (rinv r (z j x)) (high s z (j+1) m x),
    high_regular s z hz j (m+1) nd.le,
    series_regular d s ((hz j (by omega)).rinv hr)
      (high_regular s z hz (j+1) m (by omega)),?_,?_⟩
  · intro x
    exact (congrArg (fun n => pre s z n x) nd.symm).trans (pre_split s z x j (m+1))
  intro x h h'
  rw [high_first]
  exact series_inverse nil (rinv_exact hr (next_large s z x j h h')) _

/-- Local interpolation for a bounded Lipschitz family in a nilpotent
algebra. The multiplier coefficient field is supported inside the target's
support. Neither inverse data nor an interpolating polynomial are inputs. -/
theorem nilpotent_interpolation (nil : s^d = 0) (hk : k < d)
    (hz : ∀ j < d, Regular (z j)) (hn : B + 2*k ≤ N)
    (D : E → R) (hd : Regular D) {τ ε : ℝ} (ht : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, D x ≠ 0 → τ ≤ ‖pre s z (k+1) x‖) :
    ∃ P : E → R, Regular P ∧ (∀ x, D x = 0 → P x = 0) ∧
      Tiny (fun x => s^N * D x - (s^B * P x) * pre s z d x) ε :=
  interpolate (make_ladder s z nil hk hz) hn D hd ht he sep

#print axioms make_ladder
#print axioms nilpotent_interpolation
#check @nilpotent_interpolation
end OrbitField
