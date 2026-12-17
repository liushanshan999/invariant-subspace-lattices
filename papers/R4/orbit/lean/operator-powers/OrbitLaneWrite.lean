import OrbitLaneCoordinates

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitField
variable {J X E W : Type} [Fintype X] [Nonempty X] [PseudoMetricSpace E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {d k B N : ℕ}

/-- Local writing in one actual colour. `z` is the input in that lane and
`y` is its preimage field. There are no chosen coordinates or inverses in
the hypotheses. The error is measured after evaluation at the input. -/
theorem write_lane (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (a : J) (hk : k < d) (F : (X → ℂ) →ₗ[ℂ] W)
    (kill : ∀ x ∈ tail b a 0, F ((T^(k+1)) x) = 0)
    (z y : E → X → ℂ) (hz : BoundedField z) (hy : BoundedField y)
    (iz : ∀ x, z x ∈ tail b a 0) (iy : ∀ x, y x ∈ tail b a 0) (hn : B + 2*k ≤ N)
    {τ ε : ℝ} (hτ : 0 < τ) (he : 0 < ε)
    (sep : ∀ x, y x ≠ 0 → τ ≤ ‖F (z x)‖) :
    ∃ U : E → Cyclic (cont T), Regular U ∧ (∀ x, y x = 0 → U x = 0) ∧
      (∀ x, ∃ p : Polynomial ℂ, (↑(U x) : (X → ℂ) →L[ℂ] (X → ℂ)) =
        Polynomial.aeval (cont T) (Polynomial.X^B * p)) ∧
      TinyVector (fun x => (T^N) (y x) - (↑(U x) : (X → ℂ) →L[ℂ] (X → ℂ)) (z x)) ε := by
  have hd : 0 < d := by omega
  have zero (x : E) (hx : y x = 0) (i : ℕ) (hi : i < d) :
      entries b a y i x = 0 := by rw [entries,dif_pos hi,hx,map_zero]
  have rz := fun x => reconstruct b T ht a z hd x (iz x)
  have ry := fun x => reconstruct b T ht a y hd x (iy x)
  have good (x : E) (h : ∃ i < d, entries b a y i x ≠ 0) :
      τ ≤ ‖F (expansion (cont T) (b (a,⟨0,hd⟩)) (entries b a z) d x)‖ := by
    obtain ⟨i,hi,ne⟩ := h
    rw [rz]
    exact sep x (fun e => ne (zero x e i hi))
  obtain ⟨U,hu,off,pol,err⟩ := lane_interpolation b T ht a hk _ _ F kill
    (regular_entries b a z hz) (regular_entries b a y hy) hn hτ he good
  refine ⟨U,hu,fun x h => off x (zero x h),pol,?_⟩
  simpa only [rz,ry] using err

#print axioms write_lane
#check @write_lane
end OrbitRows.Splice.Geo
