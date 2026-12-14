import OrbitOld

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Build
open Module Layout Finset
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
  {n c d : ℕ} {g u : ℝ}
variable (b : Basis (J × Fin d) ℂ (X → ℂ)) (A B ρ : ℂ)
  (hg : 0 < g) (hr : 1 < ‖ρ‖) (hc : d+2 < c) (hu : 0 < u)

omit [Fintype X] [DecidableEq J] [DecidableEq X] in
theorem first_error {E : Type} [AddCommGroup E] [Module ℂ E] (l : Layout J E (n+2) c)
    (a : J) (i : ℕ) (h : i < l.width 1) :
    (l.Y^c) (l.h a 0 i) - (l.A • l.h a 0 i + l.B • l.Y (l.h a 0 i)) =
      l.g 0 • l.atom a 1 i := by
  have room := l.room 1
  rw [l.row_cross _ (by omega) (by omega), l.shift _ (by omega) (by omega),
    if_pos (by omega)]
  exact l.head a h

/-- Compare first with the actual one-step shift. This includes the
first gap vector on the final old head, with its correct coefficient. -/
theorem affine_old (n : ℕ) :
    let l := geometric b A B ρ n hg hr hc hu
    Bound (fun x : X => (l.Y^c) (unitCol (.inl x)) -
      (A • unitCol (.inl x) + B • l.Y (unitCol (.inl x)))) ((∑ i, price b i) * g) := by
  let l := geometric b A B ρ n hg hr hc hu
  let F := (l.Y^c - (A • (1 : Op (X ⊕ Fresh J d (n+2) c)) + B • l.Y)).comp
    (includeOld X (Fresh J d (n+2) c))
  have h (i : J × Fin d) : mass (F (b i)) ≤ g := by
    have hh : includeOld X (Fresh J d (n+2) c) (b i) = l.h i.1 0 i.2.val := by
      rw [include_basis]
      exact (retains b (rectangle d A B) (g : ℂ) ρ (Complex.ofReal_ne_zero.mpr hg.ne')
        hr (by omega : 0 < n+2) hc hu i.1 i.2).symm
    have hi := i.2.isLt
    have hh' : l.atom i.1 1 i.2.val =
        unitCol (freshIndex X J hc n 0 (.inl i)) :=
      fresh b A B ρ hg hr hc hu 0 (Nat.zero_le _) (.inl i)
    simp only [F,LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply,hh]
    have eq := first_error l i.1 i.2.val hi
    change (l.Y^c) (l.h i.1 0 i.2.val) -
      (A • l.h i.1 0 i.2.val + B • l.Y (l.h i.1 0 i.2.val)) = _ at eq
    rw [eq, hh', mass_smul]
    have hg0 : ‖l.g 0‖ = g := by
      change ‖((g * 4^(min 0 n) : ℝ) : ℂ)‖ = g
      simp [Complex.norm_real,Real.norm_of_nonneg hg.le]
    simp [hg0,mass,unitCol,apply_ite norm]
  have est := rect_budget b F h
  simp only [F,LinearMap.comp_apply,include_unit] at est
  exact est

#print axioms first_error
#print axioms affine_old
end OrbitRows.Build
