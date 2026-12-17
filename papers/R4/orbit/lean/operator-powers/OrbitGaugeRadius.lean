import OrbitGaugePair

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitInsert OrbitField Module Finset
open scoped ENNReal
variable {X Y Z J : Type} [Fintype X] [Fintype Y] (e : ((X ⊕ X) ⊕ Z) ≃ Y)
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {a : ℂ} {ha : a ≠ 0}
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {D D' : (Bool → Op X) → Op Y}
    {M C A R ε : ℝ}

theorem embed_size (p : Scale) (v : X ⊕ X → ℂ) :
    size p (embed e v) ≤ size p v := by
  letI : Fintype Z := Fintype.ofInjective (fun z => e (.inr z))
    (e.injective.comp Sum.inr_injective)
  by_cases hp : p.val = ∞
  · have eq : p = supScale := Subtype.ext hp
    subst p
    rw [size_sup,size_sup]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro i
    change ‖Sum.elim v (0 : Z → ℂ) (e.symm i)‖ ≤ ‖v‖
    cases e.symm i with
    | inl j => exact norm_le_pi_norm v j
    | inr => simp
  have pos := zero_lt_one.trans_le (real_one_le p hp)
  apply (Real.rpow_le_rpow_iff (size_nonneg _ _) (size_nonneg _ _) pos).mp
  rw [size_pow p hp,size_pow p hp,← e.sum_comp (fun i => ‖embed e v i‖ ^ p.val.toReal)]
  have hi (i) : embed e v (e i) = Sum.elim v (0 : Z → ℂ) i :=
    congrArg (Sum.elim v (0 : Z → ℂ)) (e.symm_apply_apply i)
  simp only [hi,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,norm_zero,
    Real.zero_rpow pos.ne',sum_const_zero,add_zero,le_refl]

variable {e} [DecidableEq X]

theorem Wiring.pair_bound (h : Wiring e G ha H F D D') (wa : ‖a‖ ≤ 1)
    (hc : Chart G C) (p : Scale) {u v : X → ℂ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    size p (H (pairAt e G ha u v)) ≤ Fintype.card (X ⊕ X) * (C*M) := by
  rw [pairAt,h.send,physical_change_slots]
  refine (embed_size e p _).trans ((size_le_sup p _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hn := zero_le_one.trans hc.one
  have side (z : X → ℂ) (hz : ‖z‖ ≤ M) : ‖G z‖ ≤ C*M := by
    have ht := hc.forward supScale z
    rw [size_sup,size_sup] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hz hn)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hn ((norm_nonneg _).trans hu))).mpr
  rintro (x|x)
  · exact (norm_le_pi_norm (G v) x).trans (side v hv)
  apply (norm_le_pi_norm (a • G u) x).trans
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) wa).trans (side u hu)

def ceiling (X : Type) [Fintype X] (C A R M : ℝ) :=
  Fintype.card (X ⊕ X) * (C * (A*R)) + Fintype.card (X ⊕ X) * (C*M)

variable {d B : ℕ} {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X}
    {U : (X → ℂ) → Act X}

theorem Wiring.ceiling (h : Wiring e G ha H F D D') (wa : ‖a‖ ≤ 1)
    (hc : Chart G C) (p : Scale) (hu : Box b T B U A R) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (v : X → ℂ) (hv : ‖v‖ ≤ M) (t : ℂ) (ht : ‖t‖ ≤ 1) (z : Y → ℂ) :
    size p (H (copyValue F D U z + pairAt e G ha 0 (t • v))) ≤ ceiling X C A R M := by
  rw [h.copied,map_add,← gauge_norm,map_add]
  refine (norm_add_le _ _).trans (add_le_add (h.pair_bound wa hc p (hu.value hA hR _)
    (hu.value hA hR _)) (h.pair_bound wa hc p ?_ ?_))
  · rw [norm_zero]
    exact (norm_nonneg _).trans hv
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv

theorem radius (m : ℕ) (C M : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (m:ℝ)+2 ≤ r ∧ C/r * M ≤ ε := by
  let r := max ((m:ℝ)+2) (C*M/ε)
  have hl : (m:ℝ)+2 ≤ r := le_max_left _ _
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  refine ⟨r,hr,hl,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_comm ε]
  exact (div_le_iff₀ he).mp (le_max_right _ _)

#print axioms embed_size
#print axioms Wiring.pair_bound
#print axioms Wiring.ceiling
#print axioms radius
#check @Wiring.ceiling
end OrbitRows.Splice.Geo.Carry
