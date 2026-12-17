import OrbitGaugeRadius

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitField OrbitClosed.Energy Module

variable {X Y Z J : Type} [Fintype X] [Fintype Y]
    {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)}
    {a : ℂ} {ha : a ≠ 0} {e : ((X ⊕ X) ⊕ Z) ≃ Y}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {D D' : (Bool → Op X) → Op Y}
    {p : Scale} {n : ℕ} {r ε δ C M : ℝ}
    {V : (Y → ℂ) → Act Y} {Q : (Y → ℂ) → Y → ℂ}

def Meets (p : Scale) (n : ℕ) (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (V : (Y → ℂ) → Act Y) (Q : (Y → ℂ) → Y → ℂ) (ε : ℝ) : Prop :=
  (∀ x, size p x ≤ (n:ℝ)+2 → size p (V x x - Q x) ≤ ε) ∧
  ∀ x y, size p (H (V x x - V y y)) ≤ size p (H (Q x - Q y)) +
    ε * size p (H (x-y))

theorem Residual.meets [DecidableEq Y] (h : Residual p r H V Q δ)
    (hc : Chart H C) (hr : 0 < r) (hn : (n:ℝ)+2 ≤ r)
    (bound : ∀ z, size p (H (Q z)) ≤ M)
    (pay : C/r * M ≤ ε/3) (he : 0 < ε) (hd : δ ≤ ε/3+ε/3) :
    Meets p n H V Q ε := by
  refine ⟨fun x hx => (h.physical hr x (hx.trans hn)).trans (by linarith),?_⟩
  intro x y
  exact (h.auxiliary hc hr bound pay x y).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) (size_nonneg _ _)))

def charge (w : ℝ) (g : (X → ℂ) → ℝ) (x : X → ℂ) : ℂ :=
  ((w * fire (g x) : ℝ) : ℂ)

omit [Fintype X] in
theorem charge_le {w : ℝ} (hw : ‖w‖ ≤ 1) (g : (X → ℂ) → ℝ) (x : X → ℂ) :
    ‖charge w g x‖ ≤ 1 := by
  rw [charge,Complex.norm_real,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  rw [Real.norm_of_nonneg (fire_range _).1]
  exact (fire_range _).2

def ideal (e : ((X ⊕ X) ⊕ Z) ≃ Y) (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    {a : ℂ} (ha : a ≠ 0) (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (U : (X → ℂ) → Act X) (v : X → ℂ) (t : (X → ℂ) → ℂ) (z : Y → ℂ) :=
  pairAt e G ha (U (F false z) (F false z)) (U (F true z) (F true z)) +
    pairAt e G ha 0 (t (F false z) • v)

theorem Wiring.free (h : Wiring e G ha H F D D') (U : (X → ℂ) → Act X) (v : X → ℂ) :
    ideal e G ha F U v (fun _ => 0) = copyValue F D U := by
  funext z
  rw [ideal,h.copied,zero_smul,show pairAt e G ha 0 0 = 0 by
    rw [equal_pair,map_zero],add_zero]

theorem Wiring.insert (h : Wiring e G ha H F D D')
    {U : (X → ℂ) → Act X} {V' : (Y → ℂ) → Act Y} {v : X → ℂ}
    {w : ℝ} {g : (X → ℂ) → ℝ} (base : Residual p r H V (copyValue F D U) δ)
    (add : Both p H (fun z => (pulse p r w (F false) g z : ℂ) • pairAt e G ha 0 v -
      V' z z) δ) :
    Residual p r H (fun z => V z + V' z) (ideal e G ha F U v (charge w g)) (δ+δ) := by
  let f := fun z => pairAt e G ha 0 (charge w g (F false z) • v)
  have eq : ideal e G ha F U v (charge w g) = fun z => copyValue F D U z + f z := by
    funext z
    rw [h.copied]
    rfl
  rw [eq]
  apply base.insert
  simpa only [f,paid_pair,smul_smul,charge,pulse,Complex.ofReal_mul] using add

variable [DecidableEq X] [DecidableEq Y] {d B : ℕ} {A R N : ℝ}
    {b : Basis (J × Fin d) ℂ (X → ℂ)} {T : Op X} {U : (X → ℂ) → Act X}

theorem Wiring.finish (h : Wiring e G ha H F D D') (wa : ‖a‖ ≤ 1)
    (hc : Chart G C) (hc' : Chart H N) (hu : Box b T B U A R) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hr : 0 < r) (hn : (n:ℝ)+2 ≤ r)
    (pay : N/r * Carry.ceiling X C A R M ≤ ε/3) (he : 0 < ε) (hd : δ ≤ ε/3+ε/3)
    {v : X → ℂ} (hv : ‖v‖ ≤ M) {t : (X → ℂ) → ℂ} (ht : ∀ x, ‖t x‖ ≤ 1)
    (err : Residual p r H V (ideal e G ha F U v t) δ) :
    Meets p n H V (ideal e G ha F U v t) ε := by
  apply err.meets hc' hr hn _ pay he hd
  intro z
  have hz := h.ceiling wa hc p hu hA hR v hv _ (ht (F false z)) z
  rw [h.copied] at hz
  exact hz

#print axioms Residual.meets
#print axioms charge_le
#print axioms Wiring.free
#print axioms Wiring.insert
#print axioms Wiring.finish
#check @Wiring.insert
end OrbitRows.Splice.Geo.Carry
