import OrbitBlock
import Mathlib.Topology.Baire.CompleteMetrizable

set_option autoImplicit false
noncomputable section
namespace OrbitClosed
open Filter Topology Set Polynomial

variable {P : Type} [SemilatticeSup P] [OrderBot P]

/-- Characteristic functions in the product of discrete two-point spaces. -/
def ideals (P : Type) [SemilatticeSup P] [OrderBot P] : Set (P → Bool) :=
  {i | i ⊥ = true ∧ (∀ a b, a ≤ b → i b = true → i a = true) ∧
    (∀ a b, i a = true → i b = true → i (a ⊔ b) = true)}

abbrev Idl (P : Type) [SemilatticeSup P] [OrderBot P] := ↥(ideals P)

theorem ideals_closed : IsClosed (ideals P) := by
  have op (a : P) : IsOpen {i : P → Bool | i a = true} :=
    (isOpen_discrete {b : Bool | b = true}).preimage
      (continuous_apply a : Continuous (fun i : P → Bool => i a))
  have cl (a : P) : IsClosed {i : P → Bool | i a = true} :=
    isClosed_eq (continuous_apply a) continuous_const
  unfold ideals
  simp only [setOf_and, setOf_forall]
  refine (cl ⊥).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_imp (op b) (cl a)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_imp (op a) (isClosed_imp (op b) (cl (a ⊔ b)))

instance : CompactSpace (Idl P) :=
  isCompact_iff_compactSpace.mp (ideals_closed.isCompact)

def Below (I J : Idl P) : Prop := ∀ i, I.val i = true → J.val i = true

theorem trace_stable (I : Idl P) (s : Finset P) :
    ∀ᶠ J : Idl P in 𝓝 I, ∀ i ∈ s, J.val i = I.val i := by
  apply (eventually_all_finset s).mpr
  intro i _
  have cont : Continuous (fun J : Idl P => J.val i) :=
    (continuous_apply i : Continuous (fun f : P → Bool => f i)).comp continuous_subtype_val
  have op : IsOpen {J : Idl P | J.val i = I.val i} :=
    (isOpen_discrete {b : Bool | b = I.val i}).preimage cont
  exact op.mem_nhds (show I ∈ {J : Idl P | J.val i = I.val i} from rfl)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `L n I` is the finite head; `R n I` is a retraction onto the ambient
head, not onto `L n I`.  `test n i` reads the oblique colour component.
No closed graph, generator, density or compactness assumption occurs here. -/
structure Heads (P E : Type) [SemilatticeSup P] [OrderBot P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  M : Idl P → Submodule ℂ E
  L : ℕ → Idl P → Submodule ℂ E
  traces : ℕ → Finset P
  trace : ∀ n I J, (∀ i ∈ traces n, I.val i = J.val i) → L n I = L n J
  closed : ∀ n I, IsClosed (L n I : Set E)
  sub : ∀ n I, L n I ≤ M I
  mono : ∀ n I J, Below I J → L n I ≤ L n J
  R : ℕ → Idl P → E →L[ℂ] E
  approx : ℕ → ℕ → Idl P → E →L[ℂ] E
  finite : ∀ n m I J, (∀ i ∈ traces m, I.val i = J.val i) → approx n m I = approx n m J
  uniform : ∀ n, TendstoUniformly (approx n) (R n) atTop
  trunc : ∀ I x, Tendsto (fun n => R n I x) atTop (𝓝 x)
  fixes : ∀ n I J x, x ∈ L n J → R n I x = x
  maps : ∀ n I x, x ∈ M I → R n I x ∈ L n I
  limit : ∀ I, IsClosed (M I : Set E)
  test : ℕ → P → E →ₗ[ℂ] E
  miss : ∀ n i J, J.val i ≠ true → ∀ x, x ∈ L n J → test n i x = 0
  hit : ∀ I i, I.val i = true → i ≠ ⊥ → ∀ᶠ n in atTop, ∃ x ∈ L n I, test n i x ≠ 0

namespace Heads
variable (h : Heads P E)

theorem mem_iff (I : Idl P) (x : E) :
    x ∈ h.M I ↔ ∀ n, h.R n I x ∈ h.L n I := by
  refine ⟨fun hx n => h.maps n I x hx, fun hx => ?_⟩
  exact (h.limit I).mem_of_tendsto (h.trunc I x) (Eventually.of_forall fun n => h.sub n I (hx n))

theorem monotone (I J : Idl P) (le : Below I J) : h.M I ≤ h.M J := by
  intro x hx
  exact (h.limit J).mem_of_tendsto (h.trunc I x) (Eventually.of_forall fun n =>
    h.sub n J (h.mono n I J le (h.maps n I x hx)))

theorem continuous_R (n : ℕ) : Continuous (h.R n) := by
  apply (h.uniform n).continuous
  refine Eventually.of_forall fun m => continuous_iff_continuousAt.mpr fun I => ?_
  exact (tendsto_const_nhds (x := h.approx n m I)).congr' ((trace_stable I (h.traces m)).mono
    fun J he => (h.finite n m J I he).symm)

theorem closed_graph : IsClosed {z : E × Idl P | z.1 ∈ h.M z.2} := by
  simp only [h.mem_iff, setOf_forall]
  apply isClosed_iInter
  intro n
  refine isClosed_iff_frequently.mpr fun z hz => ?_
  have ev : ∀ᶠ w : E × Idl P in 𝓝 z, h.L n w.2 = h.L n z.2 :=
    (continuous_snd.tendsto z).eventually
      ((trace_stable z.2 (h.traces n)).mono fun J he => h.trace n J z.2 he)
  have cl := (h.closed n z.2).preimage (((h.continuous_R n).comp
    (continuous_snd : Continuous (Prod.snd : E × Idl P → Idl P))).clm_apply continuous_fst)
  exact isClosed_iff_frequently.mp cl z ((hz.and_eventually ev).mono fun w hw => by
    change h.R n w.2 w.1 ∈ h.L n z.2
    rw [← hw.2]
    exact hw.1)

def gather (D : Set (Idl P)) : Set E := {x | ∃ I ∈ D, x ∈ h.M I}

def recover (C : Set E) : Set (Idl P) := {I | (h.M I : Set E) ⊆ C}

theorem closed_gather (D : Set (Idl P)) (hd : IsClosed D) : IsClosed (h.gather D) := by
  have he : h.gather D = Prod.fst '' ((Prod.snd ⁻¹' D) ∩
      {z : E × Idl P | z.1 ∈ h.M z.2}) := by
    ext x
    exact ⟨fun ⟨I,hi,hx⟩ => ⟨(x,I), ⟨hi,hx⟩, rfl⟩, fun ⟨z,⟨hi,hx⟩,hz⟩ =>
      ⟨z.2, hi, hz ▸ hx⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((hd.preimage continuous_snd).inter h.closed_graph)

theorem closed_recover (C : Set E) (hc : IsClosed C) : IsClosed (h.recover C) := by
  refine isClosed_iff_frequently.mpr fun I hi x hx => ?_
  apply hc.mem_of_tendsto (h.trunc I x)
  apply Eventually.of_forall
  intro n
  obtain ⟨J,hj,he⟩ := (hi.and_eventually (trace_stable I (h.traces n))).exists
  apply hj
  apply h.sub n J
  rw [h.trace n J I he]
  exact h.maps n I x hx

def avoids (I : Idl P) (i : P) : Set (h.M I) :=
  {x | x.val ∉ h.gather {J | J.val i ≠ true}}

theorem avoids_open (I : Idl P) (i : P) : IsOpen (h.avoids I i) := by
  have cont : Continuous (fun J : Idl P => J.val i) :=
    (continuous_apply i : Continuous (fun f : P → Bool => f i)).comp continuous_subtype_val
  have cl : IsClosed {J : Idl P | J.val i ≠ true} :=
    (isClosed_discrete {b : Bool | b ≠ true}).preimage cont
  exact ((h.closed_gather _ cl).preimage continuous_subtype_val).isOpen_compl

theorem avoids_dense (I : Idl P) (i : P) (hi : I.val i = true) (hne : i ≠ ⊥) :
    Dense (h.avoids I i) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨n,⟨z,hz,hnz⟩,hn⟩ := ((h.hit I i hi hne).and
    ((h.trunc I x.val).eventually (Metric.ball_mem_nhds x.val hr))).exists
  let y := h.R n I x.val
  have hy : y ∈ h.L n I := h.maps n I x.val x.property
  have good (w : E) (hw : w ∈ h.L n I) (bw : w ∈ Metric.ball x.val r)
      (nw : h.test n i w ≠ 0) : (Metric.ball x r ∩ h.avoids I i).Nonempty := by
    refine ⟨⟨w,h.sub n I hw⟩,bw,?_⟩
    rintro ⟨J,hj,hjw⟩
    have hl : w ∈ h.L n J := by
      have ha := h.maps n J w hjw
      rw [h.fixes n J I w hw] at ha
      exact ha
    exact nw (h.miss n i J hj w hl)
  by_cases hy0 : h.test n i y = 0
  · have cont : Continuous (fun t : ℂ => y + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have nb : ∀ᶠ t : ℂ in 𝓝[≠] 0, y + t • z ∈ Metric.ball x.val r := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (cont.tendsto 0).eventually (Metric.isOpen_ball.mem_nhds
        (by simpa only [zero_smul,add_zero] using (show y ∈ Metric.ball x.val r from hn)))
    obtain ⟨t,bt,ht⟩ := (nb.and (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from
      self_mem_nhdsWithin)).exists
    refine good _ ((h.L n I).add_mem hy ((h.L n I).smul_mem t hz)) bt ?_
    rw [map_add, hy0, zero_add, map_smul]
    exact smul_ne_zero ht hnz
  · exact good _ hy hn hy0

/-- An intrinsic description independent of the operator and power. -/
def generators (I : Idl P) : Set (h.M I) :=
  {x | ∀ J, x.val ∈ h.M J → Below I J}

theorem generic [Countable P] [CompleteSpace E] (I : Idl P) :
    Dense (h.generators I) ∧ IsGδ (h.generators I) := by
  letI : CompleteSpace (h.M I) := (h.limit I).completeSpace_coe
  let A := {i : P // I.val i = true ∧ i ≠ ⊥}
  have he : h.generators I = ⋂ i : A, h.avoids I i.val := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro hx i ⟨J,hj,hjx⟩
      exact hj (hx J hjx i.val i.property.1)
    · intro hx J hj i hi
      by_cases hb : i = ⊥
      · rw [hb]
        exact J.property.1
      by_contra hni
      exact hx ⟨i,hi,hb⟩ ⟨J,hni,hj⟩
  rw [he]
  exact ⟨dense_iInter_of_isOpen (fun i => h.avoids_open I i.val)
    (fun i => h.avoids_dense I i.val i.property.1 i.property.2),
    IsGδ.iInter fun i => (h.avoids_open I i.val).isGδ⟩

theorem reflects [Countable P] [CompleteSpace E] (I J : Idl P) :
    h.M I ≤ h.M J ↔ Below I J := by
  refine ⟨fun le => ?_, h.monotone I J⟩
  obtain ⟨x,hx⟩ := (h.generic I).1.nonempty
  exact hx J (le x.property)

def down (D : Set (Idl P)) : Prop := ∀ I J, Below I J → J ∈ D → I ∈ D

theorem recover_gather [Countable P] [CompleteSpace E] (D : Set (Idl P)) (hd : down D) :
    h.recover (h.gather D) = D := by
  ext I
  constructor
  · intro hi
    obtain ⟨x,hx⟩ := (h.generic I).1.nonempty
    obtain ⟨J,hj,hjx⟩ := hi x.property
    exact hd I J (hx J hjx) hj
  · exact fun hi _ hx => ⟨I,hi,hx⟩

def orbit (T : E →L[ℂ] E) (x : E) : Set E :=
  closure {y | ∃ n : ℕ, 0 ≤ n ∧ (T ^ n) x = y}

theorem orbit_minimal (T : E →L[ℂ] E) (C : Set E) (hc : IsClosed C)
    (hi : MapsTo T C C) {x : E} (hx : x ∈ C) : orbit T x ⊆ C := by
  refine closure_minimal ?_ hc
  rintro _ ⟨n,_,rfl⟩
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply]; exact hi (ih n.zero_le)

theorem mem_orbit (T : E →L[ℂ] E) (x : E) : x ∈ orbit T x :=
  subset_closure ⟨0, le_rfl, by simp⟩

def classifies (T : E →L[ℂ] E) : Prop :=
  ∀ U : Submodule ℂ E, IsClosed (U : Set E) → (MapsTo T (U : Set E) U ↔ ∃ I, U = h.M I)

def polynomialSpace (T : E →L[ℂ] E) (x : E) : Submodule ℂ E where
  carrier := range fun p : ℂ[X] => aeval T p x
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨r,rfl⟩
    exact ⟨p+r, by simp⟩
  smul_mem' := by
    rintro c _ ⟨p,rfl⟩
    exact ⟨C c * p, by simp [ContinuousLinearMap.mul_apply,ContinuousLinearMap.algebraMap_apply]⟩

theorem poly_invariant (T : E →L[ℂ] E) (x : E) :
    MapsTo T (polynomialSpace T x : Set E) (polynomialSpace T x) := by
  rintro _ ⟨p,rfl⟩
  exact ⟨X * p, by simp [ContinuousLinearMap.mul_apply]⟩

theorem orbit_shape (T U : E →L[ℂ] E) (ht : h.classifies T)
    (hp : ∀ x, orbit U x = closure (range fun p : ℂ[X] => aeval T p x))
    (x : E) : ∃ I, orbit U x = (h.M I : Set E) := by
  have hi := (poly_invariant T x).closure T.continuous
  obtain ⟨I,he⟩ := (ht (polynomialSpace T x).topologicalClosure
    isClosed_closure).mp hi
  rw [hp]
  exact ⟨I,congrArg (fun V : Submodule ℂ E => (V : Set E)) he⟩

theorem classify_power (T : E →L[ℂ] E) (ht : h.classifies T) (q : ℕ)
    (hp : ∀ x, orbit (T ^ q) x = closure (range fun p : ℂ[X] => aeval T p x)) :
    h.classifies (T ^ q) := by
  intro V hv
  refine Iff.trans ?_ (ht V hv)
  constructor
  · intro hi x hx
    have hy := orbit_minimal (T ^ q) _ hv hi hx
    rw [hp] at hy
    exact hy (subset_closure ⟨X, by simp⟩)
  · intro hi x hx
    clear hp
    induction q with
    | zero => simpa using hx
    | succ q ih => rw [pow_succ',ContinuousLinearMap.mul_apply]; exact hi ih

theorem exact_generators [Countable P] [CompleteSpace E] (U : E →L[ℂ] E)
    (hu : h.classifies U) (shape : ∀ x, ∃ I, orbit U x = (h.M I : Set E)) (I : Idl P) :
    {x : h.M I | orbit U x.val = (h.M I : Set E)} = h.generators I := by
  have inv (J : Idl P) := (hu (h.M J) (h.limit J)).mpr ⟨J,rfl⟩
  ext x
  constructor
  · intro hx J hj
    have hs := orbit_minimal U _ (h.limit J) (inv J) hj
    rw [show orbit U x.val = (h.M I : Set E) from hx] at hs
    exact (h.reflects I J).mp hs
  · intro hx
    obtain ⟨J,he⟩ := shape x.val
    refine Subset.antisymm (orbit_minimal U _ (h.limit I) (inv I) x.property) ?_
    have hj := mem_orbit U x.val
    rw [he] at hj ⊢
    exact h.monotone I J (hx J hj)

theorem gather_recover (U : E →L[ℂ] E)
    (shape : ∀ x, ∃ I, orbit U x = (h.M I : Set E)) (C : Set E)
    (hc : IsClosed C) (hi : MapsTo U C C) : h.gather (h.recover C) = C := by
  ext x
  constructor
  · rintro ⟨I,hI,hx⟩
    exact hI hx
  · intro hx
    obtain ⟨I,he⟩ := shape x
    have hs := orbit_minimal U C hc hi hx
    have hm := mem_orbit U x
    rw [he] at hs hm
    exact ⟨I,hs,hm⟩

def closedEquiv [Countable P] [CompleteSpace E] (U : E →L[ℂ] E)
    (hu : h.classifies U) (shape : ∀ x, ∃ I, orbit U x = (h.M I : Set E)) :
    {D : Set (Idl P) // IsClosed D ∧ down D} ≃
    {C : Set E // IsClosed C ∧ MapsTo U C C} where
  toFun D := ⟨h.gather D.val, h.closed_gather D.val D.property.1, by
    rintro _ ⟨I,hi,hx⟩
    exact ⟨I,hi,((hu (h.M I) (h.limit I)).mpr ⟨I,rfl⟩) hx⟩⟩
  invFun C := ⟨h.recover C.val, h.closed_recover C.val C.property.1, by
    intro I J he hj x hx
    exact hj (h.monotone I J he hx)⟩
  left_inv D := Subtype.ext (h.recover_gather _ D.property.2)
  right_inv C := Subtype.ext (h.gather_recover U shape _ C.property.1 C.property.2)

/-- Includes the empty family. The displayed equivalence is the actual union
of the fibres and its inverse tests inclusion of the whole fibre. -/
def Result (T : E →L[ℂ] E) : Prop :=
  (∀ x, ∃ I, ∀ q : ℕ, 0 < q → ∀ N : ℕ,
    closure {y | ∃ n : ℕ, N ≤ n ∧ ((T ^ q) ^ n) x = y} = (h.M I : Set E)) ∧
  (∀ I, Dense (h.generators I) ∧ IsGδ (h.generators I)) ∧
  ∀ q : ℕ, 0 < q → h.classifies (T ^ q) ∧
    (∀ I, {x : h.M I | orbit (T ^ q) x.val = (h.M I : Set E)} = h.generators I) ∧
    ∃ e : {D : Set (Idl P) // IsClosed D ∧ down D} ≃
      {C : Set E // IsClosed C ∧ MapsTo (T ^ q) C C},
      (∀ D, (e D).val = h.gather D.val) ∧ ∀ C, (e.symm C).val = h.recover C.val

theorem classify_all [Countable P] [CompleteSpace E] (T : E →L[ℂ] E) (ht : h.classifies T)
    (hp : ∀ q : ℕ, 0 < q → ∀ (x : E) (N : ℕ),
      closure {y | ∃ n : ℕ, N ≤ n ∧ ((T ^ q) ^ n) x = y} =
        closure (range fun p : ℂ[X] => aeval T p x)) : h.Result T := by
  have shape (q : ℕ) (hq : 0 < q) := h.orbit_shape T (T ^ q) ht (fun x => hp q hq x 0)
  refine ⟨?_, h.generic, fun q hq => ?_⟩
  · intro x
    obtain ⟨I,he⟩ := shape 1 Nat.zero_lt_one x
    refine ⟨I,fun q hq N => ?_⟩
    rw [hp q hq]
    exact (hp 1 Nat.zero_lt_one x 0).symm.trans he
  · have hs := h.classify_power T ht q (fun x => hp q hq x 0)
    exact ⟨hs, h.exact_generators _ hs (shape q hq),
      h.closedEquiv _ hs (shape q hq), fun _ => rfl, fun _ => rfl⟩

open OrbitLimit

/-- All data are independent of the limiting operator. The join relation
only needs approximation by linear combinations of the two colours. -/
structure Writes (h : Heads P E) (s : Sections E) where
  color : P → Set E
  zero : ∀ y ∈ color ⊥, y = 0
  join : ∀ a i j, a ≤ i ⊔ j → color a ⊆
    closure (Submodule.span ℂ (color i ∪ color j) : Set E)
  cover : ∀ n I, h.L n I ≤ Submodule.span ℂ {y | ∃ i, I.val i = true ∧ y ∈ color i}
  preserves : ∀ n I, ∀ᶠ m in atTop, ∀ x ∈ h.L n I, s.S m x ∈ h.L m I
  write : ∀ I x, x ∉ h.M I → ∃ i, I.val i ≠ true ∧
    ∀ y ∈ color i, ∃ (c : ℂ) (e B D : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      Tendsto D atTop (𝓝 0) ∧ (∀ᶠ r in atTop, ∀ᶠ m in atTop,
        ∃ l : Lift s m (e m) (B r), ‖l.U (s.P m (c • x)) - y‖ ≤ D r)

theorem classify_from_writes (s : Sections E) (w : Writes h s)
    (T : E →L[ℂ] E) (ht : ∀ x, Tendsto (fun j => s.S j x) atTop (𝓝 (T x)))
    (hp : ∀ x, orbit T x = closure (range fun p : ℂ[X] => aeval T p x)) :
    h.classifies T := by
  classical
  intro V hv
  constructor
  · intro hi
    let f : P → Bool := fun i => decide (w.color i ⊆ (V : Set E))
    have hf (i : P) : f i = true ↔ w.color i ⊆ (V : Set E) := by simp [f]
    have mem (a i j : P) (ha : a ≤ i ⊔ j) (hi : f i = true) (hj : f j = true) :
        w.color a ⊆ (V : Set E) := by
      apply (w.join a i j ha).trans
      apply closure_minimal _ hv
      exact (Submodule.span_le.mpr (union_subset ((hf i).mp hi) ((hf j).mp hj)) :
        Submodule.span ℂ _ ≤ V)
    let I : Idl P := ⟨f, by
      refine ⟨(hf ⊥).mpr ?_, fun a b hab hb => (hf a).mpr ?_,
        fun a b ha hb => (hf _).mpr (mem _ a b le_rfl ha hb)⟩
      · intro y hy
        rw [w.zero y hy]
        exact V.zero_mem
      · exact mem a b b (hab.trans le_sup_left) hb hb⟩
    refine ⟨I,le_antisymm ?_ ?_⟩
    · intro x hx
      by_contra hnx
      obtain ⟨i,hni,hw⟩ := w.write I x hnx
      apply hni
      apply (hf i).mpr
      intro y hy
      obtain ⟨c,e,B,D,he,hd,hw'⟩ := hw y hy
      have hs := orbit_minimal T V hv hi (V.smul_mem c hx)
      rw [hp] at hs
      exact hs (target s T (c • x) y ht e B D he hd hw')
    · intro x hx
      apply hv.mem_of_tendsto (h.trunc I x)
      refine Eventually.of_forall fun n => ?_
      have hs : h.L n I ≤ V := by
        apply (w.cover n I).trans
        apply Submodule.span_le.mpr
        rintro y ⟨i,hi',hy⟩
        exact (hf i).mp hi' hy
      exact hs (h.maps n I x hx)
  · rintro ⟨I,rfl⟩ x hx
    apply (h.limit I).mem_of_tendsto ((T.continuous.tendsto x).comp (h.trunc I x))
    apply Eventually.of_forall
    intro n
    apply (h.limit I).mem_of_tendsto (ht (h.R n I x))
    filter_upwards [w.preserves n I] with m hm
    exact h.sub m I (hm _ (h.maps n I x hx))

end Heads

open OrbitLimit

variable {A : Type} {F : A → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℂ (F i)]

/-- The topology, Baire argument and closed-set classification require only
finite-head geometry and writes, not an assumed classification of invariant
linear subspaces. The same exponents approximate the polynomial on all spaces. -/
theorem realize_closed [Countable P] [∀ i, CompleteSpace (F i)]
    (s : ∀ i, Sections (F i)) (visits : ∀ q : ℕ, 0 < q → Visits s q)
    (h : ∀ i, Heads P (F i)) (w : ∀ i, Heads.Writes (h i) (s i)) :
    ∃ T : ∀ i, F i →L[ℂ] F i,
      (∀ i, ‖T i‖ ≤ (s i).C) ∧
      (∀ i x, Tendsto (fun j => (s i).S j x) atTop (𝓝 (T i x))) ∧
      (∀ q : ℕ, 0 < q → ∀ p, OrbitPower.Approx T q p) ∧
      ∀ i, (h i).Result (T i) := by
  obtain ⟨T,bound,lim,approx⟩ := realize_orbits s visits
  refine ⟨T,bound,lim,fun q hq => (approx q hq).1,fun i => ?_⟩
  apply (h i).classify_all (T i) _ (fun q hq => (approx q hq).2 i)
  apply (h i).classify_from_writes (s i) (w i) (T i) (lim i)
  intro x
  simpa only [pow_one] using (approx 1 Nat.zero_lt_one).2 i x 0

#print axioms ideals_closed
#print axioms trace_stable
#print axioms Heads.mem_iff
#print axioms Heads.monotone
#print axioms Heads.continuous_R
#print axioms Heads.closed_graph
#print axioms Heads.closed_gather
#print axioms Heads.closed_recover
#print axioms Heads.avoids_open
#print axioms Heads.avoids_dense
#print axioms Heads.generic
#print axioms Heads.reflects
#print axioms Heads.recover_gather
#print axioms Heads.orbit_minimal
#print axioms Heads.mem_orbit
#print axioms Heads.poly_invariant
#print axioms Heads.orbit_shape
#print axioms Heads.classify_power
#print axioms Heads.exact_generators
#print axioms Heads.gather_recover
#print axioms Heads.classify_all
#print axioms Heads.classify_from_writes
#print axioms realize_closed
#check @realize_closed
end OrbitClosed
