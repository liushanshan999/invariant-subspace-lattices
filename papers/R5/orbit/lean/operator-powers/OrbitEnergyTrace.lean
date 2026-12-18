import OrbitEnergySup

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open OrbitRows.Splice.Geo Finset Metric
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {N j : ℕ} {i : P} {p : ℝ}

structure Traces (c : Cuts P E) (i : P) (j : ℕ) where
  J : Finset (Idl P)
  nonempty : J.Nonempty
  miss : ∀ I ∈ J, I.val i ≠ true
  covers : ∀ I : Idl P, I.val i ≠ true → ∃ K ∈ J,
    ∀ l ∈ c.traces j, I.val l = K.val l

/-- There is a finite nonempty representative family for *all* ideals
omitting the distinguished colour, not just a prescribed finite list. -/
theorem representatives (c : Cuts P E) (hi : i ≠ ⊥) (j : ℕ) : Nonempty (Traces c i j) := by
  classical
  let f := fun a : P => decide (a = ⊥)
  have eq (a : P) : f a = true ↔ a = ⊥ := by simp [f]
  have hid : f ∈ ideals P := by
    refine ⟨(eq _).mpr rfl,fun a b h hb => (eq _).mpr ?_,fun a b ha hb => (eq _).mpr ?_⟩
    · exact le_bot_iff.mp (h.trans (eq b |>.mp hb).le)
    rw [(eq a).mp ha,(eq b).mp hb,sup_idem]
  let D := {I : Idl P // I.val i ≠ true}
  let d : D := ⟨⟨f,hid⟩,fun h => hi ((eq i).mp h)⟩
  let label := fun I : D => fun a : ↥(c.traces j) => I.val.val a.val
  have pick (t : ↥(Set.range label)) : ∃ I : D, label I = t.val := t.property
  choose pickI picked using pick
  let image := fun t : ↥(Set.range label) => (pickI t).val
  obtain ⟨J,hJ⟩ := (Set.finite_range image).exists_finset_coe
  have covers (I : D) : ∃ K ∈ J, ∀ l ∈ c.traces j, I.val.val l = K.val l := by
    let t : ↥(Set.range label) := ⟨label I,I,rfl⟩
    have hi' : image t ∈ (J : Set (Idl P)) := by rw [hJ]; exact ⟨t,rfl⟩
    exact ⟨image t,hi',fun l hl => (congrFun (picked t) ⟨l,hl⟩).symm⟩
  obtain ⟨K,hK,_⟩ := covers d
  refine ⟨J,⟨K,hK⟩,?_,fun I h => covers ⟨I,h⟩⟩
  intro I h
  have hm : I ∈ (J : Set (Idl P)) := h
  rw [hJ] at hm
  obtain ⟨t,rfl⟩ := hm
  exact (pickI t).property

namespace Traces
variable (t : Traces c i j)

theorem returns (h : N ≤ j) (I : Idl P) (hi : I.val i ≠ true) :
    ∃ K ∈ t.J, c.prod N j I = c.prod N j K ∧ c.L N I = c.L N K ∧ c.L j I = c.L j K := by
  obtain ⟨K,hK,eq⟩ := t.covers I hi
  exact ⟨K,hK,c.finite _ _ _ _ eq,c.trace N I K (fun l hl => eq l (c.grow h hl)),
    c.trace j I K eq⟩

theorem maps (h : N ≤ j) (I : Idl P) (hi : I.val i ≠ true) :
    ∃ K ∈ t.J, ∀ y ∈ c.L j I, c.prod N j K y ∈ c.L N K := by
  obtain ⟨K,hK,_,_,eq⟩ := t.returns h I hi
  rw [eq]
  exact ⟨K,hK,c.maps N j K h⟩

theorem vanishes (h : N ≤ j) (I : Idl P) (hi : I.val i ≠ true)
    (x : E) (hx : x ∈ c.L j I) (H : E → W) :
    minGap t.J t.nonempty (fun K y => H (c.prod N j K y))
      (fun K => H '' (c.L N K : Set E)) x = 0 := by
  obtain ⟨K,hK,good⟩ := t.maps h I hi
  exact minGap_zero _ _ _ _ x K hK ⟨_,good x hx,rfl⟩

/-- The finite minimum is exactly the lower bound test over all omitted
ideals, simultaneously for every input and every real threshold. -/
theorem exact_min (h : N ≤ j) (H : E → W) (x : E) (r : ℝ) :
    r ≤ minGap t.J t.nonempty (fun K y => H (c.prod N j K y))
      (fun K => H '' (c.L N K : Set E)) x ↔
    ∀ I : Idl P, I.val i ≠ true → ∀ y ∈ c.L N I, r ≤ dist (H (c.prod N j I x)) (H y) := by
  have ne (K : Idl P) : (H '' (c.L N K : Set E)).Nonempty := ⟨_,0,(c.L N K).zero_mem,rfl⟩
  unfold minGap
  constructor
  · intro hv I hi y hy
    obtain ⟨K,hK,hp,he,_⟩ := t.returns h I hi
    rw [he] at hy
    rw [hp]
    have hk := hv.trans (inf'_le (fun J => infDist (H (c.prod N j J x))
      (H '' (c.L N J : Set E))) hK)
    exact (le_infDist (ne K)).mp hk ⟨y,hy,rfl⟩
  intro hv
  refine le_inf' _ _ fun K hK => (le_infDist (ne K)).mpr ?_
  rintro _ ⟨y,hy,rfl⟩
  exact hv K (t.miss K hK) y hy

end Traces

def traceReader (s : Slots w p) (N : ℕ) (t : ∀ j, Traces c i j) (H : E → W)
    (cost : ∀ x y, c.p N x = x → c.p N y = y → dist (H x) (H y) ≤ 2 * (‖w.G N (x-y)‖ / s.C N)) :
    Reader s N W where
  J j := (t j).J
  nonempty j := (t j).nonempty
  H := H
  cost := cost
  M I := H '' (c.L N I : Set E)

#print axioms representatives
#print axioms Traces.returns
#print axioms Traces.maps
#print axioms Traces.vanishes
#print axioms Traces.exact_min
#check @Traces.exact_min
end OrbitClosed.Energy
