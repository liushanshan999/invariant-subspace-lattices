import OrbitWriterAdvanceFix
import OrbitWriterAdvanceRun

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Writer
open OrbitSeq OrbitClosed Module OrbitInsert Build Carry Finset
attribute [local instance] dockDec writerDec sideEq

variable {J X P : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [SemilatticeSup P] [OrderBot P] {d n m : ℕ}
    (b : Basis (J × Fin d) ℂ (X → ℂ)) (T : Op X) (ht : Extends b T)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)
    {table : Menu b} {C A R β r η ζ ℓ : ℝ}
    (p₀ : Prepay table G ha n C A R β) (l : J ↪ P) (q : Fin m → Rule J)

include ht in
/-- The targets are chosen only after the auxiliary length has been
fixed, and before the new chains. Both matrix estimates and all the
retractions belong to this one choice of chains. -/
theorem complete [Nonempty X] (hd : 1 < d) (h : Good T r) (h' : Good (G.conj T) r)
    (hη : 0 < η) (hr : 1+η ≤ r) (hz : 0 < ζ) (hc : Chart G C)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (wa : ‖a‖ ≤ 1) (hb : 0 < β) (hl : 0 < ℓ)
    (empty : ∅ ∈ Set.range (marks l)) (rules : CompleteRules (Set.range (marks l)) q) :
    Nonempty (Step T p₀ l m r ζ ℓ) := by
  let B := floorBand J
  have hd₀ := Nat.zero_lt_of_lt hd
  obtain ⟨ρ,hρ,cap,pow⟩ := Growth.slow_weight d hη
  obtain ⟨M,_,c,cut,_,deg,_,len,u,make⟩ :=
    pure_writes b T hd₀ ht G ha ρ hρ B (Set.range (marks l)) empty q rules p₀.small hz hb
  obtain ⟨w,serve⟩ := targets (P := Set.range (marks l)) p₀ empty hb hl c B m
  obtain ⟨t,s,_,_,small,W,Waux,p,p',ext,ext',_,comm,low,low',pure,ideals,_,_,hit,poly⟩ :=
    make table.items w
  obtain ⟨grow,gap,size⟩ := sizes B m hd cut
  obtain ⟨good,stable⟩ := estimate (J := J) (c := c) (B := B) (m := m)
    hd hρ (cap.trans hr) h h' low
  obtain ⟨good',stable'⟩ := estimate (J := J) (c := c) (B := B) (m := m)
    hd hρ (cap.trans hr) h' h' low'
  have commute : ∀ x, H G ha c B m J d (W x) = Waux (H G ha c B m J d x) := comm
  refine ⟨⟨c,ρ,W,Waux,p,p',ext,ext',conj_eq commute,grow,gap,good,good',stable,stable',
    shift J c B m hρ pow,?_,?_,?_,?_⟩⟩
  · intro j
    rw [← route_old b G ha]
    exact pure j
  · intro I
    rw [← route_old b G ha]
    exact (ideals (marks l I) ⟨I,rfl⟩).1
  · intro I k
    exact fix_of_read l p small hb.le I k ((ideals (marks l I) ⟨I,rfl⟩).2 k)
  let I := Ico B d
  let S := JoinPrice.degrees I B c
  let Q := (coeffMap (OrbitInsert.nodes (ι := J)) M c I).comp (readMap b hd₀)
  have lift : Lift b T B S Q W Waux (D b ht G ha c B m) (D' b ht G ha c B m) p₀.δ :=
    lift_of_copies (copy b ht G ha c B m) p₀.small.le poly
  exact run_of_lift p₀ p hc hA hR wa hb lift deg size commute (serve W p hit)

#print axioms complete
#check @complete
end OrbitRows.Splice.Geo.Writer
