import OrbitGrowthJoin
import OrbitSpliceGeoBounds

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert
variable {J K X Y : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {d l m : ℕ} (b : Basis (J × Fin d) ℂ (X → ℂ))
  (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
  (G : Op X) (q : Fin m → Rule (J ⊕ K))
  (u u' : Basis (J × Fin l) ℂ (Y → ℂ))

def Fits : Prop :=
  (∀ a, (tail b a 0).map P ≤ tail u a 0) ∧
  (∀ k a, (tail u a 0).map (R k) ≤ tail b a 0) ∧
  (∀ k x, R k (P x) = x)

def Relations (w : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ (Deck J K Y l m → ℂ))
    (β ε : ℝ) : Prop :=
  (∀ a, (tail b a 0).map (push J K l m P) ≤ tail w (.inl a) 0) ∧
  Joins b P q w ε ∧
  ∃ p : Basis ((J ⊕ K) × Fin l) ℂ (Y ⊕ K × Fin l → ℂ),
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    SmallRead p (zero_add l) q t (fun k => outgoing K l (R k)) G s β ∧
    (∀ I k x, pull p q s t I (R k) (push J K l m P x) = x) ∧
    ∀ (I : Finset (J ⊕ K)) (A : Finset J), (∀ a, Sum.inl a ∈ I ↔ a ∈ A) → Respects q I →
      (colours b A 0).map (push J K l m P) ≤ colours w I 0 ∧
      ∀ k, (colours w I 0).map (pull p q s t I (R k)) = colours b A 0

/-- Add the new colours first, then attach the relation columns along
the whole chain. Both link perturbations are uniform over all low powers. -/
theorem geometry {A A' : Op Y} (ha : Extends u A) (ha' : Extends u' A')
    (fit : Fits b P R u) (S : Op Y) (hs : ∀ i, S (u i) = u' i)
    (N : ℕ) {σ β ε : ℝ} (hw : 0 < σ) (hb : 0 < β) (he : 0 < ε) :
    let Z := K × Fin l
    let V := Slots (J ⊕ K) m l
    let H : Op (Deck J K Y l m) := paired (paired S LinearMap.id) LinearMap.id
    ∃ B B' : Op (Y ⊕ Z), ∃ C C' : Op ((Y ⊕ Z) ⊕ V),
    ∃ w w' : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ ((Y ⊕ Z) ⊕ V → ℂ),
      Extends w C ∧ Extends w' C' ∧
      (∀ i, H (w i) = w' i) ∧ (∀ x, H (C x) = C' (H x)) ∧
      PaddedStable A B N σ ∧ PaddedStable A' B' N σ ∧
      PaddedStable B C N σ ∧ PaddedStable B' C' N σ ∧
      Relations b P R G q w β ε := by
  intro Z V H
  obtain ⟨B,B',p,p',e,e',g,_,v,v',same⟩ := step K u u' ha ha' N hw
  obtain ⟨t,ht,_,link⟩ := attach p p' (zero_add l) q e e' N hw
  obtain ⟨s,η,h₀,hη,small,write⟩ := choose_geometry p (zero_add l) q t
    (fun k => outgoing K l (R k)) G (Complex.ofReal_ne_zero.mpr ht.ne')
    (incoming K l P) hb he
  have nz := Complex.ofReal_ne_zero.mpr hη.ne'
  obtain ⟨C,C',w,w',d₁,d₂,f,f',k,k',tails⟩ := link s η nz
  have chart : (extend V p p').toLinearMap = H := by
    apply extend_chart p p' (paired S LinearMap.id)
    rw [← extend_chart u u' S hs]
    exact g
  refine ⟨B,B',C,C',w,w',d₁,d₂,?_,?_,v,v',k,k',?_⟩
  · rw [← chart]
    exact f
  · rw [← chart]
    exact f'
  have left := fun a j => (same a j).1
  have post := fun a j => (tails a j).1
  have wr := write C w (by
    intro a r i
    refine ⟨frame p (zero_add l) q s t nz (.inr ((a,r),i)),?_,?_⟩
    · exact copy_mem _ w post a r i (Nat.zero_le _)
    rw [pow_zero,Module.End.one_apply,frame_aux])
  refine ⟨preserve b u p left q s t nz w post P fit.1,
    joins_of_write b P q w u fit.1 p left wr,p,s,t,h₀,ht,small,?_,?_⟩
  · intro I k x
    exact (inverse p q s t I (R k) P x).trans (fit.2.2 k x)
  intro I J' h ok
  have ret := fun k => retract b u p left q s t nz w post P fit.1 (R k)
    (fit.2.1 k) (fit.2.2 k) I J' h ok
  exact ⟨(ret false).1,fun k => (ret k).2⟩

#print axioms geometry
#check @geometry
end OrbitRows.Splice.Geo.Growth

