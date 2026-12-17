import OrbitGrowthFinal

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Growth
open Module Build OrbitInsert Finset
variable {J K X Y Q : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {d l m : ℕ}
  (b : Basis (J × Fin d) ℂ (X → ℂ)) (T T' : Op X)
  (P : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (R : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
  (G : Op X) (q : Fin m → Rule (J ⊕ K))
  (D D' H : Op (Deck J K Y l m)) (A B : ℂ) (M : ℕ)
  (r η ζ δ β ε : ℝ) (S : Finset ℕ) (ok : Q → ℝ → Prop) (a : Q → ℕ → ℂ)
  (V V' : Q → Op (Deck J K Y l m))

def Dual : Prop :=
  let U := Deck J K Y l m
  let e := l+m*l
  let put := push J K l m P
  ∃ ρ : ℂ, 1 < ‖ρ‖ ∧ ‖ρ‖ ≤ 1+η ∧ ‖ρ‖^e ≤ 2 ∧
  ∃ n c : ℕ, e+2 < c ∧ M ∣ c ∧ c < (n+2)*c ∧ S ⊆ range c ∧
  let Z := Fresh (J ⊕ K) e (n+2) c
  let L := refTail (J ⊕ K) e (n+2) c (fun _ => e) ρ
  let F := paired H (LinearMap.id : Op Z)
  Good L ‖ρ‖ ∧ ∃ C C' : Op (U ⊕ Z),
  ∃ w w' : Basis ((J ⊕ K) × Fin ((n+2)*c)) ℂ (U ⊕ Z → ℂ),
    Extends w C ∧ Extends w' C' ∧
    (∀ i, F (w i) = w' i) ∧ (∀ x, F (C x) = C' (F x)) ∧
    Returns b P R G q w β ε ∧
    Outcome d ((n+2)*c) c T put D L C A B r ζ δ S ok a V ∧
    Outcome d ((n+2)*c) c T' put D' L C' A B r ζ δ S ok a V'

theorem dual {σ : ℝ} (hd : 1 < d) (de : d ≤ l+m*l)
    (hab : ‖A‖+‖B‖ ≤ 2) (hm : 0 < M) (hη : 0 < η) (hδ : 0 < δ) (he : 0 < ε)
    (hs : 0 < σ) (le : σ+2*σ ≤ ζ) (hr : 1+η ≤ r) (cap : r+σ ≤ 3/2)
    (old : Good D r) (old' : Good D' r)
    (p : X ↪ Deck J K Y l m) (hp : ∀ i, push J K l m P (unitCol i) = unitCol (p i))
    (comm : ∀ x, D (push J K l m P x) = push J K l m P (T x))
    (comm' : ∀ x, D' (push J K l m P x) = push J K l m P (T' x))
    (sub : S ⊆ range (l+m*l))
    {C C' : Op (Deck J K Y l m)}
    {w w' : Basis ((J ⊕ K) × Fin (l+m*l)) ℂ (Deck J K Y l m → ℂ)}
    (ht : Extends w C) (ht' : Extends w' C') (chart : ∀ i, H (w i) = w' i)
    (small : Stable C D d σ) (small' : Stable C' D' d σ)
    (rel : Relations b P R G q w β ε)
    (src : Input C δ S ok a V) (src' : Input C' δ S ok a V') :
    Dual b T T' P R G q D D' H A B M r η ζ δ β ε S ok a V V' := by
  obtain ⟨ρ,hρ,tiny,pow,g,hg,n,u,hu,c,hc,div,hl,change,conj,fin,fin'⟩ :=
    finish w w' C C' H chart ht ht' (Bound.mono (stable_good small hd old) cap)
      (Bound.mono (stable_good small' hd old') cap) A B hab M hm hη hs (by linarith)
  have gt : c < (n+2)*c := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n+2 by omega) (show 0 < c by omega)
  have h := Bound.mono hl (tiny.trans hr)
  refine ⟨ρ,hρ,tiny,pow,n,c,hc,div,gt,sub.trans (range_mono (by omega)),hl,
    _,_,_,_,fin.1,fin'.1,change,conj,?_,?_,?_⟩
  · exact returns_of_relations b P R G q _ he.le rel
      (strip_include w A B ρ n hg hρ hc hu) (fun I => (fin.2.2.2.1 I).2)
  · exact arrive hd de hδ hs.le le hab old small p hp comm sub src h fin
  exact arrive hd de hδ hs.le le hab old' small' p hp comm' sub src' h fin'

#print axioms dual
end OrbitRows.Splice.Geo.Growth
