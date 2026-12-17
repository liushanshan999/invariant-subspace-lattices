import OrbitSpliceGeoStage

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo
open Module Build OrbitInsert Finset
variable {J X Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] {d c m : ℕ}

def Twice {U Z V : Type} [Fintype U] [Fintype Z] [Fintype V]
    [DecidableEq U] [DecidableEq Z] [DecidableEq V]
    (W : Op U) (C : Op ((U ⊕ Z) ⊕ V)) (n : ℕ) : Prop :=
  ∀ (I : Finset ℕ) (a : ℕ → ℂ), (∀ i ∈ I, 0 < i ∧ i < n) →
    ∀ (D : Op U) (r : ℝ), 0 ≤ r → (∑ i ∈ I, ‖a i‖) ≤ r/4 →
    Good ((∑ i ∈ I, a i • W^i) - D) (r/4) →
    Good ((∑ i ∈ I, a i • C^i) - paired (paired D 0) 0) r

theorem transfer_twice {U Z V : Type} [Fintype U] [Fintype Z] [Fintype V]
    [DecidableEq U] [DecidableEq Z] [DecidableEq V]
    {W : Op U} {A : Op (U ⊕ Z)} {C : Op ((U ⊕ Z) ⊕ V)} {n : ℕ}
    (h : Transfer W A n) (k : Transfer A C n) : Twice W C n := by
  intro I a deg D r hr cost old
  apply k I a deg _ r hr (cost.trans (by linarith))
  apply h I a deg _ (r/2) (by linarith)
  · rwa [show r/2/2 = r/4 by ring]
  rwa [show r/2/2 = r/4 by ring]

local instance bankDec (B : ℕ) :
    DecidableEq (StageIndex J Y d c ⊕ Bank J (d*c) B) :=
  letI : DecidableEq (StageIndex J Y d c) := inferInstance
  letI : DecidableEq (Bank J (d*c) B) := inferInstance
  inferInstance

/-- The two positions between the requested depth and the last row chain
are included in the domain of the similarity. The first reader vanishes
on this whole suffix, which contains the complete old end. -/
theorem geometry_made (b : Basis (J × Fin d) ℂ (X → ℂ))
    {f f' : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ)} {ρ : ℂ} {R : ℝ}
    {W W' : Op (StageIndex J Y d c)} (made : Made f f' nodes ρ R W W')
    (B : ℕ) (q : Fin m → Rule J) {ε : ℝ} (he : 0 < ε) (le : ε ≤ 1) :
    let n := d*c
    let H := B+2*(n-1)
    let L := Length n B
    let Z := Bank J n B
    let U := StageIndex J Y d c
    let V := Slots J m (n+2)
    let F := (firstRead b f c).comp (crop U Z)
    ∃ len : H+(n+2) = L,
    ∃ A A' : Op (U ⊕ Z), ∃ u u' : Basis (J × Fin L) ℂ (U ⊕ Z → ℂ),
      Extends u A ∧ Extends u' A' ∧
      PortsFit b f u ∧ PortsFit b f' u' ∧
      ChartsFit f f' u u' ∧
      PaddedStable W A n ε ∧ PaddedStable W' A' n ε ∧
      (∀ a i, includeOld U Z (includeOld Y _ (f ((a,true),i))) ∈ tail u a H) ∧
      ∃ t : ℝ, 0 < t ∧ t < ε/2 ∧ ∀ s η : ℂ, ∀ hη : η ≠ 0,
        let G := extend V u u'
        ∃ C C' : Op ((U ⊕ Z) ⊕ V),
        ∃ p p' : Basis (J × Fin (L+m*(n+2))) ℂ ((U ⊕ Z) ⊕ V → ℂ),
          Extends p C ∧ Extends p' C' ∧
          (∀ i, G (p i) = p' i) ∧ (∀ v, G (C v) = C' (G v)) ∧
          PaddedStable A C n ε ∧ PaddedStable A' C' n ε ∧
          Twice W C n ∧ Twice W' C' n ∧
          (∀ a j, tail p a j = tail (flatBasis (frame u len q s t hη)) a j ∧
            tail p' a j = tail (flatBasis (frame u' len q s t hη)) a j) ∧
          ∀ a, (∀ v ∈ tail p a 0, F (crop _ V ((C^n) v)) = 0) ∧
            (∀ i, ∃ v ∈ tail p a 0, (C^H) v =
              includeOld _ V (includeOld U Z (includeOld Y _ (f ((a,true),i))))) ∧
            (∀ r i, ∃ v ∈ tail p a 0, (C^H) v = star u len q s t η a r i) := by
  intro n H L Z U V F
  have hn : 2 ≤ n := by
    obtain ⟨_,_,_,_,_,hd,hc,_⟩ := made
    exact (show 2 ≤ c by omega).trans (Nat.le_mul_of_pos_left _ hd)
  have len : H+(n+2) = L := by unfold H L Length; omega
  obtain ⟨A,A',u,u',ha,ha',fit,fit',chart,_,r,r',tr,tr',write⟩ := link_made b made B he le
  have prev : ∀ a, ∀ v ∈ tail u a 0, F ((A^n) v) = 0 := fun a => (write a).1
  obtain ⟨t,ht,lt,h⟩ := attach_writer u u' len q ha ha' F n H
    (by unfold H; omega) (show H ≤ L by omega) prev n he le
  refine ⟨len,A,A',u,u',ha,ha',fit,fit',chart,r,r',?_,t,ht,lt,?_⟩
  · intro a i
    rw [← zero_add H,← tail_map u A ha]
    exact (write a).2 i
  intro s η hη G
  obtain ⟨C,C',p,p',h1,h2,f1,f2,v,v',w,w',tails,all⟩ := h s η hη
  exact ⟨C,C',p,p',h1,h2,f1,f2,v,v',transfer_twice tr w,transfer_twice tr' w',
    tails,fun a => ⟨(all a).1,fun i => (all a).2.1 _ ((write a).2 i),(all a).2.2⟩⟩

#print axioms transfer_twice
#print axioms geometry_made
#check @geometry_made
end OrbitRows.Splice.Geo
