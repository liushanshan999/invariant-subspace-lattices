import JoinGraph
import JoinRechain
import JoinWindow

set_option autoImplicit false
noncomputable section
namespace JoinGrouping
open JoinGraph JoinLayer JoinRechain WithLp Module

abbrev Trip (ι : Type) := ι × ι × ι

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ} (p : Layer F K d)

/-- Rows indexed by all triples give two equal-size families of extra coordinates per colour. -/
def raw (a : ι) : Submodule ℂ (H K E (Trip ι)) where
  carrier := {x | x.fst ∈ JoinWindow.colour p a ∧
    (∀ t, t.2.1 ≠ a → x.snd.fst t = 0) ∧ (∀ t, t.2.2 ≠ a → x.snd.snd t = 0)}
  zero_mem' := ⟨(JoinWindow.colour p a).zero_mem,fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hu,hv⟩ ⟨hy,hs,ht⟩
    refine ⟨(JoinWindow.colour p a).add_mem hx hy,fun t h => ?_,fun t h => ?_⟩
    · change x.snd.fst t + y.snd.fst t = 0
      rw [hu t h,hs t h,add_zero]
    · change x.snd.snd t + y.snd.snd t = 0
      rw [hv t h,ht t h,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,hu,hv⟩
    refine ⟨(JoinWindow.colour p a).smul_mem c hx,fun t h => ?_,fun t h => ?_⟩
    · change c • x.snd.fst t = 0
      rw [hu t h,smul_zero]
    · change c • x.snd.snd t = 0
      rw [hv t h,smul_zero]

private abbrev Data (E : Type) (F : ι → Type) (a : ι) :=
  F a × (ι × ι → E) × (ι × ι → E)

private def read (a : ι) : H K E (Trip ι) →ₗ[ℂ] Data E F a where
  toFun x := (p.proj a x.fst, fun j => x.snd.fst (j.1,a,j.2), fun j => x.snd.snd (j.1,j.2,a))
  map_add' x y := Prod.ext (map_add (p.proj a) x.fst y.fst) rfl
  map_smul' c x := Prod.ext (map_smul (p.proj a) c x.fst) rfl

section
variable [DecidableEq ι]

private def put (a : ι) : Data E F a →ₗ[ℂ] H K E (Trip ι) where
  toFun z := pack (p.inc a z.1)
    (toLp 2 fun t => if t.2.1 = a then z.2.1 (t.1,t.2.2) else 0)
    (toLp 2 fun t => if t.2.2 = a then z.2.2 (t.1,t.2.1) else 0)
  map_add' x y := by
    refine Prod.ext (map_add (p.inc a) x.1 y.1) (Prod.ext (PiLp.ext ?_) (PiLp.ext ?_))
    · intro t
      change (if t.2.1 = a then x.2.1 (t.1,t.2.2) + y.2.1 (t.1,t.2.2) else 0) =
        (if t.2.1 = a then x.2.1 (t.1,t.2.2) else 0) + (if t.2.1 = a then y.2.1 (t.1,t.2.2) else 0)
      split <;> simp
    · intro t
      change (if t.2.2 = a then x.2.2 (t.1,t.2.1) + y.2.2 (t.1,t.2.1) else 0) =
        (if t.2.2 = a then x.2.2 (t.1,t.2.1) else 0) + (if t.2.2 = a then y.2.2 (t.1,t.2.1) else 0)
      split <;> simp
  map_smul' c x := by
    refine Prod.ext (map_smul (p.inc a) c x.1) (Prod.ext (PiLp.ext ?_) (PiLp.ext ?_))
    · intro t
      change (if t.2.1 = a then c • x.2.1 (t.1,t.2.2) else 0) =
        c • (if t.2.1 = a then x.2.1 (t.1,t.2.2) else 0)
      split <;> simp
    · intro t
      change (if t.2.2 = a then c • x.2.2 (t.1,t.2.1) else 0) =
        c • (if t.2.2 = a then x.2.2 (t.1,t.2.1) else 0)
      split <;> simp

private theorem put_mem (a : ι) (z : Data E F a) : put p a z ∈ raw p a := by
  refine ⟨⟨z.1,rfl⟩,fun t ht => ?_,fun t ht => ?_⟩
  · exact if_neg ht
  · exact if_neg ht

private theorem read_put (a : ι) (z : Data E F a) : read p a (put p a z) = z := by
  refine Prod.ext (p.same a z.1) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact if_pos rfl
  · exact if_pos rfl

private theorem put_read (a : ι) (x : H K E (Trip ι)) (hx : x ∈ raw p a) :
    put p a (read p a x) = x := by
  obtain ⟨⟨z,hz⟩,hu,hv⟩ := hx
  refine Prod.ext ?_ (Prod.ext (PiLp.ext ?_) (PiLp.ext ?_))
  · change p.inc a (p.proj a x.fst) = x.fst
    change p.inc a z = x.fst at hz
    rw [← hz,p.same]
  · rintro ⟨i,b,c⟩
    change (if b = a then x.snd.fst (i,a,c) else 0) = x.snd.fst (i,b,c)
    split
    · next h => rw [h]
    · next h => exact (hu _ h).symm
  · rintro ⟨i,b,c⟩
    change (if c = a then x.snd.snd (i,b,a) else 0) = x.snd.snd (i,b,c)
    split
    · next h => rw [h]
    · next h => exact (hv _ h).symm

private def rawEquiv (a : ι) : Data E F a ≃ₗ[ℂ] ↥(raw (E := E) p a) :=
  { (put (E := E) p a).codRestrict (raw p a) (put_mem p a) with
    invFun := fun x => read p a x.val
    left_inv := read_put p a
    right_inv := fun x => Subtype.ext (put_read p a x.val x.property) }

private theorem sum_read (x : H K E (Trip ι)) :
    (∑ a, put p a (read p a x)) = x := by
  let fst : H K E (Trip ι) →ₗ[ℂ] K :=
    ⟨⟨fun z => z.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let ev₁ (t : Trip ι) : H K E (Trip ι) →ₗ[ℂ] E :=
    ⟨⟨fun z => z.snd.fst t,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let ev₂ (t : Trip ι) : H K E (Trip ι) →ₗ[ℂ] E :=
    ⟨⟨fun z => z.snd.snd t,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  refine Prod.ext ?_ (Prod.ext (PiLp.ext ?_) (PiLp.ext ?_))
  · change fst (∑ a, put p a (read p a x)) = x.fst
    rw [map_sum]
    exact p.total x.fst
  · rintro ⟨i,b,c⟩
    change ev₁ (i,b,c) (∑ a, put p a (read p a x)) = x.snd.fst (i,b,c)
    rw [map_sum]
    change (∑ a, if b = a then x.snd.fst (i,a,c) else 0) = x.snd.fst (i,b,c)
    simp
  · rintro ⟨i,b,c⟩
    change ev₂ (i,b,c) (∑ a, put p a (read p a x)) = x.snd.snd (i,b,c)
    rw [map_sum]
    change (∑ a, if c = a then x.snd.snd (i,b,a) else 0) = x.snd.snd (i,b,c)
    simp

end

private theorem read_other {a b : ι} (h : a ≠ b) (x : H K E (Trip ι)) (hx : x ∈ raw p b) :
    read p a x = 0 := by
  obtain ⟨⟨z,hz⟩,hu,hv⟩ := hx
  refine Prod.ext ?_ (Prod.ext (funext fun j => hu (j.1,a,j.2) h)
    (funext fun j => hv (j.1,j.2,a) h))
  change p.inc b z = x.fst at hz
  change p.proj a x.fst = 0
  rw [← hz,p.diff a b h]

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ E]
  (X : Trip ι → E →L[ℂ] K) (η : Trip ι → ℝ) (hη : ∀ i, 0 < η i)

def space (a : ι) : Submodule ℂ (H K E (Trip ι)) :=
  (raw p a).map (G X η hη).toLinearEquiv.toLinearMap

theorem dim [∀ i, FiniteDimensional ℂ (F i)] (a : ι) :
    finrank ℂ (space p X η hη a) = d + 2 * (Fintype.card ι)^2 * finrank ℂ E := by
  classical
  rw [space,LinearEquiv.finrank_map_eq,← (rawEquiv (E := E) p a).finrank_eq]
  simp only [Data,finrank_prod,p.dim,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,smul_eq_mul]
  ring

theorem stable (Z : Trip ι → E →L[ℂ] E)
    (comm : ∀ i x, p.S (X i x) = X i (Z i x)) (a : ι) :
    JoinLimit.Invariant (block p.S Z) (space p X η hη a) := by
  rintro _ ⟨x,⟨⟨z,hz⟩,hu,hv⟩,rfl⟩
  refine ⟨block p.S Z x,⟨⟨p.T a z,?_⟩,fun t ht => ?_,fun t ht => ?_⟩,
    (commute X η hη p.S Z comm x).symm⟩
  · change p.inc a z = x.fst at hz
    change p.inc a (p.T a z) = p.S x.fst
    rw [p.act,hz]
  · change Z t (x.snd.fst t) = 0
    rw [hu _ ht,map_zero]
  · change Z t (x.snd.snd t) = 0
    rw [hv _ ht,map_zero]

variable [DecidableEq ι]

private def selection (a : ι) : H K E (Trip ι) →ₗ[ℂ] H K E (Trip ι) :=
  let g := (G X η hη).toLinearEquiv
  g.toLinearMap.comp ((put p a).comp ((read p a).comp g.symm.toLinearMap))

private theorem selected (a : ι) (x : H K E (Trip ι)) :
    selection p X η hη a x ∈ space p X η hη a :=
  ⟨_,put_mem p a (read p a ((G X η hη).symm x)),rfl⟩

private def component (a : ι) : H K E (Trip ι) →L[ℂ] ↥(space p X η hη a) := by
  letI : FiniteDimensional ℂ (H K E (Trip ι)) := JoinGraph.finite
  exact ((selection p X η hη a).codRestrict _ (selected p X η hη a)).toContinuousLinearMap

def decomp [∀ i, FiniteDimensional ℂ (F i)] :
    Decomp (fun a => ↥(space p X η hη a)) (H K E (Trip ι))
      (d + 2 * (Fintype.card ι)^2 * finrank ℂ E) where
  inc a := (space p X η hη a).subtypeL
  proj := component p X η hη
  iso _ _ := rfl
  total x := by
    let g := G X η hη
    change (∑ a, g (put p a (read p a (g.symm x)))) = x
    rw [← map_sum,sum_read,g.apply_symm_apply]
  same a x := by
    apply Subtype.ext
    let g := G X η hη
    change g (put p a (read p a (g.symm x.val))) = x.val
    obtain ⟨y,hy,he⟩ := x.property
    change g y = x.val at he
    rw [← he,g.symm_apply_apply,put_read p a y hy]
  diff a b hab x := by
    apply Subtype.ext
    let g := G X η hη
    change g (put p a (read p a (g.symm x.val))) = 0
    obtain ⟨y,hy,he⟩ := x.property
    change g y = x.val at he
    rw [← he,g.symm_apply_apply,read_other p hab y hy,map_zero,map_zero]
  dim := dim p X η hη
  large := p.large.trans_le (Nat.le_add_right _ _)

theorem range_inc [∀ i, FiniteDimensional ℂ (F i)] (a : ι) :
    LinearMap.range ((decomp p X η hη).inc a).toLinearMap = space p X η hη a :=
  Submodule.range_subtype _

omit [DecidableEq ι] in
theorem old_mem (a : ι) (x : K) (hx : x ∈ JoinWindow.colour p a) :
    pack x 0 0 ∈ space p X η hη a :=
  ⟨pack x 0 0,⟨hx,fun _ _ => rfl,fun _ _ => rfl⟩,fixed X η hη x⟩

theorem u_mem (t : Trip ι) (x : E) :
    columnU X t x ∈ space p X η hη t.2.1 := by
  refine ⟨pack 0 (single t x) 0,⟨(JoinWindow.colour p _).zero_mem,?_,fun _ _ => rfl⟩,
    first_column X η hη t x⟩
  intro s hs
  have h : s ≠ t := fun e => hs (e ▸ rfl)
  change single t x s = 0
  simp [single,h]

theorem v_mem (t : Trip ι) (x : E) :
    columnV η t x ∈ space p X η hη t.2.2 := by
  refine ⟨pack 0 0 (single t x),⟨(JoinWindow.colour p _).zero_mem,fun _ _ => rfl,?_⟩,
    second_column X η hη t x⟩
  intro s hs
  have h : s ≠ t := fun e => hs (e ▸ rfl)
  change single t x s = 0
  simp [single,h]

#print axioms dim
#print axioms stable
#print axioms range_inc
#print axioms old_mem
#print axioms u_mem
#print axioms v_mem
#check @decomp
end JoinGrouping
