import JoinLimit

set_option autoImplicit false
noncomputable section
namespace JoinGlobal
open JoinLimit Filter Topology

variable (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  (e : ∀ n, K n →ₗᵢ[ℂ] H)
  (R : ∀ n, (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K (n+1) →L[ℂ] K (n+1)))

/-- The extensions act on the same Hilbert space. No unit preservation is required. -/
structure Family where
  ext : ∀ n, (K n →L[ℂ] K n) →ₗᵢ[ℂ] Op
  mul : ∀ n U V, ext n (U * V) = ext n U * ext n V
  act : ∀ n U x, ext n U (e n x) = e n (U x)
  step : ∀ n U, ext (n+1) (R n U) = ext n U

variable {K e R} {n m : ℕ}

private def later (R : ∀ n, (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K (n+1) →L[ℂ] K (n+1)))
    (h : n ≤ m) : (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K m →L[ℂ] K m) :=
  Nat.leRecOn (C := fun j => (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K j →L[ℂ] K j)) h
    (fun {k} T => (R k).comp T) (LinearIsometry.id)

private theorem self :
    later R (le_refl n) = LinearIsometry.id := by
  unfold later
  exact Nat.leRecOn_self _

private theorem succ (h : n ≤ m) :
    later R (Nat.le_succ_of_le h) = (R m).comp (later R h) := by
  unfold later
  exact Nat.leRecOn_succ h _

variable (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))
  (compat : ∀ n x, e (n+1) (J n x) = e n x)
  (comm : ∀ n U x, R n U (J n x) = J n (U x))
  (mul : ∀ n U V, R n (U*V) = R n U * R n V)
  (dense : ∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ LinearMap.range (e n).toLinearMap) ∧
    Tendsto u atTop (𝓝 x))

include mul in
private theorem later_mul (h : n ≤ m) (U V : K n →L[ℂ] K n) :
    later R h (U*V) = later R h U * later R h V := by
  induction m, h using Nat.le_induction with
  | base => rw [self]; rfl
  | succ m h ih => rw [succ h, LinearIsometry.coe_comp, Function.comp_apply, ih, mul]; rfl

private theorem later_step (h : n+1 ≤ m) (U : K n →L[ℂ] K n) :
    later R h (R n U) = later R (Nat.le_of_succ_le h) U := by
  induction m, h using Nat.le_induction with
  | base => rw [self,succ (le_refl n),self]; rfl
  | succ m h ih =>
    rw [succ h,succ (Nat.le_of_succ_le h),LinearIsometry.coe_comp,Function.comp_apply,ih]
    rfl

private def domain (e : ∀ n, K n →ₗᵢ[ℂ] H) : Space where
  carrier := {x | ∀ᶠ m in atTop, ∃ z, e m z = x}
  zero_mem' := Eventually.of_forall fun _ => ⟨0,map_zero _⟩
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with m hx hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  smul_mem' := by
    intro a x hx
    filter_upwards [hx] with m hx
    obtain ⟨u,rfl⟩ := hx
    exact ⟨a • u,map_smul _ _ _⟩

include compat in
private theorem member (z : K n) : e n z ∈ domain e := by
  change ∀ᶠ m in atTop, ∃ u, e m u = e n z
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨z,rfl⟩
  | succ m _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨J m v,(compat m v).trans hv⟩

include compat dense in
private theorem dense_domain : Dense (domain e : Set H) := by
  intro x
  obtain ⟨u,hu,ht⟩ := dense x
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨z,hz⟩ := hu n
  rw [← hz]
  exact member J compat z

/-- Membership in the graph is witnessed in every sufficiently late layer. -/
private def graph (e : ∀ n, K n →ₗᵢ[ℂ] H)
    (R : ∀ n, (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K (n+1) →L[ℂ] K (n+1)))
    (U : K n →L[ℂ] K n) (x y : H) : Prop :=
  ∀ᶠ m in atTop, ∃ (h : n ≤ m) (z : K m), e m z = x ∧ e m (later R h U z) = y

include compat comm in
private theorem at_layer (U : K n →L[ℂ] K n) (h : n ≤ m) (z : K m) :
    graph e R U (e m z) (e m (later R h U z)) := by
  unfold graph
  filter_upwards [eventually_ge_atTop m] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨h,z,rfl,rfl⟩
  | succ k _ ih =>
    obtain ⟨l,v,hv,hw⟩ := ih
    refine ⟨Nat.le_succ_of_le l,J k v,(compat k v).trans hv,?_⟩
    rw [succ l,LinearIsometry.coe_comp,Function.comp_apply,comm,compat,hw]

private theorem unique {U : K n →L[ℂ] K n} {x y z : H}
    (hy : graph e R U x y) (hz : graph e R U x z) : y = z := by
  obtain ⟨m,⟨h,u,hu,hu'⟩,⟨_,v,hv,hv'⟩⟩ := (hy.and hz).exists
  have eq := (e m).injective (hu.trans hv.symm)
  subst v
  exact hu'.symm.trans hv'

include compat comm in
private theorem total (U : K n →L[ℂ] K n) (x : domain e) : ∃ y, graph e R U x y := by
  have hx : ∀ᶠ m in atTop, ∃ z, e m z = x.val := x.property
  obtain ⟨m,⟨z,hz⟩,h⟩ := (hx.and (eventually_ge_atTop n)).exists
  rw [← hz]
  exact ⟨_,at_layer J compat comm U h z⟩

private theorem graph_bound {U : K n →L[ℂ] K n} {x y : H}
    (g : graph e R U x y) : ‖y‖ ≤ ‖U‖ * ‖x‖ := by
  obtain ⟨_,h,z,rfl,rfl⟩ := g.exists
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  simpa only [LinearIsometry.norm_map] using (later R h U).le_opNorm z

include compat comm dense in
private theorem exists_op (U : K n →L[ℂ] K n) :
    ∃ T : Op, ∀ m (h : n ≤ m) (z : K m), T (e m z) = e m (later R h U z) := by
  choose f hf using total J compat comm U
  let a : domain e →ₗ[ℂ] H := {
    toFun := f
    map_add' := by
      intro x y
      apply unique (hf (x+y))
      unfold graph
      filter_upwards [hf x,hf y] with m hx hy
      obtain ⟨h,u,hu,hu'⟩ := hx
      obtain ⟨_,v,hv,hv'⟩ := hy
      refine ⟨h,u+v,?_,?_⟩
      · rw [map_add,hu,hv]; rfl
      · rw [map_add,map_add,hu',hv']
    map_smul' := by
      intro a x
      apply unique (hf (a • x))
      unfold graph
      filter_upwards [hf x] with m hx
      obtain ⟨h,u,hu,hu'⟩ := hx
      refine ⟨h,a • u,?_,?_⟩
      · rw [map_smul,hu]; rfl
      · rw [map_smul,map_smul,hu']; rfl
  }
  let b := a.mkContinuous ‖U‖ fun x => graph_bound (hf x)
  have hd := (dense_domain J compat dense).denseRange_val
  let T := b.extend (domain e).subtypeL hd isUniformEmbedding_subtype_val.isUniformInducing
  refine ⟨T,fun m h z => ?_⟩
  let x : domain e := ⟨e m z,member J compat z⟩
  have eq : T (e m z) = f x := ContinuousLinearMap.extend_eq b (domain e).subtypeL hd _ x
  exact eq.trans (unique (hf x) (at_layer J compat comm U h z))

include dense in
theorem ext_of_late {T V : Op} (n : ℕ) (same : ∀ m ≥ n, ∀ z, T (e m z) = V (e m z)) :
    T = V := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨u,hu,ht⟩ := dense x
  refine tendsto_nhds_unique_of_eventuallyEq ((T.continuous.tendsto x).comp ht)
    ((V.continuous.tendsto x).comp ht) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨z,hz⟩ := hu m
  change T (u m) = V (u m)
  rw [← hz]
  exact same m hm z

include dense in
private theorem norm_eq {U : K n →L[ℂ] K n} {T : Op}
    (act : ∀ m (h : n ≤ m) (z : K m), T (e m z) = e m (later R h U z)) :
    ‖T‖ = ‖U‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    obtain ⟨u,hu,ht⟩ := dense x
    refine le_of_tendsto_of_tendsto ((T.continuous.tendsto x).comp ht).norm
      (ht.norm.const_mul ‖U‖) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨z,hz⟩ := hu m
    change ‖T (u m)‖ ≤ ‖U‖ * ‖u m‖
    change e m z = _ at hz
    rw [← hz,act m hm,LinearIsometry.norm_map,LinearIsometry.norm_map]
    simpa only [LinearIsometry.norm_map] using (later R hm U).le_opNorm z
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := T.le_opNorm (e n x)
    rwa [act n (le_refl n),self,LinearIsometry.id_apply,
      LinearIsometry.norm_map,LinearIsometry.norm_map] at h

/-- The coherent family of isometric, multiplicative operator maps extends to all of ℓ². -/
theorem extend (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    (e : ∀ n, K n →ₗᵢ[ℂ] H)
    (R : ∀ n, (K n →L[ℂ] K n) →ₗᵢ[ℂ] (K (n+1) →L[ℂ] K (n+1)))
    (J : ∀ n, K n →ₗᵢ[ℂ] K (n+1))
    (compat : ∀ n x, e (n+1) (J n x) = e n x)
    (comm : ∀ n U x, R n U (J n x) = J n (U x))
    (mul : ∀ n U V, R n (U*V) = R n U * R n V)
    (dense : ∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ LinearMap.range (e n).toLinearMap) ∧
      Tendsto u atTop (𝓝 x)) : Nonempty (Family K e R) := by
  choose T act using fun n (U : K n →L[ℂ] K n) => exists_op J compat comm dense U
  have add (n : ℕ) (U V : K n →L[ℂ] K n) : T n (U+V) = T n U + T n V := by
    refine ext_of_late dense n fun m h z => ?_
    rw [ContinuousLinearMap.add_apply,act n _ m h,act n _ m h,act n _ m h,
      map_add,ContinuousLinearMap.add_apply,map_add]
  have smul (n : ℕ) (a : ℂ) (U : K n →L[ℂ] K n) : T n (a • U) = a • T n U := by
    refine ext_of_late dense n fun m h z => ?_
    rw [ContinuousLinearMap.smul_apply,act n _ m h,act n _ m h,
      map_smul,ContinuousLinearMap.smul_apply,map_smul]
  let ext (n : ℕ) : (K n →L[ℂ] K n) →ₗᵢ[ℂ] Op := {
    toFun := T n
    map_add' := add n
    map_smul' := smul n
    norm_map' := fun U => norm_eq dense (act n U)
  }
  refine ⟨⟨ext,?_,?_,?_⟩⟩
  · intro n U V
    change T n (U*V) = T n U * T n V
    refine ext_of_late dense n fun m h z => ?_
    rw [ContinuousLinearMap.mul_apply,act n _ m h,act n _ m h,act n _ m h,
      later_mul mul,ContinuousLinearMap.mul_apply]
  · intro n U x
    change T n U (e n x) = _
    rw [act n U n (le_refl n),self,LinearIsometry.id_apply]
  · intro n U
    change T (n+1) (R n U) = T n U
    refine ext_of_late dense (n+1) fun m h z => ?_
    rw [act (n+1) _ m h,act n _ m (Nat.le_of_succ_le h),later_step]

#print axioms ext_of_late
#print axioms extend
#print Family
#check @extend

end JoinGlobal
