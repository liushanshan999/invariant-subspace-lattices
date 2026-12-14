import OrbitHeadBridgeLabels
import OrbitRoundClock

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows.Palette
open OrbitRows OrbitRows.Splice OrbitRows.Splice.Geo OrbitClosed Filter Topology
variable {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (J n)] {P : Type} [SemilatticeSup P] [OrderBot P]
    {a : Windows X} (f : a.Palette J P) (p : Scale)

/-- A single later relation estimates the error on the *initial* vector.
No operator norm of the intermediate changes of basis appears. -/
theorem approximate (steps : f.PureSteps) {n m : ℕ} (hm : n ≤ m) (j : J n)
    (x : X n → ℂ) (hx : x ∈ tail (f.basis n) j 0) (u v : P)
    (hle : f.label n j ≤ u ⊔ v) (hu : f.Present (m+1) u) (hv : f.Present (m+1) v)
    {δ : ℝ} (rel : f.Relations m δ) :
    ∃ S : Finset (J (m+1)), (∀ z ∈ S, f.label (m+1) z = u ∨ f.label (m+1) z = v) ∧
      ∃ y ∈ colours (f.basis (m+1)) S 0,
        size p (link (a.i n) (a.i (m+1)) x - y) ≤ |δ| * size p x := by
  obtain ⟨k,hk,hmap⟩ := f.pure_link steps hm j
  obtain ⟨S,hs,hpair,force⟩ := f.pair_forces m k u v (hk.trans_le hle) hu hv
  obtain ⟨E,hb,he⟩ := rel k S hs force
  let z := link (a.i n) (a.i m) x
  have hz : z ∈ tail (f.basis m) k 0 := hmap ⟨x,hx,rfl⟩
  refine ⟨S,hpair,_,he z hz,?_⟩
  have eq : link (a.i m) (a.i (m+1)) z = link (a.i n) (a.i (m+1)) x :=
    a.link_later hm (m+1) x
  have bound := schur p E (abs_nonneg δ) (hb.mono (le_abs_self _)) z
  have hz' : size p z = size p x := link_size p _ _ (a.nested hm) x
  rw [hz'] at bound
  rw [eq,sub_add_cancel_left,← put_norm p (a.i (m+1)),map_neg,norm_neg,put_norm]
  exact bound

/-- Only arbitrarily late relations are used, not a rate of recurrence. -/
theorem joins_of_frequent (steps : f.PureSteps) (w : ℕ → ℝ)
    (hw : Tendsto w atTop (𝓝 0)) (relations : ∃ᶠ m in atTop, f.Relations m (w m)) :
    f.Joins p := by
  intro n j k u v hle ε he
  let x := f.basis n (j,k)
  have ht : Tendsto (fun m => |w m| * size p x) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using hw.abs.mul_const (size p x)
  obtain ⟨m,hrel,hm,hu,hv,hsmall⟩ := (relations.and_eventually
    ((eventually_ge_atTop n).and ((f.present_late u).and
      ((f.present_late v).and (ht.eventually (gt_mem_nhds he)))))).exists
  obtain ⟨S,hs,y,hy,est⟩ :=
    f.approximate p steps hm j x (mem_tail _ _ k (Nat.zero_le _)) u v hle hu hv hrel
  exact ⟨m+1,Nat.le_succ_of_le hm,S,hs,y,hy,est.trans_lt hsmall⟩

theorem joins_of_ordinary (steps : f.PureSteps) (w : ℕ → ℝ)
    (hw : Tendsto w atTop (𝓝 0))
    (relations : ∀ k, f.Relations (Round.ordinary k) (w (Round.ordinary k))) :
    f.Joins p := by
  apply f.joins_of_frequent p steps w hw
  intro h
  obtain ⟨k,hk⟩ := (Round.late.1.eventually h).exists
  exact hk (relations k)

#print axioms approximate
#print axioms joins_of_frequent
#print axioms joins_of_ordinary
end OrbitSeq.Windows.Palette
