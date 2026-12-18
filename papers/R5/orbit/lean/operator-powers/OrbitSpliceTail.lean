import OrbitSplice

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice
open Module Submodule Build
variable {J X : Type} {d : ℕ}
variable (b : Basis (J × Fin d) ℂ (X → ℂ))

/-- The suffix of a single colour in the original, unscaled coordinates. -/
def tail (a : J) (k : ℕ) : Submodule ℂ (X → ℂ) :=
  span ℂ {v | ∃ i : Fin d, k ≤ i.val ∧ b (a,i) = v}

theorem mem_tail (a : J) {k : ℕ} (i : Fin d) (hi : k ≤ i.val) :
    b (a,i) ∈ tail b a k := subset_span ⟨i,hi,rfl⟩

theorem tail_mono (a : J) {k l : ℕ} (h : k ≤ l) : tail b a l ≤ tail b a k := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact mem_tail b a i (h.trans hi)

theorem same_tail (w : J → ℕ → ℂ) {t : ℂ} (ht : t ≠ 0) (a : J) (k : ℕ) :
    tail (chain b w ht) a k = tail b a k := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [chain_at]
    exact (tail b a k).smul_mem _ (mem_tail b a i hi)
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have h := (tail (chain b w ht) a k).smul_mem (factor w t (a,i))⁻¹
    (mem_tail (chain b w ht) a i hi)
  rwa [chain_at,inv_smul_smul₀ (regular w ht (a,i)).ne_zero] at h

theorem move (Y : Op X) (hy : Extends b Y) (a : J) (k : ℕ) (i : Fin d) :
    (Y^k) (b (a,i)) = if h : i.val+k < d then b (a,⟨i.val+k,h⟩) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    split
    · rw [hy]
      rfl
    · rw [map_zero,dif_neg (by omega)]

theorem tail_map (Y : Op X) (hy : Extends b Y) (a : J) (l k : ℕ) :
    (tail b a l).map (Y^k) = tail b a (l+k) := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change (Y^k) (b (a,i)) ∈ tail b a (l+k)
    rw [move b Y hy a k i]
    split
    · exact mem_tail b a _ (Nat.add_le_add_right hi k)
    exact zero_mem _
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  let j : Fin d := ⟨i.val-k,by omega⟩
  have eq : j.val+k = i.val := Nat.sub_add_cancel (by omega)
  refine ⟨b (a,j),mem_tail b a j (by simp only [j]; omega),?_⟩
  rw [move b Y hy a k j,dif_pos (by omega)]
  exact congrArg (fun z : Fin d => b (a,z)) (Fin.ext eq)

theorem splice_map (w : J → ℕ → ℂ) {t : ℂ} (ht : t ≠ 0) (a : J) (l k : ℕ) :
    (tail b a l).map (shift b (patch w t)^k) = tail b a (l+k) := by
  simpa only [same_tail] using tail_map _ _ (full b w ht) a l k

theorem preimage (w : J → ℕ → ℂ) {t : ℂ} (ht : t ≠ 0) (a : J) {H N : ℕ} (h : N ≤ H)
    {v : X → ℂ} (hv : v ∈ tail b a H) :
    ∃ u ∈ tail b a 0, (shift b (patch w t)^N) u = v := by
  have hu := tail_mono b a h hv
  rw [← zero_add N,← splice_map b w ht] at hu
  exact hu

theorem erase {E : Type} [AddCommGroup E] [Module ℂ E] (w : J → ℕ → ℂ)
    {t : ℂ} (ht : t ≠ 0) (F : (X → ℂ) →ₗ[ℂ] E) (a : J) (K : ℕ)
    (hf : ∀ i : Fin d, K ≤ i.val → F (b (a,i)) = 0) {v : X → ℂ} (hv : v ∈ tail b a 0) :
    F ((shift b (patch w t)^K) v) = 0 := by
  have hz : tail b a K ≤ LinearMap.ker F := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hf i hi
  rw [← zero_add K,← splice_map b w ht] at hz
  exact hz ⟨v,hv,rfl⟩

/-- With a first chain of length L, a bank of L+B zero slots, and the
second chain starting at 2L+B, two unused positions remain in the depth bound. -/
theorem write_positions {E : Type} [AddCommGroup E] [Module ℂ E] (w : J → ℕ → ℂ)
    {t : ℂ} (ht : t ≠ 0) (F : (X → ℂ) →ₗ[ℂ] E) (a : J) (L B : ℕ) (hL : 0 < L)
    (hf : ∀ i : Fin d, L ≤ i.val → F (b (a,i)) = 0) :
    let k := L-1
    let Y := shift b (patch w t)
    (∀ v ∈ tail b a 0, F ((Y^(k+1)) v) = 0) ∧
    (∀ v ∈ tail b a (2*L+B), ∃ u ∈ tail b a 0, (Y^(B+2*k)) u = v) := by
  intro k Y
  constructor
  · intro v hv
    rw [show k+1=L by omega]
    exact erase b w ht F a L hf hv
  intro v hv
  exact preimage b w ht a (by omega) hv

#print axioms mem_tail
#print axioms tail_mono
#print axioms same_tail
#print axioms move
#print axioms tail_map
#print axioms splice_map
#print axioms preimage
#print axioms erase
#print axioms write_positions
end OrbitRows.Splice
