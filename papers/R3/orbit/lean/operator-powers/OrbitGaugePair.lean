import OrbitGaugeExtend
import OrbitSeqPack

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Carry
open OrbitSeq OrbitInsert OrbitField Build Module

variable {X Y Z W J : Type} {d : ℕ}
    (e : ((X ⊕ X) ⊕ Z) ≃ Y)
    (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) {a : ℂ} (ha : a ≠ 0)

def embed := (perm e).toLinearMap.comp (includeOld (X ⊕ X) Z)
def extract := (crop (X ⊕ X) Z).comp (perm e).symm.toLinearMap

theorem embed_append (W : Type) (v : X ⊕ X → ℂ) :
    embed (appendBlock e W) v = includeOld Y W (embed e v) := by
  funext y
  cases y with
  | inl i =>
    change Sum.elim v (0 : Z ⊕ W → ℂ) (Equiv.sumAssoc _ _ _ (.inl (e.symm i))) =
      Sum.elim v (0 : Z → ℂ) (e.symm i)
    cases e.symm i <;> rfl
  | inr => rfl

theorem extract_append (v : Y ⊕ W → ℂ) :
    extract (appendBlock e W) v = extract e (crop Y W v) := rfl

def pairAt (u v : X → ℂ) := embed e (physical G ha (u,v))
def oldAt := (embed e).comp (includeOld X X)

theorem equal_pair (v : X → ℂ) : pairAt e G ha v v = oldAt e v := by
  rw [pairAt,physical_diagonal]
  rfl

theorem paid_pair (c : ℂ) (v : X → ℂ) :
    pairAt e G ha 0 (c • v) = c • pairAt e G ha 0 v := by
  rw [pairAt,pairAt,← map_smul,← map_smul]
  simp

structure Wiring (H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ))
    (F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ))
    (D D' : (Bool → Op X) → Op Y) : Prop where
  read : ∀ z, physical G ha (F false z,F true z) = extract e z
  chart : ∀ z, extract e (H z) = physicalChange G ha (extract e z)
  send : ∀ v, H (embed e v) = embed e (physicalChange G ha v)
  eval : ∀ f z, D f z = pairAt e G ha (f false (F false z)) (f true (F true z))
  equal : ∀ U, D (fun _ => U) = diag e U (G.conj U) 0
  equal' : ∀ U, D' (fun _ => U) = diag e (G.conj U) (G.conj U) 0

theorem wiring [Fintype J] (b : Basis (J × Fin d) ℂ (X → ℂ)) {T : Op X}
    (ht : Extends b T) (Z : Type) :
    Wiring (Equiv.refl ((X ⊕ X) ⊕ Z)) G ha (extendChart (physicalChange G ha) Z)
      (fun k => (takeEnd b (doubleBasis b (physical G ha)) k).comp (crop _ Z))
      (fun f => paired (physCopy b G ha ht f) 0)
      (fun f => paired (auxCopy b G ha ht f) 0) := by
  have h (x : X ⊕ X → ℂ) :
      physical G ha (takeEnd b (doubleBasis b (physical G ha)) false x,
        takeEnd b (doubleBasis b (physical G ha)) true x) = x := by
    rw [← double_sum b,recover_slots]
  refine ⟨fun z => h (crop _ Z z),fun _ => rfl,?_,?_,?_,?_⟩
  · intro v
    exact paired_old (physicalChange G ha).toLinearMap (LinearMap.id : Op Z) v
  · intro f z
    rw [paired_zero]
    apply congrArg (includeOld _ Z)
    have hh := double_delta_at b (physical G ha) ht (physical_extends b G ha ht) f
      (takeEnd b (doubleBasis b (physical G ha)) false (crop _ Z z))
      (takeEnd b (doubleBasis b (physical G ha)) true (crop _ Z z))
    rw [h] at hh
    exact hh
  · intro U
    rw [physCopy,physical_delta,diag_first]
  intro U
  rw [aux_copy_eq,diag_first]

variable {e G ha} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)} {D D' : (Bool → Op X) → Op Y}

theorem Wiring.pad (h : Wiring e G ha H F D D') (W : Type) :
    Wiring (appendBlock e W) G ha (extendChart H W)
      (fun k => (F k).comp (crop Y W))
      (fun f => paired (D f) 0) (fun f => paired (D' f) 0) := by
  refine ⟨fun v => h.read (crop _ _ v),fun v => h.chart (crop _ _ v),?_,?_,?_,?_⟩
  · intro v
    rw [embed_append,embed_append,← h.send]
    exact paired_old H.toLinearMap (LinearMap.id : Op W) _
  · intro f z
    rw [paired_zero,h.eval,pairAt,pairAt,embed_append]
    rfl
  · intro U
    rw [h.equal,diag_pad]
  intro U
  rw [h.equal',diag_pad]

theorem Wiring.copied [Fintype X] [Fintype Y] (h : Wiring e G ha H F D D')
    (U : (X → ℂ) → Act X) (z : Y → ℂ) :
    copyValue F D U z =
      pairAt e G ha (U (F false z) (F false z)) (U (F true z) (F true z)) :=
  h.eval _ _

#print axioms embed_append
#print axioms extract_append
#print axioms equal_pair
#print axioms paid_pair
#print axioms wiring
#print axioms Wiring.pad
#print axioms Wiring.copied
#check @wiring
end OrbitRows.Splice.Geo.Carry
