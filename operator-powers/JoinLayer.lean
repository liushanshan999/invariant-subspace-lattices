import JoinColourLift
import JoinGlue
import JoinOldBound
import JoinEnds

set_option autoImplicit false
noncomputable section
namespace JoinLayer
open JoinSlots JoinGlue JoinColourLift JoinEnds Module

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] {d : ℕ}

/-- The inclusions are isometries individually. Different colours need not be orthogonal. -/
structure Layer (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (d : ℕ) where
  inc : ∀ i, F i →L[ℂ] K
  proj : ∀ i, K →L[ℂ] F i
  iso : ∀ i x, ‖inc i x‖ = ‖x‖
  total : ∀ x, ∑ i, inc i (proj i x) = x
  same : ∀ i x, proj i (inc i x) = x
  diff : ∀ i j, i ≠ j → ∀ x, proj i (inc j x) = 0
  T : ∀ i, F i →L[ℂ] F i
  S : K →L[ℂ] K
  act : ∀ i x, inc i (T i x) = S (inc i x)
  strict : ‖S‖ < 1
  dim : ∀ i, finrank ℂ (F i) = d
  large : B ι < d
  nil : ∀ i, T i ^ d = 0
  b : ∀ i, F i
  long : ∀ i, (T i ^ (d-1)) (b i) ≠ 0

namespace Layer
variable (p : Layer F K d)

def powers (ι : Type) [Fintype ι] (d : ℕ) := Finset.Ico (B ι) d

def Acts (U : K →L[ℂ] K) (c : ι → ℕ → ℂ) :=
  ∀ i x, p.inc i ((∑ e ∈ powers ι d, c i e • (p.T i)^e) x) = U (p.inc i x)

def Allowed (U : K →L[ℂ] K) : Prop := ‖U‖ ≤ 1 ∧ ∃ c, p.Acts U c

theorem restrict_le (U : K →L[ℂ] K) (i : ι) (A : F i →L[ℂ] F i)
    (h : ∀ x, p.inc i (A x) = U (p.inc i x)) : ‖A‖ ≤ ‖U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  rw [← p.iso i (A x), h, ← p.iso i x]
  exact U.le_opNorm _

theorem family_bound [Nonempty ι] [∀ i, FiniteDimensional ℂ (F i)] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U, p.Allowed U → ∃ c, p.Acts U c ∧
      ∀ i, ∀ e ∈ powers ι d, ‖c i e‖ ≤ M := by
  choose m hm hbound using fun i => JoinOldBound.uniform (p.T i) (p.b i) (p.nil i)
    (p.long i) (powers ι d) (fun _ h => (Finset.mem_Ico.mp h).2)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  refine ⟨m j,hm j,?_⟩
  rintro U ⟨hU,c,hc⟩
  refine ⟨c,hc,fun i e he => ?_⟩
  exact (hbound i (c i) ((p.restrict_le U i _ (hc i)).trans hU) e he).trans
    (hj i (Finset.mem_univ i))

def pair (a b : ι → ℕ → ℂ) (e : ℕ) (k : ι × Bool) := if k.2 then b k.1 e else a k.1 e

theorem glue_ends (n : ℕ) {U V : K →L[ℂ] K} {a b : ι → ℕ → ℂ}
    (ha : p.Acts U a) (hb : p.Acts V b) :
    glue p.inc p.proj (idealEnds p.T n (powers ι d) (pair a b)) = delta n U V := by
  refine glue_eq p.inc p.proj p.total _ _ fun i x => PiLp.ext fun j => ?_
  change rep n (p.inc i) ((∑ e ∈ powers ι d,
    diag ((p.T i)^e) (mask n (a i e) (b i e))) x) j = _
  rw [delta_sum n (p.T i) _ (a i) (b i), rep_apply, delta_apply, delta_apply, rep_apply]
  split
  · exact ha i _
  · split
    · exact hb i _
    · exact map_zero _

end Layer
#print axioms Layer.restrict_le
#print axioms Layer.family_bound
#print axioms Layer.glue_ends
#print Layer
#print Layer.Allowed
#print Layer.Acts
end JoinLayer
