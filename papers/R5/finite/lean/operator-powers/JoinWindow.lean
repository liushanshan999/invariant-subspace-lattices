import JoinPairTest
import JoinSlotFrame

set_option autoImplicit false
noncomputable section
namespace JoinWindow
open JoinLayer JoinSlots JoinSlotFrame JoinLimit
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d n : ℕ}
variable {L : Type} (p : Layer F K d) (below : ι → L → Prop)

def colour (i : ι) : Submodule ℂ K := LinearMap.range (p.inc i).toLinearMap

def cut (a : L) : Submodule ℂ K := ⨆ i, ⨆ (_ : below i a), colour p i

def test (a : L) (z : K × K) : Prop :=
  z.1 ∉ cut p below a ∧ ∀ i, ¬ below i a → z.2 ∉ (colour p i)ᗮ

def safe (n k : ℕ) : Set (Slots K n × Slots K n) :=
  {z | ‖z‖ ≤ (k:ℝ)+1 ∧ ∃ a, ∀ b, ¬ test p below a b →
    (1:ℝ)/(k+1) ≤ dist (left n z.1, right n z.2) b}

theorem compact [Finite L] [FiniteDimensional ℂ K] (n k : ℕ) :
    IsCompact (safe p below n k) := by
  letI : ProperSpace (Slots K n) := FiniteDimensional.proper ℂ _
  let read : Slots K n × Slots K n → K × K := fun z => (left n z.1, right n z.2)
  have hr : Continuous read := ((left n).continuous.comp continuous_fst).prodMk
    ((right n).continuous.comp continuous_snd)
  have closed (a : L) : IsClosed {z | ∀ b, ¬ test p below a b →
      (1:ℝ)/(k+1) ≤ dist (read z) b} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hr.dist continuous_const)
  have hc := (isCompact_closedBall (0 : Slots K n × Slots K n) ((k:ℝ)+1)).inter_right
    (isClosed_iUnion_of_finite closed)
  refine Eq.mp (congrArg IsCompact ?_) hc
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_iUnion,
    Set.mem_setOf_eq, safe, read]

variable [∀ i, FiniteDimensional ℂ (F i)] {γ δ : ℝ}
  {W : ∀ i, Slots (F i) n →L[ℂ] Slots (F i) n}

theorem hit (h : p.Lifted W γ δ) (a : L) (x y : Slots K n)
    (hz : test p below a (left n x, right n y)) :
    ∃ A, h.next.Allowed A ∧ 0 < score A x y := by
  apply JoinPairTest.positive p h (cut p below a)
  · exact fun hx => hz.1 ((cut p below a).smul_mem ((Real.sqrt 2 : ℝ) : ℂ) hx)
  · intro i hi
    have ho : ¬ below i a := by
      intro hb
      apply hi
      intro z
      exact (le_iSup₂ (f := fun j (_ : below j a) => colour p j) i hb :
        colour p i ≤ cut p below a) (show p.inc i z ∈ colour p i from ⟨z,rfl⟩)
    by_contra! hn
    apply hz.2 i ho
    rintro _ ⟨z,rfl⟩
    change ⟪p.inc i z,((Real.sqrt 2 : ℝ) : ℂ) • y (Fin.last n)⟫_ℂ = 0
    rw [inner_smul_right,hn,mul_zero]

theorem threshold [Finite L] [FiniteDimensional ℂ K] (h : p.Lifted W γ δ) (k : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ safe p below n k,
      ∃ A, h.next.Allowed A ∧ μ ≤ score A z.1 z.2 := by
  refine positive_minimum _ (compact p below n k) {A | h.next.Allowed A} ?_
  rintro z ⟨_,a,ha⟩
  apply hit p below h a
  by_contra hn
  have h0 := ha _ hn
  rw [dist_self] at h0
  exact (not_le.mpr (by positivity)) h0

def budget (r μ : ℝ) (k : ℕ) : ℝ := min (r/2) (μ / (4*((k:ℝ)+1)))

theorem reserve {r μ : ℝ} (hr : 0 < r) (hm : 0 < μ) (k : ℕ) :
    0 < budget r μ k ∧ r/2 ≤ r - budget r μ k ∧
      4 * budget r μ k * ((k:ℝ)+1) ≤ μ := by
  unfold budget
  refine ⟨lt_min (by positivity) (by positivity),?_,?_⟩
  · linarith only [min_le_left (r/2) (μ / (4*((k:ℝ)+1)))]
  · rw [mul_comm 4, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

/-- The next reserve is chosen before the next extension and works for every cut. -/
theorem scheduled [Finite L] [FiniteDimensional ℂ K] (h : p.Lifted W γ δ)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ r' : ℝ, 0 < r' ∧ r/2 ≤ r - r' ∧ ∃ μ : ℝ, 0 < μ ∧
      4 * r' * ((k:ℝ)+1) ≤ μ ∧ ∀ z ∈ safe p below n k,
        ∃ A, h.next.Allowed A ∧ μ ≤ score A z.1 z.2 := by
  obtain ⟨μ,hm,hscore⟩ := threshold p below h k
  obtain ⟨hp,hd,he⟩ := reserve hr hm k
  exact ⟨_,hp,hd,μ,hm,he,hscore⟩

#print axioms compact
#print axioms hit
#print axioms threshold
#print axioms reserve
#print axioms scheduled
#print test
#print safe
#check @threshold
end JoinWindow
