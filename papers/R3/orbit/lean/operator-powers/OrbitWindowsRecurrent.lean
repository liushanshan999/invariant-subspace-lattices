import OrbitWindowsStages
import OrbitSchedule
import OrbitRoundClock

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Stages
open OrbitRows
variable {X Z : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)]
    (h : Stages X Z) (s : Schedule.Segment (X 0))

/-- A high power is controlled in both charts. Its affine approximation
is tested only on the old physical coordinates. -/
def Visit (m c : ℕ) (u v : ℂ) : Prop :=
  0 < c ∧ c < h.d (m+1) ∧ Good (h.T (m+1)^c) 20 ∧ Good (h.A (m+1)^c) 20 ∧
  let J := link (Schedule.coordAt h.e s m) (Schedule.coordAt h.e s (m+1))
  Bound (coeff (((h.T (m+1))^c).comp J - J.comp (u • 1 + v • h.T m))) (h.w m - h.w (m+1))

theorem visit_of_columns {m c : ℕ} {u v : ℂ} (hc : 0 < c) (hd : c < h.d (m+1))
    (ht : Good (h.T (m+1)^c) 20) (ha : Good (h.A (m+1)^c) 20)
    (test : let J := link (Schedule.coordAt h.e s m) (Schedule.coordAt h.e s (m+1))
      Bound (fun i : X m => (h.T (m+1)^c) (J (unitCol i)) -
        J (u • unitCol i + v • h.T m (unitCol i))) (h.w m - h.w (m+1))) :
    h.Visit s m c u v :=
  ⟨hc,hd,ht,ha,test⟩

variable [Nonempty (X 0)]

theorem turn {m c : ℕ} {u v : ℂ} (hv : ‖v‖ ≤ 2) (visit : h.Visit s m c u v) :
    (h.windows s).Turn m c u v := by
  obtain ⟨hc,hd,ht,ha,aff⟩ := visit
  exact ⟨hc,hd,(least _ _ hc (by norm_num : (0:ℝ) ≤ 20)).mpr ⟨ht,ha⟩,hv,aff⟩

theorem recurrent (m c : ℕ → ℕ) (mono : StrictMono m)
    (div : ∀ r, Nat.factorial (r+1) ∣ c r)
    (turns : ∀ r, h.Visit s (m r) (c r) (Schedule.u r) (Schedule.v r)) :
    (h.windows s).Recurrent :=
  Schedule.recurrent_succ (h.windows s) m c mono div (fun r =>
    h.turn s ((le_add_of_nonneg_left (norm_nonneg _)).trans (Schedule.allowed r)) (turns r))

theorem ordinary (c : ℕ → ℕ) (div : ∀ r, Nat.factorial (r+1) ∣ c r)
    (turns : ∀ r, h.Visit s (Round.ordinary r) (c r) (Schedule.u r) (Schedule.v r)) :
    (h.windows s).Recurrent :=
  h.recurrent s Round.ordinary c Round.ordinary_strict div turns

#print axioms visit_of_columns
#print axioms turn
#print axioms recurrent
#print axioms ordinary
end OrbitSeq.Stages
