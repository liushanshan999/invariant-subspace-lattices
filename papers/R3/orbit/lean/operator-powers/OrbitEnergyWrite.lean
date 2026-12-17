import OrbitEnergyPhysical

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy
open Finset
variable {P E W : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PseudoMetricSpace W]
  {c : Cuts P E} {w : Readout c} {i : P}
  {N L m : ℕ} {p a B : ℝ}

/-- The physical part of A(17) along the chosen orbit. -/
def physical (N : ℕ) (J u : ℕ → E →ₗ[ℂ] E) (v : ℕ → E →L[ℂ] E) (f : ℕ → E → E)
    (x y : E) (e : ℕ → ℝ) (q : ℕ → ℂ) : Prop :=
  ∀ j, N ≤ j → ‖f (j+1) (v (j+1) x) - output (J j)
    (f j (u j (v (j+1) x))) (f j (v j x)) - output (J j) 0 (q j • y)‖ ≤ e j - e (j+1)

/-- A(24) for finite p. The finite stage assumptions are the two
one-step estimates and the physical insertion geometry. -/
theorem finite_write (s : Slots w p) (b : Batch s N L a) (t : ∀ j, Traces c i j)
    (x y : E) (hu : ∀ j, N ≤ j → j < N+L → ∀ z, c.p j (s.u j z) = s.u j z)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2) (sep : ∀ I : Idl P, I.val i ≠ true → 4 * s.C N ≤ gap c w.G x N I)
    (H : E → W) (lower : ∀ y z, c.p N y = y → c.p N z = z →
      ‖w.G N (y-z)‖ / s.C N ≤ 2 * dist (H y) (H z))
    (upper : ∀ y z, c.p N y = y → c.p N z = z →
      dist (H y) (H z) ≤ 2 * (‖w.G N (y-z)‖ / s.C N))
    (f : ℕ → E → E) (e : ℕ → ℝ) (hb : 0 ≤ B) (dec : Antitone e) (cap : e N ≤ 1)
    (low : ∀ j, 0 ≤ e j) (base : ∀ z, f N z = 0)
    (target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B * s.C j)
    (J : ℕ → E →ₗ[ℂ] E)
    (insert : ∀ j, N ≤ j → ∀ z, ‖J j z‖ ≤ s.a j * ‖w.G j z‖)
    (hm : N+L ≤ m)
    (disjoint : ∀ z : ℕ → E, ‖∑ j ∈ Ico N m, J j (z j)‖ ^ p ≤
      ∑ j ∈ Ico N m, ‖J j (z j)‖ ^ p)
    (step : ∀ j, N ≤ j → ∀ z : E × E,
      variation s f (j+1) z ≤
        mix p (s.a j ^ p) (variation s f j (leftPair s j z)) (variation s f j (rightPair c j z)) +
        (if j < N+L then (B / L) * gain (traceReader s N t H upper) j z else 0) +
        (e j - e (j+1)) * gauge s (j+1) z)
    (raw : physical N J s.u c.p f x y e
      (payment N L fun j => value (traceReader s N t H upper) j (c.p (j+1) x))) :
    ‖f m (c.p m x) - y‖ ≤ e N + ((8 * Real.exp 2 * B + 1) * blockTail p (s.D x) N +
      B * Real.exp 2 * (a * s.C N) + 8 * blockTail p (s.D x) N * ‖y‖) := by
  let u := fun j => f j (s.u j (c.p (j+1) x))
  let v := fun j => f j (c.p j x)
  let R := fun j => value (traceReader s N t H upper) j (c.p (j+1) x)
  let q := payment N L R
  have h : N ≤ m := (Nat.le_add_right N L).trans hm
  refine sum_control J u v q y h (base _) e (low m)
    (fun j hj => raw j (mem_Ico.mp hj).1) ?_ ?_
    (finite_payment s b t x hu cross budget sep H lower upper hm)
  · refine copy_sum s f x _ h (by positivity) (fun j hj => batch_lipschitz
      (traceReader s N t H upper) b f e hb dec cap low base step hj) ?_ ?_
    · exact fun j hj => insert j (mem_Ico.mp hj).1 _
    exact disjoint (fun j => u j - v j)
  refine target_sum s b y _ R hm hb target ?_
  exact fun j hj => target_norm _ _ (q j) y _ (insert j (mem_Ico.mp hj).1)

#print axioms finite_write
#check @finite_write
end OrbitClosed.Energy
