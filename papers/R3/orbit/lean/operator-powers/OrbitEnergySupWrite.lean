import OrbitEnergyWrite

set_option autoImplicit false
noncomputable section
namespace OrbitClosed.Energy.SupBatch
open Finset
variable {P E : Type} [SemilatticeSup P] [OrderBot P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : Cuts P E} {w : Readout c} {i : P}
  {N L m : ℕ} {B T : ℝ}

/-- A(24) in the maximum norm. `T` bounds the physical tail from N
onwards; the term `B / L` uses disjointness also for the target blocks. -/
theorem write (b : SupBatch w N L) (t : ∀ j, Traces c i j) (x y : E)
    (cross : ∀ n I z, ‖w.G n (c.r n I z)‖ ≤ (c.b n - c.b (n+1)) / 2 * ‖z‖)
    (budget : c.b N * ‖x‖ ≤ 2) (sep : ∀ I : Idl P, I.val i ≠ true → 4 ≤ gap c w.G x N I)
    (ht : 0 ≤ T) (bound : ∀ j, N ≤ j → b.a j * b.D x j ≤ T)
    (f : ℕ → E → E) (e : ℕ → ℝ) (hb : 0 ≤ B) (dec : Antitone e) (cap : e N ≤ 1)
    (low : ∀ j, 0 ≤ e j) (base : ∀ z, f N z = 0)
    (target : ∀ j ∈ Ico N (N+L), ‖w.G j y‖ ≤ B)
    (J : ℕ → E →ₗ[ℂ] E)
    (insert : ∀ j, N ≤ j → ∀ z, ‖J j z‖ ≤ b.a j * ‖w.G j z‖)
    (hm : N+L ≤ m)
    (disjoint : ∀ (z : ℕ → E) (r : ℝ), 0 ≤ r → (∀ j ∈ Ico N m, ‖J j (z j)‖ ≤ r) →
      ‖∑ j ∈ Ico N m, J j (z j)‖ ≤ r)
    (step : ∀ j, N ≤ j → ∀ z : E × E,
      variation w f (j+1) z ≤
        max (b.a j * variation w f j (b.pair j z)) (variation w f j (rightPair c j z)) +
        (if j < N+L then (B / L) * (b.traced t).gain j z else 0) +
        (e j - e (j+1)) * g w (j+1) z)
    (raw : physical N J b.u c.p f x y e
      (Energy.payment N L fun j => (b.traced t).value j (c.p (j+1) x))) :
    ‖f m (c.p m x) - y‖ ≤ e N + ((4 * B + 1) * T + B / (L : ℝ) + 8 * T * ‖y‖) := by
  let u := fun j => f j (b.u j (c.p (j+1) x))
  let v := fun j => f j (c.p j x)
  let R := fun j => (b.traced t).value j (c.p (j+1) x)
  let q := Energy.payment N L R
  have h : N ≤ m := (Nat.le_add_right N L).trans hm
  have active : ∀ j, N ≤ j → j < N+L → b.D x j ≤ T := by
    intro j hj hl
    have h1 := bound j hj
    rw [b.fixed j hj hl,one_mul] at h1
    exact h1
  refine sum_control J u v q y h (base _) e (low m)
    (fun j hj => raw j (mem_Ico.mp hj).1) ?_ ?_
    (b.payment t x cross budget sep active hm)
  · refine b.copy_sum f x _ (by positivity) ht (fun j hj =>
      (b.traced t).batch_lipschitz f e hb dec cap low base step hj) ?_ bound ?_
    · exact fun j hj => insert j (mem_Ico.mp hj).1 _
    exact disjoint (fun j => u j - v j)
  refine b.target_sum y _ R hb target ?_ (disjoint (fun j => -(q j • y)))
  exact fun j hj => target_norm _ _ (q j) y _ (insert j (mem_Ico.mp hj).1)

#print axioms write
#check @write
end OrbitClosed.Energy.SupBatch
