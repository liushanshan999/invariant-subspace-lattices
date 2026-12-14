import OrbitSeqRows
import OrbitSeqTower
import OrbitSeqBlocks
import OrbitRealize

set_option autoImplicit false
noncomputable section
namespace OrbitSeq.Windows
open OrbitRows OrbitLimit OrbitClosed Filter Topology Polynomial Set
variable {X : ℕ → Type} [∀ m, Fintype (X m)] [∀ m, DecidableEq (X m)]
    (a : Windows X)

/-- The recurrence and approximation conditions below only refer to finite matrices. -/
def Recurrent : Prop :=
  ∀ q : ℕ, 0 < q → ∀ u v : ℂ, ‖u‖ + ‖v‖ ≤ 2 →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, ∃ u' v' : ℂ,
      k ≤ m ∧ k ≤ n ∧ ‖u'-u‖ ≤ ε ∧ ‖v'-v‖ ≤ ε ∧ a.Turn m (q*n) u' v'

theorem frequent (h : a.Recurrent) : Frequent a.tower := by
  intro q hq u v huv k ε he
  obtain ⟨m,n,x,y,hm,hn,hx,hy,t⟩ := h q hq u v huv k ε he
  exact ⟨m,n,x,y,hm,hn,hx,hy,a.convert_turn _ _ _ _ t⟩

theorem finite_bound (j : ℕ) :
    BoundedMatrix (entry (a.i j) (a.T j)) (a.L + a.w 0) := by
  obtain ⟨hb,good⟩ := a.major j 1 Nat.one_pos (a.first.trans_le (a.grow (Nat.zero_le j)))
  rw [pow_one] at good
  have h := (a.tower supScale).accumulate (fun n => a.R n 1) 0 a.L a.L le_rfl a.init
    (fun m _ => a.single m) j (Nat.zero_le j)
  have h' : a.R j 1 ≤ a.L + a.w 0 :=
    h.trans (add_le_add le_rfl (sub_le_self _ ((a.tower supScale).nonneg j)))
  exact entry_bound _ _ (hb.trans h') (Bound.mono good h')

variable {P : Type} [SemilatticeSup P] [OrderBot P] [Countable P]

/-- The actual sequence spaces, truncations, coefficients and finite-matrix
norms are no longer supplied as hypotheses. Ideal geometry and writing remain inputs. -/
theorem realize (h : a.Recurrent) (d : ∀ p, FiniteHeads P (Space p))
    (w : ∀ p, Heads.Writes (d p).toHeads (a.tower p).sections) :
    ∃ (T : ∀ p, Space p →L[ℂ] Space p) (B : ℕ → ℕ → ℂ),
      BoundedMatrix B (a.L + a.w 0) ∧
      (∀ p, ‖T p‖ ≤ a.L + a.w 0) ∧
      (∀ p x, Tendsto (fun j => lift p (a.i j) (a.T j) x) atTop (𝓝 (T p x))) ∧
      (∀ r c, Tendsto (fun j => entry (a.i j) (a.T j) r c) atTop (𝓝 (B r c))) ∧
      (∀ p r c, coord p r (T p (vec p c)) = B r c) ∧
      (∀ q : ℕ, 0 < q → ∀ f, OrbitPower.Approx T q f) ∧
      (∀ p, (d p).toHeads.Result (T p)) ∧
      ∀ p (q : ℕ), 0 < q → ∀ U V : Submodule ℂ (Space p), U < V →
        IsClosed (U : Set (Space p)) → MapsTo (T p ^ q) (U : Set (Space p)) U →
        MapsTo (T p ^ q) (V : Set (Space p)) V → ¬ FiniteDimensional ℂ (Gap U V) := by
  obtain ⟨T,B,ht,lim,ent,common,powers,cls,gap⟩ :=
    from_towers a.tower (a.frequent h) d w vec coord
      (fun j => entry (a.i j) (a.T j)) a.matrix
  exact ⟨T,B,matrix_limit a.finite_bound ent,ht,lim,ent,common,powers,cls,gap⟩

#print axioms frequent
#print axioms finite_bound
#print axioms realize
#check @realize
end OrbitSeq.Windows
