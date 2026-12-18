import OrbitSeqDiagLink
import OrbitSeqPoly
import OrbitSeqTower
import OrbitSplice

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open OrbitRows OrbitRows.Splice Finset
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Transfer a comparison to either frame. The two inherited errors
have disjoint supports, so they contribute `D` just once. -/
theorem compare_step (r : ((X ⊕ X) ⊕ Z) ≃ Y) {T A H K : Op X} {L : Op Z} {W : Op Y}
    {n : ℕ} {s : Finset ℕ} {c : ℕ → ℂ} {ζ D e : ℝ}
    (hζ : 0 ≤ ζ) (hd : 0 ≤ D) (hs : s ⊆ range n) (hc : ∑ k ∈ s, ‖c k‖ ≤ e)
    (low : Stable W (diag r T A L) n ζ)
    (ht : Good (poly s c T - H) D) (ha : Good (poly s c A - K) D) :
    Good (poly s c W - diag r H K (poly s c L)) (D + ζ*e) := by
  have h : Good (poly s c W - poly s c (diag r T A L)) (ζ*e) :=
    Bound.mono (low.2 s hs c) (mul_le_mul_of_nonneg_left hc hζ)
  have b : Good (poly s c (diag r T A L) - diag r H K (poly s c L)) D := by
    rw [diag_poly,diag_sub,sub_self]
    exact diag_good r ht ha (zero_good hd)
  have t := h.plus b
  rw [sub_add_sub_cancel,add_comm] at t
  exact t

namespace Windows
variable {I J : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] (a : Windows I)

/-- `A` is the auxiliary matrix. `J` combines the shift and all zero
summands, allowing different concrete index types at every stage. -/
structure Copies (J : ℕ → Type) [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] where
  A : ∀ j, Op (I j)
  r : ∀ j, Split (a.i j) (a.i (j+1)) (J j)
  L : ∀ j, Op (J j)
  low : ∀ j, Stable (a.T (j+1)) (diag (r j).e (a.T j) (A j) (L j))
    (a.d j) (a.w j - a.w (j+1))
  aux : ∀ j, Stable (A (j+1)) (diag (r j).e (A j) (A j) (L j))
    (a.d j) (a.w j - a.w (j+1))
  shift : ∀ j k, 0 < k → k < a.d j → Good (L j ^ k) 2

namespace Copies
variable {a} (g : a.Copies J) (m : ℕ) (e b : ℝ)

/-- The initial interpolation is needed only on the two equal endpoints.
There is no bound on the physical head `U` in this interface. -/
structure Fit (U V : Op (I m)) (s : Finset ℕ) (c : ℕ → ℂ) : Prop where
  nonneg : 0 ≤ b
  pos : ∀ k ∈ s, 0 < k
  deg : ∀ k ∈ s, k < a.d (m+1)
  mass : ∑ k ∈ s, ‖c k‖ ≤ e
  bound : Good V b
  phys : Good (poly s c (a.T (m+1)) - diag (g.r m).e U V 0) e
  aux : Good (poly s c (g.A (m+1)) - diag (g.r m).e V V 0) e

end Copies
end Windows

#print axioms compare_step
end OrbitSeq
