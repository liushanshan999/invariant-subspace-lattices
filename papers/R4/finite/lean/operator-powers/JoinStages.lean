import JoinLink
import JoinEmbed
import JoinGlobal

set_option autoImplicit false
noncomputable section
namespace JoinStages
open JoinLimit Filter Topology

variable {ι : Type} [Fintype ι] {L : Type} [SemilatticeSup L] {label : ι → L}
  (p : JoinLink.Path label)

private theorem nil {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (E : (K →L[ℂ] K) →ₗᵢ[ℂ] Op) (hm : ∀ A B, E (A * B) = E A * E B)
    (A : K →L[ℂ] K) {d : ℕ} (hd : 0 < d) (h : A ^ d = 0) : E A ^ d = 0 := by
  have hp (m : ℕ) : E (A^(m+1)) = E A ^ (m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ A (m+1), hm, ih, ← pow_succ]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← hp, h, map_zero]

private def assemble (e : ∀ n, (p.s n).v.K →ₗᵢ[ℂ] H)
    (E : JoinGlobal.Family (fun n => (p.s n).v.K) e (fun n => (p.edge n).R)) :
    Stages where
  S n := E.ext n (p.s n).v.p.S
  width n := (p.s n).width
  vanish := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds JoinBudget.tol_zero
    (fun n => (p.s n).hw.le) (fun n => (p.s n).upper)
  nonneg n := (p.s n).hw.le
  start := by
    rw [(E.ext 0).norm_map]
    exact p.start
  step n := by
    rw [← E.step n, ← map_sub, (E.ext (n+1)).norm_map]
    exact (p.edge n).err
  degree n := (p.s n).v.d
  pos n := Nat.zero_lt_of_lt (p.s n).v.p.large
  nil n := nil (E.ext n) (E.mul n) (p.s n).v.p.S (Nat.zero_lt_of_lt (p.s n).v.p.large)
    (p.s n).v.p.nilpotent
  small n := (p.s n).spectral

/-- One coherent embedding and extension family realizes all the finite stages on ℓ². -/
theorem realize :
    ∃ (e : ∀ n, (p.s n).v.K →ₗᵢ[ℂ] H)
      (E : JoinGlobal.Family (fun n => (p.s n).v.K) e (fun n => (p.edge n).R)),
      (∀ n x, e (n+1) ((p.edge n).j x) = e n x) ∧
      (∀ x : H, ∃ u : ℕ → H, (∀ n, u n ∈ LinearMap.range (e n).toLinearMap) ∧
        Tendsto u atTop (𝓝 x)) ∧
      ∃ s : Stages, (∀ n, s.S n = E.ext n (p.s n).v.p.S) ∧
        (∀ n, s.width n = (p.s n).width) := by
  obtain ⟨e,hc,hd⟩ := JoinEmbed.realize (fun n => (p.s n).v.K)
    (fun n => (p.edge n).j) (fun n => (p.edge n).inc)
  obtain ⟨E⟩ := JoinGlobal.extend (fun n => (p.s n).v.K) e
    (fun n => (p.edge n).R) (fun n => (p.edge n).j) hc
    (fun n => (p.edge n).comm) (fun n => (p.edge n).mul) hd
  exact ⟨e,E,hc,hd,assemble p e E,fun _ => rfl,fun _ => rfl⟩

#print axioms realize
#check @realize
end JoinStages
