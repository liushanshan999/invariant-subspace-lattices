import OrbitRepairLink

set_option autoImplicit false
noncomputable section
namespace OrbitRows.Splice.Geo.Repair
open OrbitSeq OrbitInsert Carry
variable {X Y Z : Type} {i : X ↪ ℕ} {j : Y ↪ ℕ} (r : Split i j Z)
    {G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} {H : (Y → ℂ) ≃ₗ[ℂ] (Y → ℂ)}
    {t : ℂ} {ht : t ≠ 0} {F : Bool → (Y → ℂ) →ₗ[ℂ] (X → ℂ)}
    {D D' : (Bool → Op X) → Op Y} (h : Wiring r.e G ht H F D D')

variable [Fintype X]
theorem pair_link (G : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)) (ht : t ≠ 0) (u v : X → ℂ) :
    pairAt r.e G ht u v = link i j v + link (second r) j (t • G (u-v)) :=
  embed_pair r v (t • G (u-v))

include h in
theorem pair_aux (u v : X → ℂ) :
    H (pairAt r.e G ht u v) = link i j (G v) + link (second r) j (t • G u) := by
  rw [pairAt,h.send,physical_change_slots]
  exact embed_pair r (G v) (t • G u)

omit [Fintype X] in
include h in
theorem extract_aux (v : Y → ℂ) :
    extract r.e (H v) = auxiliary G ht (F false v,F true v) := by
  rw [h.chart,← h.read,physical_change_slots]

variable [Fintype Y]
omit [Fintype X] in
include h in
theorem right_link : F true = link j i := by
  apply LinearMap.ext
  intro v
  funext x
  rw [read_old r,← h.read]
  rfl

omit [Fintype X] in
include h in
theorem old_chart (v : Y → ℂ) : link j i (H v) = G (link j i v) := by
  funext x
  rw [read_old r,extract_aux r h,← right_link r h]
  rfl

omit [Fintype X] in
include h in
theorem second_phys (v : Y → ℂ) : link j (second r) v = t • G (F false v - link j i v) := by
  funext x
  rw [read_second,← h.read,← right_link r h]
  rfl

omit [Fintype X] in
include h in
theorem second_aux (v : Y → ℂ) : link j (second r) (H v) = t • G (F false v) := by
  funext x
  rw [read_second,extract_aux r h]
  rfl

#print axioms pair_link
#print axioms pair_aux
#print axioms extract_aux
#print axioms right_link
#print axioms old_chart
#print axioms second_phys
#print axioms second_aux
end OrbitRows.Splice.Geo.Repair
