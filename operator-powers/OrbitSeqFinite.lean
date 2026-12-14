import OrbitSeqSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace OrbitSeq
open Finset Filter Topology
open scoped ENNReal

variable (p : Scale) {X : Type} [Fintype X] (i : X ↪ ℕ)

/-- A finite coordinate window carries the norm of the ambient scale. -/
def size (v : X → ℂ) := ‖WithLp.toLp p.val v‖

theorem size_nonneg (v : X → ℂ) : 0 ≤ size p v := norm_nonneg _

theorem size_pow (hp : p.val ≠ ∞) (v : X → ℂ) :
    size p v ^ p.val.toReal = ∑ j, ‖v j‖ ^ p.val.toReal := by
  have h := zero_lt_one.trans_le (real_one_le p hp)
  rw [size,PiLp.norm_eq_sum h,one_div,Real.rpow_inv_rpow (by positivity) h.ne']
  rfl

theorem size_sup (v : X → ℂ) : size supScale v = ‖v‖ := PiLp.norm_toLp v

def read : Space p →L[ℂ] (X → ℂ) := ContinuousLinearMap.pi fun j => coord p (i j)

def put : (X → ℂ) →L[ℂ] Space p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j, v j • vec p (i j)
      map_add' := fun u v => by simp only [Pi.add_apply,add_smul,sum_add_distrib]
      map_smul' := fun a v => by simp only [Pi.smul_apply,smul_sum,smul_smul,RingHom.id_apply,
        smul_eq_mul] }

theorem coord_put (v : X → ℂ) (n : ℕ) :
    coord p n (put p i v) = ∑ j, if n = i j then v j else 0 := by
  change coord p n (∑ j, v j • vec p (i j)) = _
  simp only [map_sum,map_smul,coord_vec,smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem coord_put_on (v : X → ℂ) (j : X) : coord p (i j) (put p i v) = v j := by
  classical
  rw [coord_put]
  simp [i.injective.eq_iff]

theorem coord_put_off (v : X → ℂ) {n : ℕ} (hn : n ∉ Set.range i) :
    coord p n (put p i v) = 0 := by
  rw [coord_put]
  exact sum_eq_zero fun j _ => if_neg fun h => hn ⟨j,h.symm⟩

theorem read_put (v : X → ℂ) : read p i (put p i v) = v := funext (coord_put_on p i v)

def cut : Space p →L[ℂ] Space p := (put p i).comp (read p i)

theorem cut_on (x : Space p) {n : ℕ} (hn : n ∈ Set.range i) :
    coord p n (cut p i x) = coord p n x := by
  obtain ⟨j,rfl⟩ := hn
  exact coord_put_on p i (read p i x) j

theorem cut_off (x : Space p) {n : ℕ} (hn : n ∉ Set.range i) :
    coord p n (cut p i x) = 0 := coord_put_off p i _ hn

#print axioms size_nonneg
#print axioms size_pow
#print axioms size_sup
#print axioms coord_put
#print axioms coord_put_on
#print axioms coord_put_off
#print axioms read_put
#print axioms cut_on
#print axioms cut_off
end OrbitSeq
