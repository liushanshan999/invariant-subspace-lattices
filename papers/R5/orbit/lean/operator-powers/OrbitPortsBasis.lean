import OrbitPortsPad

set_option autoImplicit false
noncomputable section
namespace OrbitInsert
open OrbitRows OrbitRows.Build Module
variable {J X Y : Type} {d : ℕ} [Fintype J]
    (b : Basis (J × Fin d) ℂ (X → ℂ))
    (f : Basis ((J × Bool) × Fin d) ℂ (Y → ℂ))

def send (k : Bool) := b.constr ℂ fun i => f ((i.1,k),i.2)
def takeEnd (k : Bool) := f.constr ℂ fun i =>
  if i.1.2 = k then b (i.1.1,i.2) else 0
def nodeOp (D : Op Y) := f.constr ℂ fun i => nodes i.1 • D (f i)

omit [Fintype J] in
theorem recover_slots (y : Y → ℂ) :
    send b f false (takeEnd b f false y) + send b f true (takeEnd b f true y) = y := by
  suffices (send b f false).comp (takeEnd b f false) +
      (send b f true).comp (takeEnd b f true) = (LinearMap.id : Op Y) from
    LinearMap.congr_fun this y
  apply f.ext
  rintro ⟨⟨a,k⟩,i⟩
  cases k <;> rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.id_apply,takeEnd,takeEnd,Basis.constr_basis,Basis.constr_basis] <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,map_zero,add_zero,zero_add] <;>
    rw [send,Basis.constr_basis]

theorem node_eq (D : Op Y) (a : J × Bool) (i : Fin d) :
    nodeOp f D (f (a,i)) = nodes a • D (f (a,i)) := by rw [nodeOp,Basis.constr_basis]

def fromBasis (T : Op X) (D : Op Y) (ht : Extends b T) (hf : Extends f D) :
    Ports b T D (nodeOp f D) where
  put := send b f
  get := takeEnd b f
  step k x := by
    suffices (send b f k).comp T = D.comp (send b f k) from LinearMap.congr_fun this x
    apply b.ext
    rintro ⟨a,i⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,ht,send,Basis.constr_basis,hf]
    split
    · rw [Basis.constr_basis]
    · rw [map_zero]
  weight k a i := by rw [send,Basis.constr_basis,node_eq]
  rest x := by rw [recover_slots,sub_self,map_zero]

#print axioms recover_slots
#print axioms node_eq
end OrbitInsert
