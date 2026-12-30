module

public import Witness.QuadDerived

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

abbrev Coords (K : Type) (d : ℕ) := Fin d → K
abbrev Space (K E : Type) (d : ℕ) := Coords K d × Coords K d × E

def form (d : ℕ) : QuadraticForm K (Space K E d) :=
  let a := LinearMap.fst K (Coords K d) (Coords K d × E)
  let b := LinearMap.snd K (Coords K d) (Coords K d × E)
  let c := (LinearMap.fst K (Coords K d) E).comp b
  let t := (LinearMap.snd K (Coords K d) E).comp b
  (∑ i : Fin d, QuadraticMap.linMulLin ((LinearMap.proj i).comp a) ((LinearMap.proj i).comp c)) +
    Q.comp t

theorem form_apply (x : Space K E d) :
    form Q d x=x.1 ⬝ᵥ x.2.1 + Q x.2.2 := by
  simp [form,QuadraticMap.sum_apply,dotProduct]

def orth (Q : QuadraticForm K E) : Subgroup (E ≃ₗ[K] E) where
  carrier := {g | ∀ x, Q (g x)=Q x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := (hg (g.symm x)).symm.trans (by rw [g.apply_symm_apply])

instance [Finite E] : Finite (orth Q) :=
  Finite.of_injective (fun g : orth Q => (g.val : E → E))
    (fun _ _ e => Subtype.ext (LinearEquiv.ext (congrFun e)))

abbrev POmega (d : ℕ) := project (orth (form Q d))

def move (g : SL(d,K)) (x : Space K E d) : Space K E d :=
  (g.val *ᵥ x.1, (g⁻¹).valᵀ *ᵥ x.2.1, x.2.2)

@[simp] theorem mat_mul (g h : SL(d,K)) : (g*h).val=g.val*h.val := rfl

omit [AddCommGroup E] [Module K E] in
theorem move_mul (g h : SL(d,K)) (x : Space K E d) :
    move (g*h) x=move g (move h x) := by
  simp only [move,_root_.mul_inv_rev,mat_mul,transpose_mul,mulVec_mulVec]

omit [AddCommGroup E] [Module K E] in
theorem move_one (x : Space K E d) : move (1:SL(d,K)) x=x := by simp [move]

theorem move_form (g : SL(d,K)) (x : Space K E d) :
    form Q d (move g x)=form Q d x := by
  rw [form_apply,form_apply]
  simp only [move]
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,←mat_mul,inv_mul_cancel,
    show (1:SL(d,K)).val=1 from rfl,one_mulVec]

#print axioms move_form

end
end HS.AlmostSimple.Quadratic
