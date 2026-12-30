module

public import Witness.QuadField

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D] (F : Frame Q D) (f : E ≃+ E)


theorem regular_separate (hr : Regular Q) (he : Q v=Q w)
    (hp : ∀ y, polar Q v y=polar Q w y) : v=w := by
  apply sub_eq_zero.mp
  apply hr
  · rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,polar_neg_right,he,hp,
      polar_self,two_smul,add_neg_cancel]
  intro y
  rw [polar_sub_left,hp,sub_self]

variable [Finite K]

theorem cone_value (hf : ConeMap Q f) (t : K) :
    values Q F f t=values Q F f 1 * coneField Q F f hf t := by
  change _=values Q F f 1 * (values Q F f t / values Q F f 1)
  rw [mul_comm,div_mul_cancel₀ _ (values_unit Q F f hf)]

theorem cone_smul (hr : Regular Q) (hf : ConeMap Q f) (t : K) (x : E) :
    f (t • x)=coneField Q F f hf t • f x := by
  apply regular_separate Q hr
  · rw [value_all Q F f hf,QuadraticMap.map_smul,QuadraticMap.map_smul,value_all Q F f hf,
      smul_eq_mul,smul_eq_mul,cone_value Q F f hf,cone_value Q F f hf (Q x),
      map_mul,map_mul]
    ring
  intro y
  obtain ⟨z,rfl⟩ := f.surjective y
  rw [value_polar Q F f hf,polar_smul_left,polar_smul_left,value_polar Q F f hf,
    smul_eq_mul,smul_eq_mul,cone_value Q F f hf,cone_value Q F f hf (polar Q x z),map_mul]
  ring

def Similitude (Q : QuadraticForm K E) (f : E ≃+ E) (σ : K ≃+* K) (c : K) :=
  c≠0 ∧ (∀ t x, f (t • x)=σ t • f x) ∧ ∀ x, Q (f x)=c * σ (Q x)

theorem cone_similitude (hr : Regular Q) (hf : ConeMap Q f) :
    Similitude Q f (coneField Q F f hf) (values Q F f 1) :=
  ⟨values_unit Q F f hf,cone_smul Q F f hr hf,fun x =>
    (value_all Q F f hf x).trans (cone_value Q F f hf _)⟩

#print axioms cone_similitude

end
end HS.AlmostSimple.Quadratic
