module

public import Witness.QuadValues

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


theorem values_inj (hf : ConeMap Q f) : Function.Injective (values Q F f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t h
  have he : Q (F.v+t • F.a)=t := by
    simp [QuadraticMap.map_add Q,QuadraticMap.map_smul,F.qv,F.qa,F.va,smul_eq_mul]
  exact he.symm.trans ((hf _).mp (by rw [value_all Q F f hf,he,h]))

theorem values_unit (hf : ConeMap Q f) : values Q F f 1≠0 := by
  intro he
  exact one_ne_zero (values_inj Q F f hf (he.trans (map_zero _).symm))

def ratio (t : K) := values Q F f t / values Q F f 1

theorem values_product (hf : ConeMap Q f) (t r : K) :
    values Q F f (t*r)=ratio Q F f r * values Q F f t := by
  obtain ⟨y,hy⟩ := f.surjective (ratio Q F f r • f F.a)
  have he : polar Q F.v y=r := by
    apply values_inj Q F f hf
    rw [←value_polar Q F f hf,hy,polar_smul_right,value_polar Q F f hf,F.va,smul_eq_mul,ratio,
      div_mul_cancel₀ _ (values_unit Q F f hf)]
  conv_lhs => rw [←he,←first_value Q F f hf,hy,polar_smul_right,first_value Q F f hf,
    F.va,mul_one,smul_eq_mul]

def coneHom (hf : ConeMap Q f) : K →+* K where
  toFun := ratio Q F f
  map_zero' := by simp [ratio]
  map_add' x y := by simp [ratio,add_div]
  map_one' := div_self (values_unit Q F f hf)
  map_mul' x y := by
    change values Q F f (x*y) / _ = _
    rw [values_product Q F f hf,mul_div_assoc,mul_comm]
    rfl

def coneField [Finite K] (hf : ConeMap Q f) : K ≃+* K :=
  RingEquiv.ofBijective (coneHom Q F f hf)
    ⟨(coneHom Q F f hf).injective,Finite.surjective_of_injective (coneHom Q F f hf).injective⟩

#print axioms coneField

end
end HS.AlmostSimple.Quadratic
