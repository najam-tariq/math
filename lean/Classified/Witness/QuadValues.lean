module

public import Witness.QuadConePolar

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


def values : K →+ K where
  toFun t := polar Q (f F.u) (f (t • F.b))
  map_zero' := by simp
  map_add' t r := by rw [add_smul,map_add,polar_add_right]

theorem first_value (hf : ConeMap Q f) (t : K) (x : E) :
    polar Q (f (t • F.v)) (f x)=values Q F f (t * polar Q F.v x) := by
  rw [cone_factor Q f hf F.qv F.qu F.qb F.ub F.vu F.vb F.va]
  exact plane_link Q F f hf _ _

theorem partner_value (hf : ConeMap Q f) (x : E) :
    polar Q (f F.a) (f x)=values Q F f (polar Q F.a x) := by
  have h := cone_factor Q f hf F.qa F.qu F.qb F.ub F.au F.ab
    (z:=F.v) (by rw [polar_comm,F.va]) 1 x
  rw [one_smul,polar_comm _ (f F.a) (f (_ • F.v))] at h
  rw [h,first_value Q F f hf,F.va,mul_one]

theorem value_free (hf : ConeMap Q f) (x : E) (hx : polar Q F.v x≠0) :
    Q (f x)=values Q F f (Q x) := by
  let t := -Q x / polar Q F.v x
  have ht : t*polar Q F.v x= -Q x := div_mul_cancel₀ _ hx
  have hz : Q (t • F.v+x)=0 := by
    rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,F.qv,smul_zero,zero_add,
      polar_smul_left,smul_eq_mul,ht,add_neg_cancel]
  have he := (hf _).mpr hz
  rw [map_add,QuadraticMap.map_add Q,(hf (t • F.v)).mpr (by simp [QuadraticMap.map_smul,F.qv]),
    zero_add,first_value Q F f hf,ht,map_neg,←sub_eq_add_neg,sub_eq_zero] at he
  exact he

theorem value_all (hf : ConeMap Q f) (x : E) :
    Q (f x)=values Q F f (Q x) := by
  by_cases hx : polar Q F.v x=0
  · have ht := value_free Q F f hf (F.a+x) (by simp [F.va,hx])
    rw [map_add f,QuadraticMap.map_add Q,QuadraticMap.map_add Q,
      (hf _).mpr F.qa,F.qa,zero_add,zero_add,partner_value Q F f hf,map_add,add_right_cancel_iff] at ht
    exact ht
  exact value_free Q F f hf _ hx

theorem value_polar (hf : ConeMap Q f) (x y : E) :
    polar Q (f x) (f y)=values Q F f (polar Q x y) := by
  rw [polar,←map_add f,value_all Q F f hf,value_all Q F f hf,value_all Q F f hf,
    ←map_sub,←map_sub]; rfl

#print axioms value_all
#print axioms value_polar

end
end HS.AlmostSimple.Quadratic
