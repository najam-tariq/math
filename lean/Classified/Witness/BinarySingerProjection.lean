module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple.BinarySinger

abbrev K := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module K V]

def average (T : Module.End K V) : Module.End K V := ∑ i ∈ Finset.range 31, T^i

private theorem shift_sum (T : Module.End K V) (h : T^31=1) :
    (∑ i ∈ Finset.range 31, T^(i+1)) = average T := by
  apply add_right_cancel (b := (1:Module.End K V))
  calc
    _ = ∑ i ∈ Finset.range 32, T^i := by
      simpa only [pow_zero] using (Finset.sum_range_succ' (fun i : ℕ => T^i) 31).symm
    _ = _ := by rw [Finset.sum_range_succ,h,average]

theorem mul_average (T : Module.End K V) (h : T^31=1) : T*average T=average T := by
  rw [show T*average T=T*(∑ i ∈ Finset.range 31,T^i) from rfl,Finset.mul_sum]
  simp_rw [← pow_succ']
  exact shift_sum T h

theorem average_mul (T : Module.End K V) (h : T^31=1) : average T*T=average T := by
  rw [show average T*T=(∑ i ∈ Finset.range 31,T^i)*T from rfl,Finset.sum_mul]
  simp_rw [← pow_succ]
  exact shift_sum T h

theorem hits_fixed_space (T : Module.End K V) (h : T^31=1) (v : V) :
    T (average T v)=average T v :=
  congrArg (fun L : Module.End K V => L v) (mul_average T h)

theorem average_fixed (T : Module.End K V) (v : V) (hv : T v=v) : average T v=v := by
  have hp (n : ℕ) : (T^n) v=v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,hv]
  rw [average,LinearMap.sum_apply]
  simp only [hp,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul K]
  rw [show ((31:ℕ):K) = 1 by decide,one_smul]

theorem average_range (T : Module.End K V) (h : T^31=1) :
    (average T).range = (T-1).ker := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    change T (average T v)-average T v=0
    rw [hits_fixed_space T h,sub_self]
  · intro hx
    have hfix : T x=x := sub_eq_zero.mp hx
    exact ⟨x,average_fixed T x hfix⟩

private theorem preserves_ker_of_mul_eq (S T : Module.End K V) (h : S*T=S)
    {x : V} (hx : x∈S.ker) : T x∈S.ker := by
  change S (T x)=0
  have hEq : S (T x)=S x := congrArg (fun L : Module.End K V => L x) h
  exact hEq.trans (LinearMap.mem_ker.mp hx)

theorem average_ker_invariant (T : Module.End K V) (h : T^31=1) {x : V}
    (hx : x ∈ (average T).ker) : T x ∈ (average T).ker :=
  preserves_ker_of_mul_eq (average T) T (average_mul T h) hx

theorem fixed_vector_uniqueness_in_ker (T : Module.End K V) {x : V}
    (hT : T x=x) (hx : x ∈ (average T).ker) : x=0 :=
  (average_fixed T x hT).symm.trans hx

#print axioms average_range
#print axioms average_ker_invariant
end HS.AlmostSimple.BinarySinger
