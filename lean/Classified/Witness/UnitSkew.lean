module

public import Witness.UnitAll
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

def skewForm (v : Vec K n) : Vec K n →+ traceZero K where
  toFun w := ⟨pair w v-pair v w,by
    change star _= -_
    rw [star_sub,flip,flip,neg_sub]⟩
  map_zero' := Subtype.ext (by change pair 0 v-pair v 0=0; simp)
  map_add' x y := Subtype.ext (by
    change pair (x+y) v-pair v (x+y)=pair x v-pair v x+(pair y v-pair v y)
    rw [left_add,right_add]; ring)

theorem skew_sub (v w z : Vec K n) : skewForm (v-w) z=skewForm v z-skewForm w z := by
  apply Subtype.ext
  change pair z (v-w)-pair (v-w) z=pair z v-pair v z-(pair z w-pair w z)
  rw [left_sub,right_sub]; ring

theorem skew_onto [Finite K] (h : FieldSize K q) (hv : v≠0) :
    Function.Surjective (skewForm v) := by
  intro t
  obtain ⟨u,hu⟩ := partner hv
  obtain ⟨a,ha⟩ := trace_surj h (star_one K)
  refine ⟨(-t.val*a) • u,Subtype.ext ?_⟩
  change pair _ v-pair v _=t.val
  rw [←flip v,right_smul,hu,mul_one,StarMul.star_mul,star_neg,
    show star t.val= -t.val from t.property,neg_neg]
  linear_combination t.val*ha

theorem held_bound [Finite K] (h : FieldSize K q)
    (L : AddSubgroup (Vec K n)) (M : AddSubgroup (traceZero K))
    (t : traceZero K) (ht : t∉M) (hc : ∀ x∈L, ∀ y∈L, skewForm x y∈M) :
    Nat.card L ≤ q^n := by
  classical
  let m := QuotientAddGroup.mk' M
  have hne : m t≠0 := fun e => ht ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hne
  let g (x : L) := QuotientAddGroup.lift L (m.comp (skewForm x.val)) (by
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hc _ x.property _ hy))
  let f (x : L) := χ.compAddMonoidHom (g x)
  have hi : Function.Injective f := by
    intro x y e
    by_contra he
    obtain ⟨z,hz⟩ := skew_onto h (sub_ne_zero.mpr (fun h => he (Subtype.ext h))) t
    have hh : χ (m (skewForm x.val z))=χ (m (skewForm y.val z)) :=
      DFunLike.congr_fun e (QuotientAddGroup.mk' L z)
    apply hχ
    rw [←hz,skew_sub,map_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,hh,
      ←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  letI := Fintype.ofFinite (Vec K n ⧸ L)
  have he := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α:=AddChar _ ℂ),AddChar.card_eq,←Nat.card_eq_fintype_card] at he
  have hh := Nat.mul_le_mul_right (Nat.card L) he
  rw [←AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,Nat.card_fun,Nat.card_fin,
    h.card,←pow_mul,mul_comm 2,pow_mul,pow_two] at hh
  by_contra! e
  exact hh.not_gt (Nat.mul_self_lt_mul_self e)

#print axioms held_bound

end
end HS.AlmostSimple.Hermitian
