module

public import Witness.QuadInsert

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


variable [Finite K] [Finite E]

omit [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E] in
theorem space_card (d : ℕ) :
    Nat.card (Space K E d)=Nat.card K^(2*d)*Nat.card E := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,two_mul,pow_add,mul_assoc]

omit [Finite K] [Finite E] in
theorem base_null (h : Q.Anisotropic) : Nat.card (Null Q)=1 := by
  letI : Unique (Null Q) := ⟨⟨⟨0,Q.map_zero⟩⟩,fun x => Subtype.ext (h _ x.property)⟩
  exact Nat.card_unique

theorem null_rec (d : ℕ) :
    Nat.card (Null (form Q (d+1)))=Nat.card K*Nat.card (Null (form Q d))+
      (Nat.card K-1)*(Nat.card K^(2*d)*Nat.card E) := by
  rw [←change_null _ _ (insertPair K E d) (insert_eval Q),null_step,space_card]

theorem null_number (h : Q.Anisotropic) (d : ℕ) :
    Nat.card (Null (form Q (d+1)))=(Nat.card K^(d+1)-1)*(Nat.card K^d*Nat.card E+1)+1 := by
  let q := Nat.card K
  have hq : 0<q := Nat.card_pos
  induction d with
  | zero =>
    rw [null_rec,←change_null Q _ emptyBlock (empty_eval Q),base_null Q h]
    simp only [mul_zero,pow_zero,one_mul,mul_one,pow_one,zero_add]
    change q+(q-1)*Nat.card E=(q-1)*(Nat.card E+1)+1
    rw [mul_add,mul_one,add_assoc,Nat.sub_add_cancel hq,add_comm]
  | succ d ih =>
    rw [null_rec,ih]
    change q*((q^(d+1)-1)*(q^d*Nat.card E+1)+1)+(q-1)*(q^(2*(d+1))*Nat.card E)=
      (q^(d+1+1)-1)*(q^(d+1)*Nat.card E+1)+1
    have h1 := Nat.sub_add_cancel (show 1≤q^(d+1) from pow_pos hq _)
    have h2 := Nat.sub_add_cancel (show 1≤q^(d+1+1) from pow_pos hq _)
    have h3 := Nat.sub_add_cancel hq
    rw [mul_comm 2,pow_mul]
    zify at h1 h2 h3 ⊢
    rw [eq_sub_of_add_eq h1,eq_sub_of_add_eq h2,eq_sub_of_add_eq h3]
    ring

#print axioms null_number

end
end HS.AlmostSimple.Quadratic
