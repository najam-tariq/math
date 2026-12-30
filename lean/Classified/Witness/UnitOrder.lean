module

public import Witness.UnitBlock
public import Witness.SymplecticIncidence

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}
abbrev SU (K : Type) [Field K] [StarRing K] (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) K
abbrev PSU (K : Type) [Field K] [StarRing K] (n : ℕ) := SU K n ⧸ Subgroup.center (SU K n)

theorem unitary_card [Finite K] (h : FieldSize K q) (n : ℕ) :
    (Nat.card (U K n) : ℤ)=∏ i∈Finset.range n, (q:ℤ)^i*(q^(i+1)-(-1)^(i+1)) := by
  induction n with
  | zero => simp [Nat.card_unique]
  | succ n ih =>
    have he := BinarySp.card_fibers (firstCol (K:=K) (n:=n)) _ (fiber h)
    rw [he,←Nat.card_congr (blockEquiv K n),Nat.cast_mul,ih,sphere_card h,
      Finset.prod_range_succ,mul_comm]

theorem diag_mem (a : Vec K n) (h : ∀ i, norm (a i)=1) :
    diagonal a ∈ U K n := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
  exact (congrArg Matrix.diagonal (funext h)).trans Matrix.diagonal_one

def detClass (g : U K n) : {a : K // norm a=1} :=
  ⟨g.val.det,(Matrix.det_of_mem_unitary g.property).1⟩

set_option maxHeartbeats 1600000 in
theorem det_fiber (a : {a : K // norm a=1}) :
    Nat.card {g : U K (n+1) // detClass g=a}=Nat.card (SU K (n+1)) := by
  let v : Vec K (n+1) := Fin.cons a.val (fun _ => 1)
  let d : U K (n+1) := ⟨diagonal v,diag_mem _ (by
    intro i
    cases i using Fin.cases
    · simpa [v] using a.property
    · simp [v,norm])⟩
  have hd : d.val.det=a.val := by simp [d,v,det_diagonal,Fin.prod_univ_succ]
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨(d⁻¹*g.val).val,(d⁻¹*g.val).property,by
      change (d⁻¹*g.val).val.det=1
      have hg : g.val.val.det=a.val := congrArg Subtype.val g.property
      rw [UnitaryGroup.mul_val,det_mul,hg,←hd,←det_mul,←UnitaryGroup.mul_val,
        inv_mul_cancel,UnitaryGroup.one_val,det_one]⟩
    invFun := fun g => ⟨d*⟨g.val,g.property.1⟩,Subtype.ext (by
      change (d.val*g.val).det=a.val
      rw [det_mul,show g.val.det=1 from g.property.2,mul_one,hd])⟩
    left_inv := fun g => Subtype.ext (mul_inv_cancel_left d g.val)
    right_inv := fun g => Subtype.ext (congrArg (fun z : U K (n+1) => z.val)
      (inv_mul_cancel_left d (⟨g.val,g.property.1⟩ : U K (n+1)))) }

theorem special_card [Finite K] (h : FieldSize K q) (n : ℕ) :
    ((q:ℤ)+1)*Nat.card (SU K (n+1)) =
      ∏ i∈Finset.range (n+1), (q:ℤ)^i*(q^(i+1)-(-1)^(i+1)) := by
  have he := BinarySp.card_fibers (detClass (K:=K) (n:=n+1)) _ (det_fiber (K:=K) (n:=n))
  rw [norm_card h (star_one K) one_ne_zero] at he
  rw [←unitary_card h,he]
  push_cast
  rfl

#print axioms special_card
#print axioms unitary_card
#print axioms det_fiber

end
end HS.AlmostSimple.Hermitian
