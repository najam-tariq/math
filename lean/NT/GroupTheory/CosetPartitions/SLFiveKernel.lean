import NT.GroupTheory.CosetPartitions.DisplacementReduction

namespace HS.Fibres

open Matrix
open scoped MatrixGroups Matrix

abbrev SLFive := SL(2,ZMod 5)

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem neg_eq_only_zero (x : ZMod 5) (h : -x = x) : x = 0 := by
  have hz : 2*x = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

/-- The square-one matrices in SL₂(F₅) are exactly the central
scalars. Entrywise inverse comparison checks that no other
involution is killed in the small 2-kernel. -/
theorem sl_five_sq_eq_one_iff_center (A : SLFive) :
    A^2 = 1 ↔ A ∈ Subgroup.center SLFive := by
  constructor
  · intro h
    rw [pow_two] at h
    have hInv : A⁻¹ = A := by
      calc
        _ = A⁻¹*(A*A) := by rw [h,mul_one]
        _ = _ := by simp
    have hMat : ((A⁻¹ : SLFive) : Matrix (Fin 2) (Fin 2) (ZMod 5)) = A.1 :=
      congrArg Subtype.val hInv
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hMat
    have hdiag : A.1 1 1 = A.1 0 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) => M 0 0) hMat
    have h01 : A.1 0 1 = 0 := neg_eq_only_zero _ (by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) => M 0 1) hMat)
    have h10 : A.1 1 0 = 0 := neg_eq_only_zero _ (by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) => M 1 0) hMat)
    have hd := A.2
    rw [Matrix.det_fin_two,hdiag,h01,h10,zero_mul,sub_zero] at hd
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨A.1 0 0, by simpa [pow_two] using hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01,h10,hdiag]
  · intro h
    obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    have hr₂ : r^2 = 1 := by simpa using hr
    rw [pow_two]
    apply Subtype.ext
    change A.1*A.1 = 1
    rw [← he, ← map_mul, ← pow_two, hr₂, map_one]

theorem sl_five_square_one_values (A : SLFive) (h : A^2 = 1) :
    A.1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∨ A.1 = -1 := by
  obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((sl_five_sq_eq_one_iff_center A).1 h)
  have h₂ : r^2 = 1 := by simpa using hr
  rcases sq_eq_one_iff.mp h₂ with hs | hs
  · left
    rw [hs, map_one] at he
    exact he.symm
  · right
    rw [hs, map_neg, map_one] at he
    exact he.symm

theorem sl_five_valuation_kernel_eq_center :
    ValuationKernel.valuationKernel SLFive 2 1 = Subgroup.center SLFive := by
  apply le_antisymm
  · apply (ValuationKernel.valuationKernel_le_iff _).mpr
    intro H b hb hcard x hx
    let y : H := ⟨x,hx⟩
    have hpow : y^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (pow_card_eq_one' (x := y))).trans
        (hcard.symm ▸ (show 2^b ∣ 2 from (pow_one (2:ℕ)) ▸ pow_dvd_pow 2 hb)))
    exact (sl_five_sq_eq_one_iff_center x).1 (congrArg Subtype.val hpow)
  · intro x hx
    have hd := orderOf_dvd_of_pow_eq_one ((sl_five_sq_eq_one_iff_center x).2 hx)
    obtain ⟨b,hb,hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 1)).mp (by simpa using hd)
    apply Subgroup.subset_closure
    exact ⟨Subgroup.zpowers x,b,hb,(Nat.card_zpowers x).trans hcard,Subgroup.mem_zpowers x⟩

def sl_five_small_kernel_quotient : (SLFive ⧸ ValuationKernel.valuationKernel SLFive 2 1) ≃*
    PSL(2,ZMod 5) :=
  QuotientGroup.quotientMulEquivOfEq sl_five_valuation_kernel_eq_center

#print axioms sl_five_valuation_kernel_eq_center
#print axioms sl_five_small_kernel_quotient
#print axioms sl_five_square_one_values

end HS.Fibres
