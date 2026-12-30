module

public import Witness.UnitAxisLift

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem project_scalar {g k : SU K n} {c : K} (h : g.val=c • k.val) : π K n g=π K n k := by
  rw [←mul_inv_eq_one,←map_inv,←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro z
  apply Subtype.ext
  change z.val*(g.val*(k⁻¹).val)=(g.val*(k⁻¹).val)*z.val
  have hk : k.val*(k⁻¹).val=1 :=
    congrArg (fun a : SU K n => a.val) (mul_inv_cancel k)
  rw [h,Matrix.smul_mul,hk,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem lift_comm [Finite K] [Fact p.Prime] [CharP K p] (h : FieldSize K q)
    (hn : 3≤n) (hd : p ∣ q) {g k : SU K n} (hk : k∈flag v)
    (hc : Commute (π K n g) (π K n k)) : Commute g k := by
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
  have he := flag_pow p hn hk
  exact lift_unique h hn hd (by rw [conj_pow,he,mul_one,mul_inv_cancel]) he
    (by rw [map_mul,map_mul,map_inv,hc.eq,mul_inv_cancel_right])

theorem root_central [Finite K] [Fact p.Prime] [CharP K p] (h : FieldSize K q)
    (hn : 3≤n) (hd : p ∣ q) (hv : lengthSq v=0) (hne : v≠0) (x : PSU K n)
    (hc : ∀ k∈flag v, Commute x (π K n k)) : ∃ a, x=root hv a := by
  obtain ⟨u,hu⟩ := partner hne
  obtain ⟨g,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) x
  obtain ⟨_,t,he⟩ := central_shape h hv hu (g:=g) (fun k hk => lift_comm h hn hd hk (hc k hk))
  exact ⟨Multiplicative.ofAdd t,project_scalar he⟩

#print axioms root_central

end
end HS.AlmostSimple.Hermitian
