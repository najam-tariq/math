import NT.GeometryAndTopology.LengthContinuation.MatrixPath
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups

abbrev PLC := PSL(2, ℂ)

noncomputable section

def project : SLC →* PLC := QuotientGroup.mk' (Subgroup.center SLC)

theorem minusIdentity_central : minusIdentity ∈ Subgroup.center SLC := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  simp [minusIdentity]

theorem project_minusIdentity : project minusIdentity=1 := by
  exact (QuotientGroup.eq_one_iff _).mpr minusIdentity_central

theorem project_square_of_trace_zero (B : SLC) (h : trace B.val=0) :
    (project B)^2=1 := by
  rw [←map_pow,trace_zero_square B h,project_minusIdentity]

theorem noncentral_of_offdiag (B : SLC) {a : ℂ} (ha : a≠0)
    (hda : a≠a⁻¹) (hB : B.val 0 1≠0) :
    B ∉ Subgroup.center SLC := by
  rw [Subgroup.mem_center_iff]
  intro h
  have hm := congrArg (fun M : SLC => M.val 0 1) (h (diag a ha))
  simp [diag,Matrix.mul_apply,Fin.sum_univ_two] at hm
  have h' := mul_right_cancel₀ hB (hm.trans (mul_comm ..))
  exact hda h'

theorem project_not_one (B : SLC) {a : ℂ} (ha : a≠0) (hda : a≠a⁻¹)
    (hB : B.val 0 1≠0) : project B≠1 := by
  intro h
  exact noncentral_of_offdiag B ha hda hB ((QuotientGroup.eq_one_iff _).mp h)

def representation (A B : SLC) : FreeGroup Bool →* PLC :=
  FreeGroup.lift (fun c : Bool => if c then project B else project A)

theorem third_word_ne_one : (FreeGroup.of true)^2 ≠ (1:FreeGroup Bool) := by
  intro h
  let φ : FreeGroup Bool →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd (1:ℤ))
  have he := congrArg (fun x => Multiplicative.toAdd (φ x)) h
  simp [φ] at he

theorem endpoint_nonfaithful (A B : SLC) (h : trace B.val=0) :
    ¬ Function.Injective (representation A B) := by
  intro hin
  have hb : representation A B ((FreeGroup.of true)^2)=1 := by
    rw [map_pow]
    simpa [representation] using project_square_of_trace_zero B h
  exact third_word_ne_one (hin (hb.trans (map_one _).symm))

theorem twisted_irreducible {a p q r s t : ℂ} (ha : a≠0) (ht : t≠0)
    (hdet : p*s-q*r=1) (hda : a≠a⁻¹) (hq : q≠0) (hr : r≠0)
    (v : Fin 2 → ℂ) (c d : ℂ)
    (hA : (diag a ha).val.mulVec v=c • v)
    (hB : (twist (initialB p q r s hdet) t ht).val.mulVec v=d • v) :
    v=0 := by
  have hA₀ := congrFun hA 0
  have hA₁ := congrFun hA 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, diag] at hA₀ hA₁
  have hB₀ := congrFun hB 0
  have hB₁ := congrFun hB 1
  rw [twist_entries] at hB₀ hB₁
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,rawTwist] at hB₀ hB₁
  by_cases h0 : v 0=0
  · have h1 : v 1=0 := by
      rw [h0,mul_zero,mul_zero,zero_add] at hB₀
      exact (mul_eq_zero.mp hB₀).resolve_left (mul_ne_zero hq (inv_ne_zero ht))
    funext i
    fin_cases i <;> simp [h0,h1]
  · have h1 : v 1=0 := by
      by_contra hn
      have hca := hA₀.resolve_right h0
      have hci := hA₁.resolve_right hn
      exact hda (hca.trans hci.symm)
    rw [h1,mul_zero,mul_zero,add_zero] at hB₁
    exact (h0 ((mul_eq_zero.mp hB₁).resolve_left (mul_ne_zero hr ht))).elim

#print axioms endpoint_nonfaithful
#print axioms twisted_irreducible

end
end FGLength
