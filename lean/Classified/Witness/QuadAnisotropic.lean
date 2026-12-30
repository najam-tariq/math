module

public import Witness.QuadOrder
public import Mathlib.Algebra.CharP.Two

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem reflect_apply (hv : Q v≠0) (x : E) :
    (reflect Q hv).val x=x-((Q v)⁻¹*polar Q v x) • v := rfl

theorem diff_val (he : Q v=Q w) : Q (v-w)=polar Q (v-w) v := by
  rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,polar_neg_right,
    polar_add_left,polar_neg_left,polar_self,two_smul,polar_comm Q w,he]

theorem reflect_diff (h : Q.Anisotropic) (he : Q v=Q w) (hn : v≠w) :
    (reflect Q (show Q (v-w)≠0 from fun e => hn (sub_eq_zero.mp (h _ e)))).val v=w := by
  rw [reflect_apply,←diff_val Q he,inv_mul_cancel₀ (show Q (v-w)≠0 from
    fun e => hn (sub_eq_zero.mp (h _ e))),one_smul,sub_sub_cancel]

theorem reflect_scale (a : K) (ha : a≠0) (hv : Q v≠0) (hs : Q (a • v)≠0) :
    reflect Q hs=reflect Q hv := by
  apply ortho_ext Q
  intro x
  rw [reflect_apply,reflect_apply,Q.map_smul,polar_smul_left,smul_eq_mul,smul_eq_mul,smul_smul]
  congr 2
  field_simp

theorem no_radical [Finite K] [Finite E] (h : Q.Anisotropic) (hs : Nat.card E=Nat.card K^2)
    (hv : v≠0) : ∃ z, polar Q v z≠0 := by
  by_contra! he
  have hn : Q v≠0 := fun e => hv (h v e)
  have h2 : (2:K)=0 := by
    have hh := he v
    rw [polar_self,two_smul,←two_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right hn
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  have hall : Function.Surjective (fun a : K => a • v) := by
    intro y
    obtain ⟨a,ha⟩ := ((Nat.bijective_iff_injective_and_card (fun x : K => x^2)).mpr
      ⟨CharTwo.sq_injective,rfl⟩).2 (-Q y/Q v)
    try dsimp only at ha
    refine ⟨a,sub_eq_zero.mp ?_⟩
    apply h
    rw [sub_eq_add_neg,QuadraticMap.map_add Q,Q.map_neg,Q.map_smul,polar_smul_left,
      he,smul_zero,add_zero,smul_eq_mul,←pow_two,ha,div_mul_cancel₀ _ hn,neg_add_cancel]
  have hh := Nat.card_le_card_of_surjective _ hall
  have hk : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  nlinarith

#print axioms no_radical

end
end HS.AlmostSimple.Quadratic
