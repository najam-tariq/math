module

public import Witness.ProjectiveRankTwoSylowAction
public import Witness.SocleOuter
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.CardEmbedding

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

section Center

variable {K : Type*} [Field K]

theorem pslTwo_center_eq_bot : Subgroup.center (PSL(2,K)) = ⊥ := by
  apply bot_unique
  intro g hg
  have hcomm := Subgroup.mem_center_iff.mp hg
  have hcomm_smul (h : PSL(2,K)) (x : Line K) :
      h • (g • x) = g • (h • x) := by
    rw [← mul_smul,← mul_smul,hcomm h]
  have hfix : g • infinity K = infinity K := by
    apply (fixed_by_projectiveUpperRoot_iff _).mp
    intro h hh
    rw [hcomm_smul,(fixed_by_projectiveUpperRoot_iff _).mpr rfl h hh]
  apply Subgroup.mem_bot.mpr
  apply projectiveSpecialLinearAction_injective
  apply Equiv.ext
  intro x
  obtain ⟨a,ha⟩ := exists_move_infinity x
  rw [map_one]
  change g • x = x
  rw [← ha,← projective_smul,← hcomm_smul,hfix]

theorem pslTwo_inner_card : Nat.card (innerAut (PSL(2,K))) = Nat.card (PSL(2,K)) := by
  have hInj : Function.Injective (MulAut.conj : PSL(2,K) →* MulAut (PSL(2,K))) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    have hg' : (MulAut.conj : PSL(2,K) →* MulAut (PSL(2,K))) g = 1 := hg
    have hz : g ∈ Subgroup.center (PSL(2,K)) := by
      apply Subgroup.mem_center_iff.mpr
      intro h
      have he := congrArg (fun f : MulAut (PSL(2,K)) => f h) hg'
      change g * h * g⁻¹ = h at he
      simpa [mul_assoc] using (congrArg (· * g) he).symm
    rwa [pslTwo_center_eq_bot] at hz
  exact (Nat.card_congr (Equiv.ofInjective (MulAut.conj : PSL(2,K) →* MulAut (PSL(2,K))) hInj)).symm

end Center

section Prime

variable {p : ℕ} [Fact p.Prime]

private abbrev G := PSL(2,ZMod p)
private abbrev X := Line (ZMod p)

private def translation (x : ZMod p) : G (p:=p) :=
  toProjective (ZMod p) (upper x)

private theorem translation_natCast (n : ℕ) :
    translation (p:=p) (n:ZMod p) = translation 1 ^ n := by
  induction n with
  | zero => simp [translation,upper_zero]
  | succ n ih => rw [Nat.cast_succ,translation,upper_add,map_mul,← translation,ih,pow_succ]; rfl

private theorem aut_eq_one_of_fix_three (f : MulAut (G (p:=p)))
    (hInf : automorphismPerm (p:=p) f (infinity _) = infinity (ZMod p))
    (h0 : automorphismPerm (p:=p) f (affine 0) = affine (0:ZMod p))
    (h1 : automorphismPerm (p:=p) f (affine 1) = affine (1:ZMod p)) : f = 1 := by
  let S := projectiveUpperSylow (K:=ZMod p) p
  have hS : f • S = S := by
    apply (characteristicSylow_equiv_line (K:=ZMod p) (p:=p)).injective
    change characteristicSylow_point (f • S) = characteristicSylow_point S
    rw [← automorphismPerm_point,characteristicSylow_point_base,hInf]
  have hmem : translation 1 ∈ S := mem_projectiveUpperRoot.mpr ⟨1,rfl⟩
  have hfm : f (translation 1) ∈ S := hS ▸
    (Subgroup.smul_mem_pointwise_smul _ f S.toSubgroup hmem :
      f (translation 1) ∈ f • S)
  obtain ⟨a,ha⟩ := mem_projectiveUpperRoot.mp hfm
  change translation a = f (translation 1) at ha
  let sm : G (p:=p) → X (p:=p) → X (p:=p) := @SMul.smul _ _ projectiveLineMulAction.toSMul
  have hread (b : ZMod p) : sm (translation b) (affine (0:ZMod p)) = affine b :=
    (projective_smul (upper b) _).trans (by rw [act_upper_affine,add_zero])
  have h : automorphismPerm (p:=p) f (sm (translation 1) (affine 0)) =
      sm (f (translation 1)) (automorphismPerm (p:=p) f (affine 0)) :=
    automorphismPerm_smul f (translation (1:ZMod p)) (affine (0:ZMod p))
  rw [hread 1,h1,h0,← ha,hread a] at h
  have ha1 : a = 1 := (affine_injective h).symm
  have hf1 : f (translation 1) = translation 1 := ha.symm.trans (congrArg translation ha1)
  have ht (b : ZMod p) : f (translation b) = translation b := by
    rw [← ZMod.natCast_zmod_val b,translation_natCast,map_pow,hf1]
  apply automorphismPerm_injective (p:=p)
  rw [automorphismPerm_one]
  apply Equiv.ext
  intro x
  change automorphismPerm (p:=p) f x = x
  rcases line_cases x with rfl | ⟨b,rfl⟩
  · exact hInf
  calc
    _ = automorphismPerm (p:=p) f (sm (translation b) (affine 0)) :=
      congrArg (automorphismPerm (p:=p) f) (hread b).symm
    _ = sm (f (translation b)) (automorphismPerm (p:=p) f (affine 0)) :=
      automorphismPerm_smul f (translation b) (affine 0)
    _ = sm (translation b) (affine 0) := congrArg₂ sm (ht b) h0
    _ = _ := hread b

private def baseTriple : Fin 3 ↪ X (p:=p) where
  toFun := ![infinity _,affine 0,affine 1]
  inj' := by
    have he : affine (0 : ZMod p) ≠ affine 1 := affine_injective.ne zero_ne_one
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [he,Ne.symm he,affine_ne_infinity,Ne.symm (affine_ne_infinity (0:ZMod p)),
        Ne.symm (affine_ne_infinity (1:ZMod p))] at h ⊢

private theorem primeAut_card_le_triples :
    Nat.card (MulAut (G (p:=p))) ≤ Nat.card (Fin 3 ↪ X (p:=p)) := by
  let f (a : MulAut (G (p:=p))) : Fin 3 ↪ X (p:=p) :=
    (baseTriple (p:=p)).trans (automorphismPerm (p:=p) a).toEmbedding
  apply Nat.card_le_card_of_injective f
  intro a b h
  have hh (i : Fin 3) :
      automorphismPerm (p:=p) (a⁻¹*b) (baseTriple i) = baseTriple i := by
    apply (automorphismPerm (p:=p) a).injective
    rw [← Equiv.Perm.mul_apply,← automorphismPerm_mul,mul_inv_cancel_left]
    exact (congrArg (fun t : Fin 3 ↪ X (p:=p) => t i) h).symm
  have ht : a⁻¹*b = 1 := aut_eq_one_of_fix_three _ (hh 0) (hh 1) (hh 2)
  exact inv_mul_eq_one.mp ht

/-- Over the prime field, an automorphism is determined by the images
of three distinct projective points. This gives the usual projective
linear group size as an upper bound without a classification input. -/
theorem pslPrime_aut_card_le :
    Nat.card (MulAut (G (p:=p))) ≤ p * (p^2-1) := by
  classical
  letI : Fintype (X (p:=p)) := Fintype.ofFinite _
  letI : Fintype (Fin 3 ↪ X (p:=p)) := Fintype.ofFinite _
  have h := primeAut_card_le_triples (p:=p)
  rw [Nat.card_eq_fintype_card (α:=Fin 3 ↪ X (p:=p)),Fintype.card_embedding_eq,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,projectiveLine_card,Nat.card_zmod] at h
  have hsub : p+1-2=p-1 := by omega
  have hmul : (p-1)*(p+1) = p^2-1 := by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
    omega
  have he : (p+1).descFactorial 3 = p*(p^2-1) := by
    rw [Nat.descFactorial_succ (p+1) 2,Nat.descFactorial_succ (p+1) 1,Nat.descFactorial_one,
      Nat.add_sub_cancel,hsub,← hmul]
    ac_rfl
  exact h.trans_eq he

/-- The actual outer automorphism group of PSL₂ over the prime field
has order dividing two. -/
theorem pslPrime_outer_card_dvd_two :
    Nat.card (OuterAut (G (p:=p))) ∣ 2 := by
  let Q := G (p:=p)
  have hi := Subgroup.card_eq_card_quotient_mul_card_subgroup (innerAut Q)
  rw [pslTwo_inner_card] at hi
  change _ = Nat.card (OuterAut Q) * Nat.card Q at hi
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2,ZMod p)))
  rw [specialLinearTwo_card,Nat.card_zmod] at hc
  change _ = Nat.card Q * Nat.card (Subgroup.center (SL(2,ZMod p))) at hc
  have h := pslPrime_aut_card_le (p:=p)
  rw [hi,hc,mul_comm (Nat.card Q)] at h
  have hn := Nat.le_of_mul_le_mul_right h (show 0 < Nat.card Q from Nat.card_pos)
  have hle : Nat.card (OuterAut Q) ≤ 2 := hn.trans (by rw [center_specialLinearTwo_card]; split <;> decide)
  letI : Finite (MulAut Q) := Finite.of_injective (fun f : MulAut Q => (f : Q → Q)) DFunLike.coe_injective
  letI : Finite (OuterAut Q) := inferInstanceAs (Finite (MulAut Q ⧸ innerAut Q))
  have hp : 0 < Nat.card (OuterAut Q) := Nat.card_pos
  have he : Nat.card (OuterAut Q) = 1 ∨ Nat.card (OuterAut Q) = 2 := by omega
  change Nat.card (OuterAut Q) ∣ 2
  rcases he with he | he <;> norm_num [he]

#print axioms pslPrime_aut_card_le
#print axioms pslPrime_outer_card_dvd_two

end Prime

end HS.AlmostSimple.RankTwo
