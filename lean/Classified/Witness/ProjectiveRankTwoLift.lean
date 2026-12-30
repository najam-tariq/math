module

public import Witness.ProjectiveRankTwoCoordinates

set_option backward.privateInPublic true

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

variable {K : Type*} [Field K]

private def descend (f : MulAut (SL(2,K))) : MulAut (PSL(2,K)) :=
  QuotientGroup.congr _ _ f ((Subgroup.characteristic_iff_map_eq.mp inferInstance) f)

private theorem descend_apply (f : MulAut (SL(2,K))) (g : SL(2,K)) :
    descend f (toProjective K g) = toProjective K (f g) :=
  QuotientGroup.congr_mk' _ _ _ _ g

private def ringMapSL (e : K ≃+* K) : MulAut (SL(2,K)) where
  toFun := SpecialLinearGroup.map e.toRingHom
  invFun := SpecialLinearGroup.map e.symm.toRingHom
  left_inv g := Subtype.ext (by
    ext i j
    exact e.symm_apply_apply (g.val i j))
  right_inv g := Subtype.ext (by
    ext i j
    exact e.apply_symm_apply (g.val i j))
  map_mul' := map_mul (SpecialLinearGroup.map e.toRingHom)

def ringLift (e : K ≃+* K) : MulAut (PSL(2,K)) := descend (ringMapSL e)

theorem ringLift_translation (e : K ≃+* K) (x : K) :
    ringLift e (toProjective K (upper x)) = toProjective K (upper (e x)) := by
  rw [ringLift,descend_apply]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringMapSL,SpecialLinearGroup.map,upper]

theorem ringLift_swap (e : K ≃+* K) :
    ringLift e (toProjective K (swapLines (-1))) = toProjective K (swapLines (-1)) := by
  rw [ringLift,descend_apply]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringMapSL,SpecialLinearGroup.map,swapLines]

private def scaleMatrix (a : Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  !![(a:K),0;0,1]

private theorem scaleMatrix_inv_mul (a : Kˣ) : scaleMatrix a⁻¹ * scaleMatrix a = 1 := by
  simp [scaleMatrix,Matrix.one_fin_two]

private theorem scaleMatrix_mul_inv (a : Kˣ) : scaleMatrix a * scaleMatrix a⁻¹ = 1 := by
  simpa using scaleMatrix_inv_mul a⁻¹

private def scaleSL (a : Kˣ) (g : SL(2,K)) : SL(2,K) :=
  ⟨scaleMatrix a * g.val * scaleMatrix a⁻¹,by
    rw [Matrix.det_mul,Matrix.det_mul,g.prop]
    simp [scaleMatrix]⟩

private theorem scaleSL_inverse (a : Kˣ) (g : SL(2,K)) : scaleSL a⁻¹ (scaleSL a g) = g := by
  apply Subtype.ext
  change scaleMatrix a⁻¹ * (scaleMatrix a * g.val * scaleMatrix a⁻¹) *
    scaleMatrix (a⁻¹)⁻¹ = _
  rw [inv_inv]
  calc
    _ = (scaleMatrix a⁻¹*scaleMatrix a) * g.val * (scaleMatrix a⁻¹*scaleMatrix a) := by
      simp only [mul_assoc]
    _ = _ := by rw [scaleMatrix_inv_mul,one_mul,mul_one]

private def scaleSLAut (a : Kˣ) : MulAut (SL(2,K)) where
  toFun := scaleSL a
  invFun := scaleSL a⁻¹
  left_inv := scaleSL_inverse a
  right_inv g := by simpa using scaleSL_inverse a⁻¹ g
  map_mul' x y := by
    apply Subtype.ext
    change scaleMatrix a * (x.val*y.val) * scaleMatrix a⁻¹ =
      (scaleMatrix a*x.val*scaleMatrix a⁻¹) * (scaleMatrix a*y.val*scaleMatrix a⁻¹)
    calc
      _ = scaleMatrix a * x.val * (scaleMatrix a⁻¹ * scaleMatrix a) * y.val * scaleMatrix a⁻¹ := by
        rw [scaleMatrix_inv_mul,mul_one,mul_assoc (scaleMatrix a) x.val y.val]
      _ = _ := by simp only [mul_assoc]

/-- Conjugation by the invertible matrix with diagonal entries a and
one descends to an automorphism of the literal projective quotient. -/
def scaleLift (a : Kˣ) : MulAut (PSL(2,K)) := descend (scaleSLAut a)

theorem scaleLift_translation (a : Kˣ) (x : K) :
    scaleLift a (toProjective K (upper x)) = toProjective K (upper ((a:K)*x)) := by
  rw [scaleLift,descend_apply]
  congr 1
  apply Subtype.ext
  change (scaleSL a (upper x)).val = _
  simp [scaleSL,scaleMatrix,upper]

theorem scaleLift_swap (a : Kˣ) :
    scaleLift a (toProjective K (swapLines (-1))) = toProjective K (swapLines (-a)) := by
  rw [scaleLift,descend_apply]
  congr 1
  apply Subtype.ext
  change (scaleSL a (swapLines (-1))).val = _
  simp [scaleSL,scaleMatrix,swapLines]

section FiniteField

variable [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem pointPerm_of_translation_and_swap (f : MulAut (PSL(2,K))) (e : K ≃ K)
    (hU : ∀ x, f (toProjective K (upper x)) = toProjective K (upper (e x)))
    {a : Kˣ}
    (hW : f (toProjective K (swapLines (-1))) = toProjective K (swapLines a)) :
    automorphismPerm (p:=p) f (infinity K) = infinity K ∧
      ∀ x, automorphismPerm (p:=p) f (affine x) = affine (e x) := by
  let S := projectiveUpperSylow (K:=K) p
  have hS : f • S = S := by
    apply Sylow.ext
    change (projectiveUpperRoot K).map f.toMonoidHom = projectiveUpperRoot K
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,rfl⟩ := mem_projectiveUpperRoot.mp hu
      exact mem_projectiveUpperRoot.mpr ⟨e x,(hU x).symm⟩
    · intro hg
      obtain ⟨x,rfl⟩ := mem_projectiveUpperRoot.mp hg
      exact ⟨toProjective K (upper (e.symm x)),mem_projectiveUpperRoot.mpr ⟨_,rfl⟩,
        by change f (toProjective K (upper (e.symm x))) = _; rw [hU,e.apply_symm_apply]⟩
  have hI : automorphismPerm (p:=p) f (infinity K) = infinity K := by
    rw [← characteristicSylow_point_base (p:=p),automorphismPerm_point]
    change characteristicSylow_point (f • S) = characteristicSylow_point S
    rw [hS]
  have h0 : automorphismPerm (p:=p) f (affine (0:K)) = affine 0 := by
    have h := automorphismPerm_smul f (toProjective K (swapLines (-1))) (infinity K)
    rwa [projective_smul,act_swap_infinity,hW,hI,projective_smul,act_any_swap_infinity] at h
  exact ⟨hI,fun x => by
    have h := automorphismPerm_smul f (toProjective K (upper x)) (affine (0:K))
    rwa [projective_smul,act_upper_affine,add_zero,hU,h0,projective_smul,act_upper_affine,add_zero] at h⟩

theorem pointPerm_ringLift (e : K ≃+* K) :
    automorphismPerm (p:=p) (ringLift e) (infinity K) = infinity K ∧
      ∀ x, automorphismPerm (p:=p) (ringLift e) (affine x) = affine (e x) :=
  pointPerm_of_translation_and_swap (ringLift e) e.toEquiv
    (ringLift_translation e) (ringLift_swap e)

theorem pointPerm_scaleLift (a : Kˣ) :
    automorphismPerm (p:=p) (scaleLift a) (infinity K) = infinity K ∧
      ∀ x, automorphismPerm (p:=p) (scaleLift a) (affine x) = affine ((a:K)*x) :=
  pointPerm_of_translation_and_swap (scaleLift a) (Equiv.mulLeft₀ (a:K) a.ne_zero)
    (scaleLift_translation a) (scaleLift_swap a)

theorem pointPerm_inner (g : PSL(2,K)) (x : Line K) :
    automorphismPerm (p:=p) (MulAut.conj g) x = g • x := by
  obtain ⟨S,rfl⟩ := (characteristicSylow_equiv_line (K:=K) (p:=p)).surjective x
  change automorphismPerm (p:=p) (MulAut.conj g) (characteristicSylow_point S) =
    g • characteristicSylow_point S
  rw [automorphismPerm_point,← Sylow.smul_def,characteristicSylow_point_smul]

end FiniteField

#print axioms pointPerm_ringLift
#print axioms pointPerm_scaleLift

end HS.AlmostSimple.RankTwo
