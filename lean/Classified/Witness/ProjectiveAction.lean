module

public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Basic

@[expose] public section

open Equiv Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace HS.AlmostSimple

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An actual linear automorphism acts on projective points. -/
def projectivePerm (e : V ≃ₗ[K] V) : Perm (ℙ K V) where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, e.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, e.apply_symm_apply]

theorem projectivePerm_mk (e : V ≃ₗ[K] V) (v : V) (hv : v≠0) :
    projectivePerm e (Projectivization.mk K v hv) =
      Projectivization.mk K (e v) (e.map_ne_zero_iff.mpr hv) := rfl

def projectivePermHom : (V ≃ₗ[K] V) →* Perm (ℙ K V) where
  toFun := projectivePerm
  map_one' := by
    ext p
    induction p using Projectivization.ind with
    | h v hv => rfl
  map_mul' f g := by
    ext p
    induction p using Projectivization.ind with
    | h v hv => rfl

end

section

variable {K n : Type*} [Field K] [DecidableEq n] [Fintype n]

def specialLinearProjective : (Matrix.SpecialLinearGroup n K) →* Perm (ℙ K (n → K)) :=
  projectivePermHom.comp SpecialLinearGroup.toLin'

theorem toLin_scalar (a : K) :
    Matrix.toLin' (Matrix.scalar n a) = a • (1 : Module.End K (n → K)) := by
  ext v i
  simp [Matrix.scalar_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

/-- The only special linear transformations fixing every projective point
are the scalar matrices, i.e. the actual center. -/
theorem specialLinearProjective_ker :
    (specialLinearProjective (K:=K) (n:=n)).ker = Subgroup.center ((Matrix.SpecialLinearGroup n K)) := by
  ext g
  change specialLinearProjective g = 1 ↔ g ∈ Subgroup.center ((Matrix.SpecialLinearGroup n K))
  rw [SpecialLinearGroup.mem_center_iff]
  let e := (SpecialLinearGroup.toLin' g)
  constructor
  · intro hg
    have h (v : n → K) : ¬ LinearIndependent K ![v,e v] := by
      intro hv
      have htest := linearIndependent_fin2.mp hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htest
      have hv0 : v ≠ 0 := fun h => htest.1 (by simp [h])
      have hpoint := congrArg (fun p : Perm (ℙ K (n → K)) =>
        p (Projectivization.mk K v hv0)) hg
      change projectivePerm e (Projectivization.mk K v hv0) =
        Projectivization.mk K v hv0 at hpoint
      rw [projectivePerm_mk] at hpoint
      obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hpoint
      apply htest.2 (↑(a⁻¹):K)
      simp only [← Units.smul_def, ← ha, inv_smul_smul]
    obtain ⟨a,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
    have hmat : (↑g : Matrix n n K) = Matrix.scalar n a := by
      apply Matrix.toLin'.injective
      rw [← SpecialLinearGroup.toLin'_to_linearMap, toLin_scalar]
      exact ha
    have hd := g.prop
    rw [hmat, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const] at hd
    exact ⟨a,hd,hmat.symm⟩
  · rintro ⟨a,_,ha⟩
    have ht : e.toLinearMap = a • (1 : Module.End K (n → K)) := by
      change (↑(SpecialLinearGroup.toLin' g) : Module.End K (n → K)) = _
      rw [SpecialLinearGroup.toLin'_to_linearMap, ← ha, toLin_scalar]
    ext p
    induction p using Projectivization.ind with
    | h v hv =>
      change projectivePerm e (Projectivization.mk K v hv) = Projectivization.mk K v hv
      rw [projectivePerm_mk]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨a,by simpa using (congrArg (fun f : Module.End K (n → K) => f v) ht).symm⟩

def projectiveSpecialLinearAction : (Matrix.ProjectiveSpecialLinearGroup n K) →* Perm (ℙ K (n → K)) :=
  QuotientGroup.lift _ specialLinearProjective (specialLinearProjective_ker (K:=K) (n:=n) ▸ le_rfl)

theorem projectiveSpecialLinearAction_injective :
    Function.Injective (projectiveSpecialLinearAction (K:=K) (n:=n)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  unfold projectiveSpecialLinearAction
  rw [QuotientGroup.ker_lift, specialLinearProjective_ker, QuotientGroup.map_mk'_self]

end

#print axioms specialLinearProjective_ker
#print axioms projectiveSpecialLinearAction_injective

end HS.AlmostSimple
