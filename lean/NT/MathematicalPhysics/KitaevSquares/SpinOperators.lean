import NT.MathematicalPhysics.KitaevSquares.Profile
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace LocalSquares

open Finset
open scoped InnerProductSpace ENNReal

noncomputable section

abbrev GNS := lp (fun _ : Config => ℂ) 2
abbrev Op := GNS →L[ℂ] GNS

def toggle (D F : Config) : Config := (F\D)∪(D\F)

theorem mem_toggle {D F : Config} {x : Site} :
    x∈toggle D F ↔ (x∈F ∧ x∉D) ∨ (x∈D ∧ x∉F) := by
  simp [toggle]

theorem toggle_twice (D F : Config) : toggle D (toggle D F)=F := by
  ext x; simp only [mem_toggle]; tauto

theorem toggle_empty (D : Config) : toggle D ∅=D := by simp [toggle]

theorem toggle_single_insert {x : Site} {F : Config} (hx : x∉F) :
    toggle {x} F = insert x F := by
  ext z
  simp only [mem_toggle,mem_singleton,mem_insert]
  by_cases he : z=x
  · subst z
    simp [hx]
  · simp [he]

def flipIndex (D : Config) : Config ≃ Config where
  toFun := toggle D
  invFun := toggle D
  left_inv := toggle_twice D
  right_inv := toggle_twice D

private theorem two_real_pos : (0:ℝ)<(2:ℝ≥0∞).toReal := by norm_num

def reindex (e : Config ≃ Config) (v : GNS) : GNS :=
  ⟨fun i=>v (e i), (memℓp_gen_iff two_real_pos).mpr
    (e.summable_iff.mpr ((memℓp_gen_iff two_real_pos).mp (lp.memℓp v)))⟩

@[simp] theorem reindex_apply (e : Config ≃ Config) (v : GNS) (i : Config) :
    reindex e v i=v (e i) := rfl

def spinFlipIso (D : Config) : GNS →ₗᵢ[ℂ] GNS where
  toFun := reindex (flipIndex D)
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' v := by
    have h₁ := lp.norm_rpow_eq_tsum two_real_pos (reindex (flipIndex D) v)
    have h₂ := lp.norm_rpow_eq_tsum two_real_pos v
    rw [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two] at h₁ h₂
    simp only [reindex_apply] at h₁
    rw [(flipIndex D).tsum_eq (fun x=>‖v x‖^2),←h₂] at h₁
    change ‖reindex (flipIndex D) v‖=‖v‖
    nlinarith only [h₁,norm_nonneg v,norm_nonneg (reindex (flipIndex D) v)]

def X (D : Config) : Op := (spinFlipIso D).toContinuousLinearMap

def ket (F : Config) : GNS := lp.single 2 F 1
def vacuum : GNS := ket ∅

theorem norm_ket (F : Config) : ‖ket F‖=1 := by
  unfold ket
  rw [lp.norm_single (by norm_num),norm_one]

theorem X_ket (D F : Config) : X D (ket F)=ket (toggle D F) := by
  apply lp.ext
  funext G
  change ket F (toggle D G)=ket (toggle D F) G
  have he : toggle D G=F ↔ G=toggle D F := by
    constructor
    · intro h
      rw [←h,toggle_twice]
    · intro h
      rw [h,toggle_twice]
  simpa [ket,lp.single_apply,Pi.single_apply,he]

theorem X_vacuum (F : Config) : X F vacuum=ket F := by rw [vacuum,X_ket,toggle_empty]

theorem X_norm (D : Config) (v : GNS) : ‖X D v‖=‖v‖ :=
  (spinFlipIso D).norm_map v

def comm (A B : Op) : Op := A.comp B-B.comp A

theorem comm_apply (A B : Op) (u : GNS) : comm A B u=A (B u)-B (A u) := rfl

def square (A : Op) : Op := A.adjoint.comp A

def fastX (Y : Site → Op) : Prop :=
  ∀ b : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ j x,
    ‖comm (Y j) (X {x})‖≤C/(1+(cheb j x:ℝ))^b

theorem operatorProfile (Y : Site → Op) (hY : ∀ j, Y j vacuum=0) (hX : fastX Y) :
    ∃ A : Profile, ∀ j F, A.amplitude j F=‖Y j (ket F)‖ := by
  obtain ⟨C,hC,hcomm⟩ := hX 8
  refine ⟨⟨fun j F=>‖Y j (ket F)‖,fun _ _=>norm_nonneg _,
    fun j=>by change ‖Y j vacuum‖=0; rw [hY j,norm_zero],C,hC,?_⟩,fun _ _=>rfl⟩
  intro j x F hx
  have ht := (comm (Y j) (X {x})).le_opNorm (ket F)
  rw [comm_apply,X_ket,toggle_single_insert hx,norm_ket,mul_one] at ht
  calc
    _ = |‖Y j (ket (insert x F))‖-‖X {x} (Y j (ket F))‖| := by rw [X_norm]
    _ ≤ _ := (abs_norm_sub_norm_le _ _).trans (ht.trans (hcomm _ _))

def matrixElementC (F : Config) : Op →L[ℂ] ℂ :=
  (innerSL ℂ (ket F)).comp (ContinuousLinearMap.apply ℂ GNS vacuum)

def matrixElement (F : Config) (A : Op) : ℝ := (matrixElementC F A).re

theorem matrixElement_apply (F : Config) (A : Op) :
    matrixElement F A = (inner ℂ (ket F) (A vacuum)).re := rfl

theorem square_flip_energy (Y : Op) (hY : Y vacuum=0) (F : Config) :
    matrixElement F (comm (square Y) (X F))=‖Y (ket F)‖^2 := by
  rw [matrixElement_apply,comm_apply,X_vacuum]
  have hv : square Y vacuum=0 := by
    change Y.adjoint (Y vacuum)=0
    rw [hY,map_zero]
  rw [hv,map_zero,sub_zero]
  exact (Y.apply_norm_sq_eq_inner_adjoint_right (ket F)).symm

#print axioms operatorProfile
#print axioms square_flip_energy

end
end LocalSquares
