import NT.MathematicalPhysics.KitaevSquares.Resolvent
import NT.MathematicalPhysics.KitaevSquares.Reset

namespace LocalSquares

open Finset
open scoped InnerProductSpace

noncomputable section

def resetWeight (B A F : Config) : ℂ := if F∩B=A then 1 else 0

theorem norm_resetWeight (B A F : Config) : ‖resetWeight B A F‖≤1 := by
  unfold resetWeight; split <;> simp

def resetKraus (B A : Config) : Op :=
  (X A).comp (diagonalOp (resetWeight B A) 1 zero_le_one (norm_resetWeight B A))

theorem resetKraus_ket (B A F : Config) :
    resetKraus B A (ket F)=if F∩B=A then ket (F\B) else 0 := by
  have hmul :
      diagonalOp (resetWeight B A) 1 zero_le_one (norm_resetWeight B A) (ket F)=
        resetWeight B A F • ket F := by
    apply lp.ext
    funext G
    change resetWeight B A G * ket F G = resetWeight B A F * ket F G
    rw [ket_apply]; split <;> simp_all
  rw [resetKraus,ContinuousLinearMap.comp_apply,hmul]
  by_cases h : F∩B=A
  · rw [resetWeight,if_pos h,if_pos h,one_smul,X_ket]
    have he : toggle A F = F\B := by
      rw [←h]
      ext x
      simp only [mem_toggle,mem_inter,mem_sdiff]
      tauto
    rw [he]
  · rw [resetWeight,if_neg h,if_neg h,zero_smul,map_zero]

theorem inner_kets {F G : Config} : inner ℂ (ket F) (ket G)=if F=G then 1 else 0 := by
  rw [inner_ket,ket_apply]

def resetCost (B A F : Config) : ℝ :=
  if F∩B=A then energy (F\B)-energy F else 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Each Kraus branch is diagonal in the local spin basis after composition
with the energy commutator. The graph formulation also works for the
unbounded diagonal generator, since the finite basis vectors are in it. -/
theorem reset_kraus_matrix (B A F G : Config) (u : GNS)
    (h : HGraph (resetKraus B A (ket F)) u) :
    inner ℂ (resetKraus B A (ket G))
      (u-resetKraus B A ((energy F:ℂ) • ket F)) =
      if F=G then (resetCost B A F:ℂ) else 0 := by
  rw [map_smul,resetKraus_ket B A G,resetKraus_ket B A F]
  rw [resetKraus_ket B A F] at h
  by_cases hF : F∩B=A
  · rw [if_pos hF] at h ⊢
    have hu : u=(energy (F\B):ℂ) • ket (F\B) := by
      apply lp.ext
      exact funext (fun W=>(h W).trans ((graph_ket (F\B)) W).symm)
    rw [hu,←sub_smul]
    by_cases hG : G∩B=A
    · rw [if_pos hG,inner_smul_right,inner_kets]
      have he : G\B=F\B ↔ F=G := by
        constructor
        · intro hD
          have hi : F∩B=G∩B := hF.trans hG.symm
          apply Finset.ext
          intro x
          have h₁ := Iff.of_eq (congrArg (fun S : Config=>x∈S) hD)
          have h₂ := Iff.of_eq (congrArg (fun S : Config=>x∈S) hi)
          simp only [mem_sdiff] at h₁
          simp only [mem_inter] at h₂
          tauto
        · rintro rfl; rfl
      by_cases hf : F=G
      · rw [if_pos (he.mpr hf),if_pos hf,mul_one,resetCost,if_pos hF,Complex.ofReal_sub]
      · rw [if_neg (fun hl=>hf (he.mp hl)),if_neg hf,mul_zero]
    · have hn : F≠G := by
        intro he
        subst G
        exact hG hF
      rw [if_neg hG,inner_zero_left,if_neg hn]
  · rw [if_neg hF] at h ⊢
    have hu : u=0 := by
      apply lp.ext
      funext W
      simpa only [lp.coeFn_zero,Pi.zero_apply,mul_zero] using h W
    simp [hu,resetCost,hF]

/-- The algebraic local-ground-state test applied to the individual
finite reset Kraus operators. The diagonal entry of each branch
computed by reset_kraus_matrix is the only one that contributes. -/
def KrausStable (S : LocalDensities) : Prop :=
  ∀ B, ((∃ k, B=cageSet k) ∨ ∃ x, ¬OnCage x ∧ B={x}) →
    ∃ D : Config, B⊆D ∧ ∀ A∈B.powerset,
      0≤∑ F∈D.powerset, (S.entry D F F).re*resetCost B A F

theorem kraus_implies_reset (S : LocalDensities) (hS : KrausStable S) : ResetStable S := by
  classical
  intro B hB
  obtain ⟨D,hD,hA⟩ := hS B hB
  have hs : 0≤∑ A∈B.powerset, ∑ F∈D.powerset, (S.entry D F F).re*resetCost B A F :=
    sum_nonneg hA
  rw [Finset.sum_comm] at hs
  have hsum (F : Config) : (∑ A∈B.powerset, resetCost B A F) = energy (F\B)-energy F := by
    have hmem : F∩B∈B.powerset := mem_powerset.mpr inter_subset_right
    rw [sum_eq_single_of_mem (F∩B) hmem]
    · simp [resetCost]
    · intro A _ he; simp [resetCost,Ne.symm he]
  simp_rw [←mul_sum,hsum] at hs
  refine ⟨D,hD,?_⟩
  have hh : (∑ F∈D.powerset, (S.entry D F F).re*(energy F-energy (F\B))) =
    -(∑ F∈D.powerset, (S.entry D F F).re*(energy (F\B)-energy F)) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl (fun F _=>by ring)
  exact hh ▸ neg_nonpos.mpr hs

theorem kraus_unique_product (S : LocalDensities) (hS : KrausStable S)
    {D F G : Config} (hF : F⊆D) (hG : G⊆D) :
    S.entry D F G=if F=∅ ∧ G=∅ then 1 else 0 :=
  reset_unique_product S (kraus_implies_reset S hS) hF hG

#print axioms reset_kraus_matrix
#print axioms kraus_unique_product
end
end LocalSquares
