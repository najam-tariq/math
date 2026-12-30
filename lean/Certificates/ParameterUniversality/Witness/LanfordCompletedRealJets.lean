import Witness.LanfordRealJetCompactness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Compact

namespace FeigenbaumTangency
open Set Filter Function
open scoped NNReal Topology
noncomputable section

/-- The old normalized smooth variation directions, prior
to putting any jet norm on them. -/
def oldSmoothEvenDirections : Submodule ℝ (ℝ→ℝ) where
  carrier := {h | ContDiff ℝ shapeSmoothOrder h ∧ Function.Even h ∧ h 0=0}
  zero_mem' := ⟨contDiff_const,fun _ => rfl,rfl⟩
  add_mem' := by
    intro h g hh hg
    refine ⟨hh.1.add hg.1,?_,?_⟩
    · intro x
      change h (-x)+g (-x)=h x+g x
      rw [hh.2.1,hg.2.1]
    · change h 0+g 0=0
      rw [hh.2.2,hg.2.2,add_zero]
  smul_mem' := by
    intro c h hh
    refine ⟨hh.1.const_smul c,?_,?_⟩
    · intro x
      change c*h (-x)=c*h x
      rw [hh.2.1]
    · change c*h 0=0
      rw [hh.2.2,mul_zero]

abbrev OldRealFullJets (n : ℕ) := Fin (n+1) → BoundedContinuousFunction OldRealInterval ℝ

local instance : CompactSpace OldRealInterval := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The actual values of the old real derivatives, in the
product of uniform function spaces. -/
def oldRealFullJet (n : ℕ) (f : ℝ→ℝ) (hf : ContDiff ℝ shapeSmoothOrder f) :
    OldRealFullJets n := fun j => BoundedContinuousFunction.mkOfCompact
  ⟨fun x => iteratedDeriv j.val f (x:ℝ),
    (hf.continuous_iteratedDeriv j.val (WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val⟩

@[simp] theorem oldRealFullJet_apply (n : ℕ) (f : ℝ→ℝ) (hf : ContDiff ℝ shapeSmoothOrder f)
    (j : Fin (n+1)) (x : OldRealInterval) :
    oldRealFullJet n f hf j x=iteratedDeriv j.val f x := rfl

theorem oldRealFullJet_norm_iff (n : ℕ) (f : ℝ→ℝ) (hf : ContDiff ℝ shapeSmoothOrder f)
    {B : ℝ} (hB : 0≤B) :
    ‖oldRealFullJet n f hf‖≤B ↔ FiniteJetBound n f (Icc (-1:ℝ) 1) B := by
  constructor
  · intro hb j hj x hx
    let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm
      (f:=oldRealFullJet n f hf i) (⟨x,hx⟩:OldRealInterval)).trans ((norm_le_pi_norm _ i).trans hb)
    simpa only [oldRealFullJet_apply,i,Real.norm_eq_abs] using h
  · intro hb
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (BoundedContinuousFunction.norm_le hB).mpr
    intro x
    simpa only [oldRealFullJet_apply,Real.norm_eq_abs] using hb i (Nat.le_of_lt_succ i.isLt) x x.2

def oldRealFullJetLinear (n : ℕ) : oldSmoothEvenDirections →ₗ[ℝ] OldRealFullJets n where
  toFun f := oldRealFullJet n f.val f.property.1
  map_add' := by
    intro f g
    funext i
    ext x
    change iteratedDeriv i.val (f.val+g.val) x=iteratedDeriv i.val f.val x+iteratedDeriv i.val g.val x
    have h : (i.val:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    exact iteratedDeriv_add (f.property.1.of_le h).contDiffAt (g.property.1.of_le h).contDiffAt
  map_smul' := by
    intro c f
    funext i
    ext x
    change iteratedDeriv i.val (fun y => c*f.val y) x=c*iteratedDeriv i.val f.val x
    exact iteratedDeriv_const_mul_field c f.val

abbrev completedOldRealJetSubmodule (n : ℕ) : Submodule ℝ (OldRealFullJets n) :=
  (LinearMap.range (oldRealFullJetLinear n)).topologicalClosure

/-- The complete space obtained by closing the normalized
smooth directions in the literal old-interval jet norm. -/
abbrev CompletedOldRealJets (n : ℕ) := ↥(completedOldRealJetSubmodule n)

instance completedOldRealJets_normedSpace (n : ℕ) : NormedSpace ℝ (CompletedOldRealJets n) :=
  Submodule.normedSpace (𝕜:=ℝ) (completedOldRealJetSubmodule n)

instance completedOldRealJets_uniformAddGroup (n : ℕ) : IsUniformAddGroup (CompletedOldRealJets n) :=
  (completedOldRealJetSubmodule n).toAddSubgroup.isUniformAddGroup

instance completedOldRealJets_completeSpace (n : ℕ) : CompleteSpace (CompletedOldRealJets n) :=
  (LinearMap.range (oldRealFullJetLinear n)).isClosed_topologicalClosure.completeSpace_coe

def oldRealJetDense (n : ℕ) : oldSmoothEvenDirections →ₗ[ℝ] CompletedOldRealJets n :=
  (oldRealFullJetLinear n).codRestrict (completedOldRealJetSubmodule n)
    (fun f => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f))

@[simp] theorem oldRealJetDense_coe (n : ℕ) (f : oldSmoothEvenDirections) :
    ((oldRealJetDense n f):OldRealFullJets n)=oldRealFullJet n f.val f.property.1 := rfl

theorem oldRealJetDense_denseRange (n : ℕ) : DenseRange (oldRealJetDense n) := by
  intro x
  have hx : (x:OldRealFullJets n) ∈ closure (Set.range (oldRealFullJetLinear n)) := x.property
  have he : Subtype.val '' Set.range (oldRealJetDense n) = Set.range (oldRealFullJetLinear n) := by
    rw [←Set.range_comp]
    rfl
  apply closure_subtype.mpr
  rwa [he]

def normalizedRealTangentOnDirections {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F) (hF0 : F 0=1) (hF1 : F 1≠0) :
    oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections :=
  ((normalizedRealReturnTangent F).comp oldSmoothEvenDirections.subtype).codRestrict _ (by
    intro f
    exact ⟨normalizedRealReturnTangent_smooth hF f.property.1,
      normalizedRealReturnTangent_even hEven f.property.2.1,
      normalizedRealReturnTangent_at_zero hF1 hF0 f.property.2.2⟩)

/-- The real tangent is bounded in the induced old-jet
norm and therefore has a unique continuous linear extension. -/
theorem normalizedRealTangent_oldJet_bound {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F) (hF0 : F 0=1) (hF1 : F 1≠0)
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)) (n : ℕ) :
    ∃ C≥1, ∀ f : oldSmoothEvenDirections,
      ‖oldRealJetDense n (normalizedRealTangentOnDirections hF hEven hF0 hF1 f)‖≤
        C*‖oldRealJetDense n f‖ := by
  obtain ⟨C,hC,hB⟩ := normalizedRealReturnTangent_jetBound F hF hU hV n
  refine ⟨C,hC,fun f => ?_⟩
  let E := ‖oldRealJetDense n f‖
  have hE : FiniteJetBound n f.val (Icc (-1:ℝ) 1) E :=
    (oldRealFullJet_norm_iff n f.val f.property.1 (norm_nonneg _)).mp le_rfl
  have h := hB f.val f.property.1 E (norm_nonneg _) hE
  let g := normalizedRealTangentOnDirections hF hEven hF0 hF1 f
  change ‖oldRealFullJet n g.val g.property.1‖≤C*E
  exact (oldRealFullJet_norm_iff n g.val g.property.1
    (mul_nonneg (by linarith only [hC]) (norm_nonneg _))).mpr h

private def oldJetCoordinateModel (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ) (j : Fin (n+1)) : oldSmoothEvenDirections →ₗ[ℝ] BoundedContinuousFunction OldRealInterval ℝ :=
  (LinearMap.proj j : OldRealFullJets n →ₗ[ℝ] _).comp
    ((oldRealFullJetLinear n).comp L)

private def oldJetExtendCoordinate (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ) (j : Fin (n+1)) : CompletedOldRealJets n →L[ℝ] BoundedContinuousFunction OldRealInterval ℝ :=
  LinearMap.extendOfNorm (σ₁₂:=RingHom.id ℝ) (E:=↥oldSmoothEvenDirections)
    (Eₗ:=CompletedOldRealJets n) (F:=BoundedContinuousFunction OldRealInterval ℝ)
    (oldJetCoordinateModel L n j) (oldRealJetDense n)

private def oldJetExtendAmbient (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ) : CompletedOldRealJets n →L[ℝ] OldRealFullJets n :=
  ContinuousLinearMap.pi (oldJetExtendCoordinate L n)

private theorem oldJetCoordinateModel_bounded (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ)
    (hL : ∃ C : ℝ, ∀ f : oldSmoothEvenDirections, ‖oldRealJetDense n (L f)‖≤C*‖oldRealJetDense n f‖)
    (j : Fin (n+1)) :
    ∃ C : ℝ, ∀ f : oldSmoothEvenDirections,
      ‖oldJetCoordinateModel L n j f‖ ≤ C*‖oldRealJetDense n f‖ := by
  obtain ⟨C,hC⟩ := hL
  refine ⟨C,fun f => ?_⟩
  let z : CompletedOldRealJets n :=
    oldRealJetDense n (L f)
  have hz : ‖(z.val : OldRealFullJets n) j‖≤‖z.val‖ := norm_le_pi_norm z.val j
  exact hz.trans (hC f)

set_option backward.isDefEq.respectTransparency false in
private theorem oldJetExtendCoordinate_dense (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ)
    (hL : ∃ C : ℝ, ∀ f : oldSmoothEvenDirections, ‖oldRealJetDense n (L f)‖≤C*‖oldRealJetDense n f‖)
    (j : Fin (n+1)) (f : oldSmoothEvenDirections) :
    oldJetExtendCoordinate L n j (oldRealJetDense n f)=
      oldJetCoordinateModel L n j f := by
  have hb := oldJetCoordinateModel_bounded L n hL j
  unfold oldJetExtendCoordinate
  exact @LinearMap.extendOfNorm_eq ℝ ℝ ↥oldSmoothEvenDirections
    (CompletedOldRealJets n) (BoundedContinuousFunction OldRealInterval ℝ)
    inferInstance inferInstance (RingHom.id ℝ)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (oldJetCoordinateModel L n j) (oldRealJetDense n)
    (oldRealJetDense_denseRange n) hb f

private theorem oldJetExtendAmbient_dense (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ)
    (hL : ∃ C : ℝ, ∀ f : oldSmoothEvenDirections, ‖oldRealJetDense n (L f)‖≤C*‖oldRealJetDense n f‖)
    (f : oldSmoothEvenDirections) :
    oldJetExtendAmbient L n (oldRealJetDense n f) =
      oldRealFullJetLinear n (L f) := by
  funext j
  exact oldJetExtendCoordinate_dense L n hL j f

def extendOldRealJetLinear (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ)
    (hL : ∃ C : ℝ, ∀ f : oldSmoothEvenDirections, ‖oldRealJetDense n (L f)‖≤C*‖oldRealJetDense n f‖) : CompletedOldRealJets n →L[ℝ] CompletedOldRealJets n :=
  (oldJetExtendAmbient L n).codRestrict
    (completedOldRealJetSubmodule n) (by
      intro z
      refine (oldRealJetDense_denseRange n).induction_on
        (p := fun x => oldJetExtendAmbient L n x ∈ completedOldRealJetSubmodule n)
          z ?_ ?_
      · exact ((LinearMap.range (oldRealFullJetLinear n)).isClosed_topologicalClosure.preimage
          (oldJetExtendAmbient L n).continuous)
      · intro f
        rw [oldJetExtendAmbient_dense L n hL]
        exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))

theorem extendOldRealJetLinear_apply_jet (L : oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
    (n : ℕ)
    (hL : ∃ C : ℝ, ∀ f : oldSmoothEvenDirections, ‖oldRealJetDense n (L f)‖≤C*‖oldRealJetDense n f‖)
    (f : oldSmoothEvenDirections) :
    extendOldRealJetLinear L n hL (oldRealJetDense n f)=
      oldRealJetDense n (L f) := by
  apply Subtype.ext
  exact oldJetExtendAmbient_dense L n hL f

def completedNormalizedRealTangent {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F) (hF0 : F 0=1) (hF1 : F 1≠0)
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (n : ℕ) : CompletedOldRealJets n →L[ℝ] CompletedOldRealJets n :=
  extendOldRealJetLinear (normalizedRealTangentOnDirections hF hEven hF0 hF1) n (by
    obtain ⟨C,_,hC⟩ := normalizedRealTangent_oldJet_bound hF hEven hF0 hF1 hU hV n
    exact ⟨C,hC⟩)

theorem completedNormalizedRealTangent_apply_jet {F : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hEven : Function.Even F) (hF0 : F 0=1) (hF1 : F 1≠0)
    (hU : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hV : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (n : ℕ) (f : oldSmoothEvenDirections) :
    completedNormalizedRealTangent hF hEven hF0 hF1 hU hV n (oldRealJetDense n f)=
      oldRealJetDense n (normalizedRealTangentOnDirections hF hEven hF0 hF1 f) := by
  exact extendOldRealJetLinear_apply_jet _ _ _ _

#print axioms oldRealJetDense_denseRange
#print axioms completedNormalizedRealTangent_apply_jet

end
end FeigenbaumTangency
