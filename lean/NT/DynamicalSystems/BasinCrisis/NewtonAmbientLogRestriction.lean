import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogOperator
import NT.DynamicalSystems.BasinCrisis.NewtonLogRestriction
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeTransfer

namespace BasinCrisis
noncomputable section

open Set Filter
open scoped Topology

def newtonAnalyticVectorRestrict {R s : ℝ} (h : s ≤ R) (x : NewtonAnalyticVector R) :
    NewtonAnalyticVector s :=
  (newtonRestrict h x.1,newtonRestrict h x.2.1,newtonRestrict h x.2.2)

def NewtonAmbientColumnTable.restrict {R s : ℝ} (U : NewtonAmbientColumnTable R) (h : s ≤ R) :
    NewtonAmbientColumnTable s :=
  ⟨newtonAnalyticVectorRestrict h U.statePhase,newtonAnalyticVectorRestrict h U.stateFast,
    newtonAnalyticVectorRestrict h U.stateSlow,newtonAnalyticVectorRestrict h U.height,
    newtonAnalyticVectorRestrict h U.angle⟩

def newtonPhysicalVariationRestrict {R s : ℝ} (h : s ≤ R) (x : NewtonPhysicalVariation R) :
    NewtonPhysicalVariation s := (newtonAnalyticVectorRestrict h x.1,x.2.1,x.2.2)

theorem newtonEmbeddingDirection_restrict {R r : ℝ} (h : r ≤ R)
    (t : NewtonAnalyticVector R) (P scale : NewtonAnalytic R)
    (p : NewtonDirections (NewtonAnalytic R)) :
    newtonEmbeddingDirection (newtonAnalyticVectorRestrict h t) (newtonRestrict h P) (newtonRestrict h scale)
        (CoupledNewtonData.newtonDirectionRestrict h p) =
      newtonAnalyticVectorRestrict h (newtonEmbeddingDirection t P scale p) := rfl

theorem newtonPhysicalVariationMap_restrict {R r : ℝ} (h : r ≤ R)
    (t : NewtonAnalyticVector R) (P scale : NewtonAnalytic R)
    (p : NewtonDirections (NewtonAnalytic R)) :
    newtonPhysicalVariationMap (newtonAnalyticVectorRestrict h t) (newtonRestrict h P) (newtonRestrict h scale)
        (CoupledNewtonData.newtonDirectionRestrict h p) =
      newtonPhysicalVariationRestrict h (newtonPhysicalVariationMap t P scale p) := rfl

theorem newtonColumnResponse_restrict {R r H s : ℝ} (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H ≤ R) (hsr : s ≤ r) (U : NewtonAmbientColumnTable H) (x : NewtonPhysicalVariation R) :
    newtonColumnResponse hsr (U.restrict hs) (newtonPhysicalVariationRestrict hr x) =
      newtonAnalyticVectorRestrict hs (newtonColumnResponse hHR U x) := rfl

/-- Analytic differentiation after restriction agrees at all interior
points. The zero extension is used only locally inside the domain. -/
theorem newtonAnalyticDerivative_cross_restrict {R r H s : ℝ}
    (hr : r ≤ R) (hs : s ≤ H) (hHR : H < R) (hsr : s < r)
    (f : NewtonAnalytic R) :
    newtonAnalyticDerivative hsr (newtonRestrict hr f) =
      newtonRestrict hs (newtonAnalyticDerivative hHR f) := by
  apply Subtype.ext
  ext z
  change deriv (stripExtend (newtonRestrict hr f).val) (z:ℂ) = deriv (stripExtend f.val) (z:ℂ)
  have hz : (z:ℂ) ∈ fourierStrip r := lt_trans z.property hsr
  have hm : fourierStrip r ∈ 𝓝 (z:ℂ) := (isOpen_fourierStrip r).mem_nhds hz
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hm] with x hx
  rw [stripExtend_apply _ hx,stripExtend_apply _ (lt_of_lt_of_le hx hr)]
  rfl

theorem newtonTangentDirection_cross_restrict {R r H s : ℝ}
    (hr : r ≤ R) (hs : s ≤ H) (hHR : H < R) (hsr : s < r) (α : ℝ)
    (x : NewtonAnalyticVector R) :
    newtonTangentDirection hsr α (newtonAnalyticVectorRestrict hr x) =
      newtonAnalyticVectorRestrict hs (newtonTangentDirection hHR α x) := by
  have hc (f : NewtonAnalytic R) :
      newtonShiftAlg s α (newtonAnalyticDerivative hsr (newtonRestrict hr f)) =
        newtonRestrict hs (newtonShiftAlg H α (newtonAnalyticDerivative hHR f)) := by
    rw [newtonAnalyticDerivative_cross_restrict hr hs hHR hsr]
    rfl
  exact Prod.ext (hc x.1) (Prod.ext (hc x.2.1) (hc x.2.2))

private theorem newtonBlockIncrement_injective {s : ℝ} :
    Function.Injective (newtonIncrementBlock (s := s)) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg NormalBlock.lam h))
    (Prod.ext (Subtype.ext (congrArg NormalBlock.b h))
      (Prod.ext (Subtype.ext (congrArg NormalBlock.c h)) (Subtype.ext (congrArg NormalBlock.a h))))

private theorem normalPrediction_restrict_values {H s : ℝ} {V : Type*} {W : Type*}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (hs : s ≤ H) (k : NewtonAnalytic H) (t f g : NewtonAnalyticVector H)
    (dt df dg : V →ₗ[ℂ] NewtonAnalyticVector H) (p : V)
    (dts dfs dgs : W →ₗ[ℂ] NewtonAnalyticVector s) (u : W)
    (ht : dts u = newtonAnalyticVectorRestrict hs (dt p))
    (hf : dfs u = newtonAnalyticVectorRestrict hs (df p))
    (hg : dgs u = newtonAnalyticVectorRestrict hs (dg p)) :
    newtonNormalPrediction (newtonRestrict hs k) (newtonAnalyticVectorRestrict hs t)
        (newtonAnalyticVectorRestrict hs f) (newtonAnalyticVectorRestrict hs g) dts dfs dgs u =
      newtonBlockIncrementRestrict hs (newtonNormalPrediction k t f g dt df dg p) := by
  apply newtonBlockIncrement_injective
  rw [newtonNormalPrediction_apply,ht,hf,hg]
  have hV := newtonNormalPrediction_apply k t f g dt df dg p
  have hm := congrArg (fun S : NormalBlock (StripFunction H) =>
    (⟨stripRestrict hs S.lam,stripRestrict hs S.b,stripRestrict hs S.c,stripRestrict hs S.a⟩ :
      NormalBlock (StripFunction s))) hV
  exact hm.symm

/-- The old frame and its two ambient response tables. Keeping these
as one value makes restriction a map of data rather than a new
construction at every subexpression. -/
structure NewtonAmbientLogInputs (R H α : ℝ) where
  F : NewtonSlowOperatorFrame H α
  k : NewtonAnalytic H
  tangent : NewtonAnalyticVector H
  fast : NewtonAnalyticVector H
  slow : NewtonAnalyticVector H
  tangentWide : NewtonAnalyticVector R
  PWide : NewtonAnalytic R
  scaleWide : NewtonAnalytic R
  fastTable : NewtonAmbientColumnTable H
  slowTable : NewtonAmbientColumnTable H

namespace NewtonAmbientLogInputs

variable {R r H s α : ℝ}

def restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H) :
    NewtonAmbientLogInputs r s α :=
  ⟨I.F.restrict hs,newtonRestrict hs I.k,
    newtonAnalyticVectorRestrict hs I.tangent,newtonAnalyticVectorRestrict hs I.fast,
    newtonAnalyticVectorRestrict hs I.slow,newtonAnalyticVectorRestrict hr I.tangentWide,
    newtonRestrict hr I.PWide,newtonRestrict hr I.scaleWide,
    I.fastTable.restrict hs,I.slowTable.restrict hs⟩

def embed (I : NewtonAmbientLogInputs R H α) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalyticVector R :=
  newtonEmbeddingDirection I.tangentWide I.PWide I.scaleWide

def phys (I : NewtonAmbientLogInputs R H α) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonPhysicalVariation R :=
  newtonPhysicalVariationMap I.tangentWide I.PWide I.scaleWide

def deltaTangent (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalyticVector H :=
  (newtonTangentDirection h α).comp I.embed

def deltaFast (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalyticVector H :=
  (newtonColumnResponse h.le I.fastTable).comp I.phys

def deltaSlow (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalyticVector H :=
  (newtonColumnResponse h.le I.slowTable).comp I.phys

def prediction (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonBlockIncrement H :=
  newtonNormalPrediction I.k I.tangent I.fast I.slow (I.deltaTangent h) (I.deltaFast h) (I.deltaSlow h)

def response (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalytic H :=
  I.F.logBlockResponse.comp (I.prediction h)

theorem response_is_ambient (I : NewtonAmbientLogInputs R H α) (h : H < R) :
    I.response h = newtonAmbientLogResponse h I.F I.k I.tangent I.fast I.slow
      I.tangentWide I.PWide I.scaleWide I.fastTable I.slowTable := rfl

theorem phys_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).phys (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonPhysicalVariationRestrict hr (I.phys p) :=
  newtonPhysicalVariationMap_restrict hr I.tangentWide I.PWide I.scaleWide p

theorem embed_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).embed (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonAnalyticVectorRestrict hr (I.embed p) :=
  newtonEmbeddingDirection_restrict hr I.tangentWide I.PWide I.scaleWide p

theorem deltaTangent_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H < R) (hsr : s < r) (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).deltaTangent hsr (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonAnalyticVectorRestrict hs (I.deltaTangent hHR p) := by
  change newtonTangentDirection hsr α ((I.restrict hr hs).embed _) = _
  rw [I.embed_restrict hr hs p]
  exact newtonTangentDirection_cross_restrict hr hs hHR hsr α (I.embed p)

theorem deltaFast_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H < R) (hsr : s < r) (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).deltaFast hsr (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonAnalyticVectorRestrict hs (I.deltaFast hHR p) := by
  change newtonColumnResponse hsr.le (I.fastTable.restrict hs) ((I.restrict hr hs).phys _) = _
  rw [I.phys_restrict hr hs p]
  exact newtonColumnResponse_restrict hr hs hHR.le hsr.le I.fastTable (I.phys p)

theorem deltaSlow_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H < R) (hsr : s < r) (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).deltaSlow hsr (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonAnalyticVectorRestrict hs (I.deltaSlow hHR p) := by
  change newtonColumnResponse hsr.le (I.slowTable.restrict hs) ((I.restrict hr hs).phys _) = _
  rw [I.phys_restrict hr hs p]
  exact newtonColumnResponse_restrict hr hs hHR.le hsr.le I.slowTable (I.phys p)

theorem prediction_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H < R) (hsr : s < r) (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).prediction hsr (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonBlockIncrementRestrict hs (I.prediction hHR p) :=
  normalPrediction_restrict_values hs I.k I.tangent I.fast I.slow
    (I.deltaTangent hHR) (I.deltaFast hHR) (I.deltaSlow hHR) p
    ((I.restrict hr hs).deltaTangent hsr) ((I.restrict hr hs).deltaFast hsr)
    ((I.restrict hr hs).deltaSlow hsr) (CoupledNewtonData.newtonDirectionRestrict hr p)
    (I.deltaTangent_restrict hr hs hHR hsr p) (I.deltaFast_restrict hr hs hHR hsr p)
    (I.deltaSlow_restrict hr hs hHR hsr p)

/-- The literal ambient log response commutes with simultaneous
narrowing of the direction and response strips. -/
theorem response_restrict (I : NewtonAmbientLogInputs R H α) (hr : r ≤ R) (hs : s ≤ H)
    (hHR : H < R) (hsr : s < r) (p : NewtonDirections (NewtonAnalytic R)) :
    (I.restrict hr hs).response hsr (CoupledNewtonData.newtonDirectionRestrict hr p) =
      newtonRestrict hs (I.response hHR p) := by
  change (I.F.restrict hs).logBlockResponse ((I.restrict hr hs).prediction hsr _) =
    newtonRestrict hs (I.F.logBlockResponse (I.prediction hHR p))
  rw [I.prediction_restrict hr hs hHR hsr p]
  exact I.F.logBlockResponse_restrict hs (I.prediction hHR p)

end NewtonAmbientLogInputs

#print axioms newtonAnalyticDerivative_cross_restrict
#print axioms newtonTangentDirection_cross_restrict
#print axioms NewtonAmbientLogInputs.response_is_ambient
#print axioms NewtonAmbientLogInputs.response_restrict

end
end BasinCrisis
