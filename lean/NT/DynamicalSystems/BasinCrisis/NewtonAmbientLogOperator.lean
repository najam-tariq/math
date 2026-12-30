import NT.DynamicalSystems.BasinCrisis.NewtonDirectionColumns
import NT.DynamicalSystems.BasinCrisis.NewtonLogBlockOperator
import NT.DynamicalSystems.BasinCrisis.MovingFrameScale

namespace BasinCrisis

noncomputable section

def newtonVectorStripValues {s : ℝ} (v : NewtonAnalyticVector s) :
    StripFunction s × StripFunction s × StripFunction s := (v.1.val,v.2.1.val,v.2.2.val)

def newtonFrameStripValues {s : ℝ} (t f g : NewtonAnalyticVector s) :
    MovingFrameColumns (StripFunction s) :=
  ⟨newtonVectorStripValues t, newtonVectorStripValues f, newtonVectorStripValues g⟩

private def newtonVectorPhaseProjection {s : ℝ} : NewtonAnalyticVector s →ₗ[ℂ] NewtonAnalytic s :=
  LinearMap.fst ℂ _ _
private def newtonVectorFastProjection {s : ℝ} : NewtonAnalyticVector s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)
private def newtonVectorSlowProjection {s : ℝ} : NewtonAnalyticVector s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)

private def newtonEntryResponse {s : ℝ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (k a p : NewtonAnalytic s) (dt da dp du : V →ₗ[ℂ] NewtonAnalytic s) :
    V →ₗ[ℂ] NewtonAnalytic s :=
  let m := LinearMap.mulLeft ℂ (k*a)
  du - m.comp dp - (LinearMap.mulLeft ℂ (p*k)).comp (da-m.comp dt)

private theorem newtonEntryResponse_apply {s : ℝ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (k a p : NewtonAnalytic s) (dt da dp du : V →ₗ[ℂ] NewtonAnalytic s) (x : V) :
    (newtonEntryResponse k a p dt da dp du x).val =
      movingNormalEntryVariation k.val a.val p.val (dt x).val (da x).val (dp x).val (du x).val := by
  change (du x).val - (k.val*a.val)*(dp x).val -
    (p.val*k.val)*((da x).val - (k.val*a.val)*(dt x).val) = _
  unfold movingNormalEntryVariation frameRatioVariation
  ring

/-- Analytic linear read of the moving normal block, using all nine
predicted column entries and all relevant old phase entries. -/
def newtonNormalPrediction {s : ℝ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (k : NewtonAnalytic s) (t f g : NewtonAnalyticVector s)
    (dt df dg : V →ₗ[ℂ] NewtonAnalyticVector s) : V →ₗ[ℂ] NewtonBlockIncrement s :=
  let l := fun (a p : NewtonAnalytic s) (da dp du : V →ₗ[ℂ] NewtonAnalytic s) =>
    newtonEntryResponse k a p (newtonVectorPhaseProjection.comp dt) da dp du
  let df₀ := newtonVectorPhaseProjection.comp df
  let dg₀ := newtonVectorPhaseProjection.comp dg
  let dt₁ := newtonVectorFastProjection.comp dt
  let dt₂ := newtonVectorSlowProjection.comp dt
  (l t.2.1 f.1 dt₁ df₀ (newtonVectorFastProjection.comp df)).prod
    ((l t.2.1 g.1 dt₁ dg₀ (newtonVectorFastProjection.comp dg)).prod
      ((l t.2.2 f.1 dt₂ df₀ (newtonVectorSlowProjection.comp df)).prod
        (l t.2.2 g.1 dt₂ dg₀ (newtonVectorSlowProjection.comp dg))))

theorem newtonNormalPrediction_apply {s : ℝ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (k : NewtonAnalytic s) (t f g : NewtonAnalyticVector s)
    (dt df dg : V →ₗ[ℂ] NewtonAnalyticVector s) (x : V) :
    newtonIncrementBlock (newtonNormalPrediction k t f g dt df dg x) =
      framedNormalVariation k.val (newtonFrameStripValues t f g)
        (newtonFrameStripValues (dt x) (df x) (dg x)) := by
  change
    (⟨(newtonEntryResponse k t.2.1 f.1 (newtonVectorPhaseProjection.comp dt)
         (newtonVectorFastProjection.comp dt) (newtonVectorPhaseProjection.comp df)
         (newtonVectorFastProjection.comp df) x).val,
       (newtonEntryResponse k t.2.1 g.1 (newtonVectorPhaseProjection.comp dt)
         (newtonVectorFastProjection.comp dt) (newtonVectorPhaseProjection.comp dg)
         (newtonVectorFastProjection.comp dg) x).val,
       (newtonEntryResponse k t.2.2 f.1 (newtonVectorPhaseProjection.comp dt)
         (newtonVectorSlowProjection.comp dt) (newtonVectorPhaseProjection.comp df)
         (newtonVectorSlowProjection.comp df) x).val,
       (newtonEntryResponse k t.2.2 g.1 (newtonVectorPhaseProjection.comp dt)
         (newtonVectorSlowProjection.comp dt) (newtonVectorPhaseProjection.comp dg)
         (newtonVectorSlowProjection.comp dg) x).val⟩ : NormalBlock (StripFunction s)) = _
  simp only [newtonEntryResponse_apply]
  rfl

def newtonPhysicalVariationMap {R : ℝ} (t : NewtonAnalyticVector R) (P scale : NewtonAnalytic R) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonPhysicalVariation R :=
  (newtonEmbeddingDirection t P scale).prod
    ((newtonDirHeightParameter R).prod (newtonDirAngleParameter R))

/-- The scale-row response on the literal Newton directions. The
operator includes the tangent derivative, the two ambient Hessian
columns and the same-strip slow slope inverse. -/
def newtonAmbientLogResponse {R s α : ℝ} (hs : s < R)
    (F : NewtonSlowOperatorFrame s α) (k : NewtonAnalytic s)
    (t f g : NewtonAnalyticVector s) (tWide : NewtonAnalyticVector R)
    (PWide scaleWide : NewtonAnalytic R) (fastTable slowTable : NewtonAmbientColumnTable s) :
    NewtonDirections (NewtonAnalytic R) →ₗ[ℂ] NewtonAnalytic s :=
  let embed := newtonEmbeddingDirection tWide PWide scaleWide
  let phys := newtonPhysicalVariationMap tWide PWide scaleWide
  F.logBlockResponse.comp (newtonNormalPrediction k t f g
    ((newtonTangentDirection hs α).comp embed)
    ((newtonColumnResponse hs.le fastTable).comp phys)
    ((newtonColumnResponse hs.le slowTable).comp phys))

theorem newtonAmbientLogResponse_bound {R s α C d : ℝ} (hs : s < R)
    (F : NewtonSlowOperatorFrame s α) (k : NewtonAnalytic s)
    (t f g : NewtonAnalyticVector s) (tWide : NewtonAnalyticVector R)
    (PWide scaleWide : NewtonAnalytic R) (fastTable slowTable : NewtonAmbientColumnTable s)
    (hk : ‖k.val‖ ≤ 2) (ht₁ : ‖t.2.1.val‖ ≤ 1) (ht₂ : ‖t.2.2.val‖ ≤ 1)
    (hf : ‖f.1.val‖ ≤ C) (hg : ‖g.1.val‖ ≤ C) (p : NewtonDirections (NewtonAnalytic R))
    (hp : let phys := newtonPhysicalVariationMap tWide PWide scaleWide p
      MovingFrameBound (newtonFrameStripValues (newtonTangentDirection hs α phys.1)
        (newtonColumnResponse hs.le fastTable phys) (newtonColumnResponse hs.le slowTable phys)) d) :
    ‖(newtonAmbientLogResponse hs F k t f g tWide PWide scaleWide fastTable slowTable p).val‖ ≤
      (5/3)*((3+6*C)*d) := by
  apply F.logBlockResponse_bound
  rw [newtonNormalPrediction_apply]
  exact framedNormalVariation_bound hk ht₁ ht₂ hf hg hp

#print axioms newtonNormalPrediction_apply
#print axioms newtonAmbientLogResponse_bound

end
end BasinCrisis
