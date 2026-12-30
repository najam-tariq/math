import NT.DynamicalSystems.BasinCrisis.NewtonFourRowUniqueness
import NT.DynamicalSystems.BasinCrisis.NewtonConstructedResidualRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Replace right-hand sides while retaining exactly the old row
coefficients and the last row's independently stored datum. -/
def newtonReplaceTopRhs {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (f g j : NewtonAnalytic s) : CoupledNewtonData (NewtonAnalytic s) :=
  { B with fastRhs := f, slowRhs := g, tangentRhs := j }

/-- Changing the top forcing does not change either pivot or the
kernel data. In particular the normalized free slow response is
independent of the inhomogeneous slow datum. -/
def NewtonNormalizedKernelData.replaceRhs {s α : ℝ} {hs : 0 < s}
    {B : CoupledNewtonData (NewtonAnalytic s)} {Λ : NewtonAnalytic s}
    (W : NewtonNormalizedKernelData (α:=α) hs B Λ) (f g j : NewtonAnalytic s) :
    NewtonNormalizedKernelData (α:=α) hs (newtonReplaceTopRhs B f g j) Λ :=
  ⟨W.expanding,W.x0,W.xm,W.xv,W.yv,W.fastM,W.fastV,W.pivotSlow,W.slowMean,W.slowEq,
    W.pivotTangent,W.free,W.freeRows,W.freeSlowMean,W.freeTangentMean⟩

private theorem tangentColumn_map {R s : ℝ} (h : s ≤ R)
    (B : CoupledNewtonData (NewtonAnalytic R)) (S : NewtonSlowReduction (NewtonAnalytic R))
    (y : NewtonAnalytic R) :
    (B.map (newtonRestrict h)).tangentColumn (mapSlow (newtonRestrict h) S) (newtonRestrict h y) =
      newtonRestrict h (B.tangentColumn S y) := by
  simp [tangentColumn,CoupledNewtonData.map,mapSlow]

/-- The homogeneous left-hand side is exactly restricted under a
change of work width. -/
theorem newtonTopOutput_restrict_fastRows {R s α : ℝ} (h : s ≤ R)
    (B : CoupledNewtonData (NewtonAnalytic R)) (Λ : NewtonAnalytic R) (p : NewtonDirections (NewtonAnalytic R)) :
    let out := newtonTopOutput B (newtonFast α Λ) (newtonCohomology R α) p
    let r := newtonRestrict h
    newtonTopOutput (B.map r) (newtonFast α (r Λ)) (newtonCohomology s α)
      (newtonDirectionRestrict h p) = (r out.1,r out.2.1,r out.2.2) :=
  rfl

theorem newtonDirectionRestrict_smul {R s : ℝ} (h : s ≤ R) (a : ℂ)
    (p : NewtonDirections (NewtonAnalytic R)) :
    newtonDirectionRestrict h (a • p) = a • newtonDirectionRestrict h p := by
  rcases p with ⟨x,y,t,m,v⟩
  simp [newtonDirectionRestrict,Prod.smul_mk]

set_option maxHeartbeats 1000000 in
/-- The normalized kernel data restrict to a smaller work width
without changing the two mean pivots or the free-mode normalization. -/
def NewtonNormalizedKernelData.restrict {R s α : ℝ} {hR : 0 < R}
    {B : CoupledNewtonData (NewtonAnalytic R)} {Λ : NewtonAnalytic R}
    (W : NewtonNormalizedKernelData (α:=α) hR B Λ) (h : s ≤ R) (hs : 0 < s) :
    NewtonNormalizedKernelData (α:=α) hs (B.map (newtonRestrict h)) (newtonRestrict h Λ) := by
  let r := newtonRestrict h
  let S := B.reduceSlow (newtonMean hR) W.x0 W.xm W.xv
  have hm : ∀ v, newtonMean hs (r v) = newtonMean hR v := fun v => newtonRestrict_mean h hs hR v
  have hS := map_slow_reduction r B (newtonMean hR) (newtonMean hs) hm W.x0 W.xm W.xv
  refine ⟨fun z => W.expanding (stripInclusion h z),r W.x0,r W.xm,r W.xv,r W.yv,
    ?_,?_,?_,?_,?_,?_,newtonDirectionRestrict h W.free,?_,?_,?_⟩
  · change newtonFast α (r Λ) (r W.xm) = -(r B.fm)
    rw [← newtonRestrict_fast,W.fastM,map_neg]
  · change newtonFast α (r Λ) (r W.xv) = -(r B.fv)
    rw [← newtonRestrict_fast,W.fastV,map_neg]
  · have he : (B.map r).slowColumnM (r W.xm) = r (B.slowColumnM W.xm) := by
      simp [CoupledNewtonData.map,slowColumnM]
    rw [he,hm]
    exact W.pivotSlow
  · rw [hm,W.slowMean]
  · rw [← newtonRestrict_cohomology,W.slowEq,hS]
    rfl
  · rw [hS,tangentColumn_map,hm]
    exact W.pivotTangent
  · rw [newtonTopOutput_restrict_fastRows,W.freeRows]
    simp
  · change newtonMean hs (r W.free.2.1) = 1
    rw [hm,W.freeSlowMean]
  · change newtonMean hs (r W.free.2.2.1) = 0
    rw [hm,W.freeTangentMean]

theorem NewtonNormalizedKernelData.pivotSlow_restrict
    {R s α : ℝ} {hR : 0 < R} {B : CoupledNewtonData (NewtonAnalytic R)} {Λ : NewtonAnalytic R}
    (W : NewtonNormalizedKernelData (α:=α) hR B Λ) (h : s ≤ R) (hs : 0 < s) :
    newtonMean hs ((B.map (newtonRestrict h)).slowColumnM (W.restrict h hs).xm) =
      newtonMean hR (B.slowColumnM W.xm) := by
  let r := newtonRestrict h
  change newtonMean hs ((B.map r).slowColumnM (r W.xm)) = _
  have he : (B.map r).slowColumnM (r W.xm) = r (B.slowColumnM W.xm) := by
    simp [slowColumnM,CoupledNewtonData.map]
  rw [he,newtonRestrict_mean h hs hR]

theorem NewtonNormalizedKernelData.pivotTangent_restrict
    {R s α : ℝ} {hR : 0 < R} {B : CoupledNewtonData (NewtonAnalytic R)} {Λ : NewtonAnalytic R}
    (W : NewtonNormalizedKernelData (α:=α) hR B Λ) (h : s ≤ R) (hs : 0 < s) :
    let X := W.restrict h hs
    let c := B.map (newtonRestrict h)
    newtonMean hs (c.tangentColumn (c.reduceSlow (newtonMean hs) X.x0 X.xm X.xv) X.yv) =
      newtonMean hR (B.tangentColumn (B.reduceSlow (newtonMean hR) W.x0 W.xm W.xv) W.yv) := by
  let r := newtonRestrict h
  change newtonMean hs ((B.map r).tangentColumn
    ((B.map r).reduceSlow (newtonMean hs) (r W.x0) (r W.xm) (r W.xv)) (r W.yv)) = _
  rw [map_slow_reduction r B (newtonMean hR) (newtonMean hs) (fun x => newtonRestrict_mean h hs hR x),
    tangentColumn_map,newtonRestrict_mean h hs hR]

/-- The third pivot is the same mean at the restricted height width.
This also permits restriction of the direction when the actual log
operator commutes with the paired restrictions. -/
theorem newtonThirdPivot_restrict {T H t s : ℝ}
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (J' : NewtonDirections (NewtonAnalytic t) →ₗ[ℂ] NewtonAnalytic s)
    (ht : t ≤ T) (hs : s ≤ H) (hs₀ : 0 < s)
    (hJ : ∀ p, J' (newtonDirectionRestrict ht p) = newtonRestrict hs (J p))
    (p : NewtonDirections (NewtonAnalytic T)) :
    newtonMean hs₀ (J' (newtonDirectionRestrict ht p)) = newtonMean (hs₀.trans_le hs) (J p) := by
  rw [hJ,newtonRestrict_mean]

#print axioms NewtonNormalizedKernelData.replaceRhs
#print axioms NewtonNormalizedKernelData.restrict
#print axioms NewtonNormalizedKernelData.pivotSlow_restrict
#print axioms NewtonNormalizedKernelData.pivotTangent_restrict
#print axioms newtonThirdPivot_restrict

end
end CoupledNewtonData
end BasinCrisis
