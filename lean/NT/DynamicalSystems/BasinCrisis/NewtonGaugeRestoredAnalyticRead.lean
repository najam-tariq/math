import NT.DynamicalSystems.BasinCrisis.NewtonGaugeTransportLimit
import NT.DynamicalSystems.BasinCrisis.NewtonGaugePositiveAngleFamily

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter
open scoped Topology ComplexConjugate BoundedContinuousFunction
noncomputable section

private theorem gauge_passive_coordinates (m δ : ℝ) (p : NewtonParameterizedState) :
    (complexReferenceGauge m δ p).2=p.2 := by
  let f (q : NewtonParameterizedState) :=
    referenceGaugeSlope m δ q.2.2 q.1.1*gaugeFastProfile q.1.2.1
  change (phaseOnlyShift f p).2=p.2
  rw [phaseOnlyShift_apply]

set_option maxHeartbeats 2600000 in
/-- The reinstated analytic read has the original trace, scale,
and parameters. Only the displacement pays the phase-chart
cost, and the derivative is sampled on a smaller strip. -/
theorem restored_analytic_read_from_gauge_bound
    {m δ s t α D b K : ℝ} {x : NewtonLimitState s} (Y : x.AnalyticRead)
    (C : NewtonGaugeCoordinates m δ) (ht : t<s) (hK : 2≤K)
    (hGap : 1/((s-t)/2)≤K) (hx : x.Real) (hRoom : dist x (newtonActiveSeed s α)≤D)
    (hb : 0≤b) (hSource : ∀ z∈fourierStrip s, x.tracePath z∈C.source)
    (hShift : ∀ z∈fourierStrip s,
      ‖complexReferenceGauge m δ (x.tracePath z)-x.tracePath z‖≤b) :
    ∃ y : NewtonLimitState t, ∃ Y' : y.AnalyticRead, y.Real ∧
      dist y (newtonActiveSeed t α)≤K^50*(D+b) ∧
      Y'.logScale=newtonRestrict ht.le Y.logScale ∧
      y.2.2.2=x.2.2.2 ∧
      ∀ z∈fourierStrip t, y.tracePath z=complexReferenceGauge m δ (x.tracePath z) := by
  let T := complexReferenceGauge m δ
  let P (z : ℂ) := T (x.tracePath z)
  let v (z : ℂ) := (P z).1-newtonReferenceCircle z
  let L := newtonLiftPath Y.k x.2.2.2.1 x.2.2.2.2
  have hD : 0≤D := dist_nonneg.trans hRoom
  have hM : 0≤D+b := add_nonneg hD hb
  have hEq : EqOn x.tracePath L (fourierStrip s) := by
    intro z hz
    exact Prod.ext (Y.lift z hz).symm rfl
  have hDiff : DifferentiableOn ℂ x.tracePath (fourierStrip s) :=
    (((newtonLiftEmbedding_differentiable Y.k).prodMk (differentiableOn_const _):
      DifferentiableOn ℂ L (fourierStrip s))).congr hEq
  have hD₀ : DifferentiableOn ℂ newtonReferenceCircle (fourierStrip s) :=
    fun z _ => (newtonReferenceCircle_derivative z).differentiableAt.differentiableWithinAt
  have hvd : DifferentiableOn ℂ v (fourierStrip s) :=
    ((C.phase_analytic.differentiableOn.comp hDiff hSource).fst).sub hD₀
  have hDeck (z : ℂ) (hz : z∈fourierStrip s) : x.tracePath (z+1)=x.tracePath z+newtonAmbientDeck := by
    have hz₁ : z+1∈fourierStrip s := by simpa using strip_real_add_mem hz 1
    rw [hEq hz₁,hEq hz]
    change (newtonLiftEmbedding Y.k (z+1),x.2.2.2) =
      (newtonLiftEmbedding Y.k z,x.2.2.2)+newtonAmbientDeck
    rw [newtonLiftEmbedding_deck]
    simp [newtonAmbientDeck,Prod.mk_add_mk]
  have hvp (z : ℂ) (hz : z∈fourierStrip s) : v (z+1)=v z := by
    have hh : newtonReferenceCircle (z+1)=newtonReferenceCircle z+newtonTangentUnit := by
      simp [newtonReferenceCircle,newtonTangentUnit,Prod.mk_add_mk]
    unfold v P T
    rw [hDeck z hz,complexReferenceGauge_deck,hh]
    exact add_sub_add_right_eq_sub _ _ _
  have hvb (z : ℂ) (hz : z∈fourierStrip s) : ‖v z‖≤D+b := by
    have hp := x.tracePath_seed_dist hRoom (⟨z,hz⟩ : fourierStrip s)
    rw [dist_eq_norm] at hp
    have hP : ‖x.traceLift z-newtonReferenceCircle z‖≤D :=
      (norm_fst_le (x.tracePath z-newtonSeedInput α z)).trans hp
    have hB : ‖(P z).1-x.traceLift z‖≤b :=
      (norm_fst_le (P z-x.tracePath z)).trans (hShift z hz)
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (x.traceLift z) _).trans
      (add_le_add hB hP)).trans_eq (add_comm _ _)
  have hvR (z : ℂ) (hz : z∈fourierStrip s) : v (conj z)=star (v z) := by
    have hzc : conj z∈fourierStrip s := by simpa [fourierStrip] using hz
    have he : x.tracePath (conj z)=star (x.tracePath z) := by
      rw [hEq hzc,hEq hz]
      exact newtonLiftPath_star (Y.embedding_real hx) hx.2.2.2.1 hx.2.2.2.2 z
    have hr : newtonReferenceCircle (conj z)=star (newtonReferenceCircle z) := by
      simp [newtonReferenceCircle,Prod.star_def,Complex.star_def]
    unfold v P T
    rw [he,complexReferenceGauge_star,hr,star_sub]
    rfl
  let q : NewtonStripSample s v (D+b) := ⟨hvd,hvp,hvb⟩
  let k := newtonSampleVector q
  let u := newtonRestrict ht.le Y.logScale
  let y := newtonActiveSample ht k u x.2.2.2.1 x.2.2.2.2
  let Y' := (newtonActiveSample_analyticTrace ht k u x.2.2.2.1 x.2.2.2.2).read
  have hyR : y.Real := newtonActiveSample_real ht (newtonSampleVector_real q hvR)
    (newtonStripReal_restrict ht.le (Y.scale_real hx)) hx.2.2.2.1 hx.2.2.2.2
  have hScale : ‖u.val‖≤D := by
    have hh := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hh
    rw [sub_zero,←Y.scale] at hh
    exact (stripRestrict_norm_le ht.le Y.logScale.val).trans hh
  obtain ⟨_,_,_,hμ,hν⟩ := newtonActive_dist_components hRoom
  change ‖x.2.2.2.1-0‖≤D at hμ
  change ‖x.2.2.2.2-(α:ℂ)‖≤D at hν
  have hμ' : ‖x.2.2.2.1‖≤D := by simpa only [sub_zero] using hμ
  have hD' : D≤D+b := le_add_of_nonneg_right hb
  have hbox (n : ℕ) : D+b≤K^n*(D+b) :=
    (le_mul_of_one_le_left hM (one_le_pow₀ ((by norm_num : (1:ℝ)≤2).trans hK)))
  have hst := newtonActiveSample_correction (R:=s) (T:=s) (t:=t) (K:=K) (E:=D+b)
    le_rfl ht hK hM hGap (0:NewtonAnalyticVector s) k (0:NewtonAnalytic t) u 0 (α:ℂ)
    x.2.2.2.1 (x.2.2.2.2-(α:ℂ))
    (fun z => (hvb z z.property).trans (hbox 49))
    (hScale.trans (hD'.trans (hbox 48))) (hμ'.trans (hD'.trans (hbox 46)))
    (hν.trans (hD'.trans (hbox 46)))
  have hDist : dist y (newtonActiveSeed t α)≤K^50*(D+b) := by
    have hZero : newtonAnalyticVectorRestrict (le_refl s) (0:NewtonAnalyticVector s)=0 := by
      simp [newtonAnalyticVectorRestrict]
    have he : (α:ℂ)+(x.2.2.2.2-(α:ℂ))=x.2.2.2.2 := by abel
    simpa only [newtonActiveSample_seed,hZero,zero_add,he,dist_comm,y] using hst
  refine ⟨y,Y',hyR,hDist,?_,rfl,?_⟩
  · apply Subtype.ext
    exact Y'.scale
  · intro z hz
    let z' : fourierStrip t := ⟨z,hz⟩
    let w : fourierStrip s := ⟨z,hz.trans ht⟩
    have he := newtonActiveSample_tracePath ht k u x.2.2.2.1 x.2.2.2.2 z'
    change y.tracePath z=(newtonLiftEmbedding k z,x.2.2.2) at he
    rw [he]
    apply Prod.ext
    · have hE : newtonLiftEmbedding k z=newtonReferenceCircle z+newtonVectorEval k w := by
        unfold newtonLiftEmbedding
        rw [stripExtend_apply _ w.property,stripExtend_apply _ w.property,stripExtend_apply _ w.property]
        change (z+(k.1.val w),(k.2.1.val w),(k.2.2.val w)) =
          (z,0,0)+(k.1.val w,k.2.1.val w,k.2.2.val w)
        simp [Prod.mk_add_mk]
      rw [hE,newtonSampleVector_eval]
      change newtonReferenceCircle z+((P z).1-newtonReferenceCircle z)=(P z).1
      abel
    · exact (gauge_passive_coordinates m δ (x.tracePath z)).symm

#print axioms restored_analytic_read_from_gauge_bound

end
end CoupledNewtonData
end BasinCrisis
