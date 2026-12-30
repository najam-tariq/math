import NT.MathematicalPhysics.Aklt.CoarseHamming
import NT.MathematicalPhysics.Aklt.DensityCoupling

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace AKLT.CoarseRegion

variable {d : ℕ}

theorem oneHubWeight_joint_continuous (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Continuous (fun p : HubDirections U × Sphere => oneHubWeight U r p.1 v p.2) := by
  unfold oneHubWeight
  apply continuous_finset_prod
  intro c _
  unfold biasedFactor
  apply continuous_const.add
  apply continuous_const.mul
  unfold dot
  apply continuous_finset_sum
  intro i _
  exact ((continuous_direction i).comp continuous_snd).mul
    ((continuous_direction i).comp ((continuous_apply (otherHub U v c)).comp continuous_fst))

noncomputable def oneHubDensity (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Coupling.DensityFamily (Ω:=HubDirections U) sphereUniform where
  f h w := oneHubWeight U r h v w / ∫ x, oneHubWeight U r h v x ∂sphereUniform
  measurable_f := by
    have hm := (oneHubWeight_joint_continuous U r v).measurable
    exact hm.div ((hm.stronglyMeasurable.integral_prod_right'
      (ν:=sphereUniform)).measurable.comp measurable_fst)
  nonneg_f h w := div_nonneg
    ((pow_pos (sub_pos.mpr (coarseCoupling_lt_one d r)) _).le.trans (oneHubWeight_lower U r h v w))
    (oneHubWeight_integral_pos U r h v).le
  integrable_f h := (sphere_integrable_continuous (oneHubWeight_continuous U r h v)).div_const _
  integral_f h := by
    let Z := ∫ x, oneHubWeight U r h v x ∂sphereUniform
    change (∫ w, oneHubWeight U r h v w / Z ∂sphereUniform)=1
    simp_rw [div_eq_mul_inv,integral_mul_const]
    exact mul_inv_cancel₀ (oneHubWeight_integral_pos U r h v).ne'

private def pullDensity {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} (f : Coupling.DensityFamily (Ω:=B) μ) {g : A → B} (hg : Measurable g) :
    Coupling.DensityFamily (Ω:=A) μ where
  f a := f.f (g a)
  measurable_f := f.measurable_f.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  nonneg_f a := f.nonneg_f (g a)
  integrable_f a := f.integrable_f (g a)
  integral_f a := f.integral_f (g a)

noncomputable def spinPair (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Kernel (HubDirections U × HubDirections U) (Sphere × Sphere) :=
  Coupling.commonPartCoupling sphereUniform (pullDensity (oneHubDensity U r v) measurable_fst)
    (pullDensity (oneHubDensity U r v) measurable_snd)

instance spinPair_markov (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    IsMarkovKernel (spinPair U r v) := Coupling.commonPartCoupling_markov _ _ _

theorem spinPair_fst (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    Measure.map Prod.fst (spinPair U r v q) = oneHubLaw U r q.1 v := by
  rw [spinPair,Coupling.commonPartCoupling_fst,
    Coupling.realDensityKernel_apply _ _ (Coupling.DensityFamily.measurable_f _)]
  rfl

theorem spinPair_snd (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    Measure.map Prod.snd (spinPair U r v q) = oneHubLaw U r q.2 v := by
  rw [spinPair,Coupling.commonPartCoupling_snd,
    Coupling.realDensityKernel_apply _ _ (Coupling.DensityFamily.measurable_f _)]
  rfl

theorem spinPair_disagree (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    spinPair U r v q {s | s.1 ≠ s.2} ≤ ENNReal.ofReal
      (∑ a : HubSlots U, if q.1 a=q.2 a then 0 else influenceEntry U r v a) := by
  classical
  refine (Coupling.commonPartCoupling_disagree _ _ _ q).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change normalizedVariation sphereUniform ((oneHubDensity U r v).f q.1)
    ((oneHubDensity U r v).f q.2) ≤ _
  unfold normalizedVariation
  rw [(oneHubDensity U r v).integral_f q.1,(oneHubDensity U r v).integral_f q.2]
  simp only [div_one]
  exact oneHub_weightedHamming U r v q.1 q.2

#print axioms spinPair_fst
#print axioms spinPair_snd
#print axioms spinPair_disagree

noncomputable def siteReplace (U : Finset (Base d)) (v : HubSlots U)
    (h : HubDirections U) (w : Sphere) : HubDirections U := by
  classical
  exact Function.update h v w

theorem siteReplace_joint_measurable (U : Finset (Base d)) (v : HubSlots U) :
    Measurable (fun p : HubDirections U × Sphere => siteReplace U v p.1 p.2) := by
  classical
  exact measurable_update'

@[simp] theorem siteReplace_at (U : Finset (Base d)) (v : HubSlots U)
    (h : HubDirections U) (w : Sphere) : siteReplace U v h w v = w := by
  classical
  simp [siteReplace]

theorem siteReplace_away (U : Finset (Base d)) (v a : HubSlots U)
    (h : HubDirections U) (w : Sphere) (ha : a≠v) : siteReplace U v h w a = h a := by
  classical
  simp [siteReplace,Function.update_of_ne ha]

theorem siteReplace_measurable (U : Finset (Base d)) (v : HubSlots U)
    (h : HubDirections U) : Measurable (siteReplace U v h) :=
  (siteReplace_joint_measurable U v).of_uncurry_left

private noncomputable def pairReplace (U : Finset (Base d)) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) (s : Sphere × Sphere) :
    HubDirections U × HubDirections U :=
  (siteReplace U v q.1 s.1,siteReplace U v q.2 s.2)

private theorem pairReplace_measurable (U : Finset (Base d)) (v : HubSlots U) :
    Measurable (Function.uncurry (pairReplace U v)) := by
  exact ((siteReplace_joint_measurable U v).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((siteReplace_joint_measurable U v).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

noncomputable def oneHubUpdate (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (h : HubDirections U) : Measure (HubDirections U) :=
  (oneHubLaw U r h v).map (siteReplace U v h)

noncomputable def singleHubUpdate (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Kernel (HubDirections U) (HubDirections U) :=
  (Kernel.id ×ₖ Coupling.realDensityKernel sphereUniform (oneHubDensity U r v).f).map
    (fun p => siteReplace U v p.1 p.2)

theorem singleHubUpdate_apply (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (h : HubDirections U) :
    singleHubUpdate U r v h = oneHubUpdate U r v h := by
  letI := Coupling.densityFamily_markov sphereUniform (oneHubDensity U r v)
  rw [singleHubUpdate,Kernel.map_apply _ (siteReplace_joint_measurable U v),Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map (siteReplace_joint_measurable U v) (measurable_prodMk_left (x:=h)),
    Coupling.realDensityKernel_apply _ _ (oneHubDensity U r v).measurable_f]
  rfl

instance singleHubUpdate_markov (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    IsMarkovKernel (singleHubUpdate U r v) := by
  constructor
  intro h
  rw [singleHubUpdate_apply,oneHubUpdate]
  letI := oneHubLaw_probability U r h v
  exact Measure.isProbabilityMeasure_map (siteReplace_measurable U v h).aemeasurable

/-- One simultaneous update of the two configurations using the explicit one-spin coupling. -/
noncomputable def coupledHubUpdate (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    Kernel (HubDirections U × HubDirections U) (HubDirections U × HubDirections U) :=
  (Kernel.id ×ₖ spinPair U r v).map (Function.uncurry (pairReplace U v))

theorem coupledHubUpdate_apply (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    coupledHubUpdate U r v q = (spinPair U r v q).map (pairReplace U v q) := by
  rw [coupledHubUpdate,Kernel.map_apply _ (pairReplace_measurable U v),Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map (pairReplace_measurable U v) (measurable_prodMk_left (x:=q))]
  rfl

instance coupledHubUpdate_markov (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    IsMarkovKernel (coupledHubUpdate U r v) := by
  constructor
  intro q
  rw [coupledHubUpdate_apply]
  exact Measure.isProbabilityMeasure_map (pairReplace_measurable U v).of_uncurry_left.aemeasurable

theorem coupledHubUpdate_fst (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    Measure.map Prod.fst (coupledHubUpdate U r v q) = oneHubUpdate U r v q.1 := by
  rw [coupledHubUpdate_apply,Measure.map_map measurable_fst (pairReplace_measurable U v).of_uncurry_left,
    oneHubUpdate,←spinPair_fst U r v q,
    Measure.map_map (siteReplace_measurable U v q.1) measurable_fst]
  rfl

theorem coupledHubUpdate_snd (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    Measure.map Prod.snd (coupledHubUpdate U r v q) = oneHubUpdate U r v q.2 := by
  rw [coupledHubUpdate_apply,Measure.map_map measurable_snd (pairReplace_measurable U v).of_uncurry_left,
    oneHubUpdate,←spinPair_snd U r v q,
    Measure.map_map (siteReplace_measurable U v q.2) measurable_snd]
  rfl

def disagreement (U : Finset (Base d)) (a : HubSlots U) :
    Set (HubDirections U × HubDirections U) :=
  {q | q.1 a ≠ q.2 a}

theorem measurableSet_disagreement (U : Finset (Base d)) (a : HubSlots U) :
    MeasurableSet (disagreement U a) :=
  (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_fst)
    ((measurable_pi_apply a).comp measurable_snd)).compl

theorem coupledHubUpdate_here (U : Finset (Base d)) (r : ℕ) (v : HubSlots U)
    (q : HubDirections U × HubDirections U) :
    coupledHubUpdate U r v q (disagreement U v) ≤ ENNReal.ofReal
      (∑ a : HubSlots U, if q.1 a=q.2 a then 0 else influenceEntry U r v a) := by
  classical
  have he : pairReplace U v q ⁻¹' disagreement U v = {s : Sphere × Sphere | s.1≠s.2} := by
    ext s
    simp [disagreement,pairReplace]
  rw [coupledHubUpdate_apply,Measure.map_apply (pairReplace_measurable U v).of_uncurry_left
    (measurableSet_disagreement U v),he]
  exact spinPair_disagree U r v q

theorem coupledHubUpdate_away (U : Finset (Base d)) (r : ℕ) (v a : HubSlots U)
    (q : HubDirections U × HubDirections U) (ha : a≠v) :
    coupledHubUpdate U r v q (disagreement U a) = if q.1 a=q.2 a then 0 else 1 := by
  classical
  rw [coupledHubUpdate_apply,Measure.map_apply (pairReplace_measurable U v).of_uncurry_left
    (measurableSet_disagreement U a)]
  by_cases h : q.1 a=q.2 a
  · have he : pairReplace U v q ⁻¹' disagreement U a = ∅ := by
      ext s
      simp [disagreement,pairReplace,siteReplace_away U v a _ _ ha,h]
    simp [he,h]
  · have he : pairReplace U v q ⁻¹' disagreement U a = Set.univ := by
      ext s
      simp [disagreement,pairReplace,siteReplace_away U v a _ _ ha,h]
    simp [he,h]

#print axioms singleHubUpdate_apply
#print axioms singleHubUpdate_markov
#print axioms coupledHubUpdate_apply
#print axioms coupledHubUpdate_markov
#print axioms coupledHubUpdate_fst
#print axioms coupledHubUpdate_snd
#print axioms coupledHubUpdate_here
#print axioms coupledHubUpdate_away

end AKLT.CoarseRegion
