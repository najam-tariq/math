import Witness.AnalyticPositiveTimeMap
import Witness.AnalyticScalarTwoJet

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- An explicit odd coordinate change with the first two
time derivatives of the odd flow at time zero. -/
def oddQuadraticCoordinate (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x+t*v x+(t*t)*((1/2)*(deriv v x*v x))

@[simp] theorem oddQuadraticCoordinate_zero (v : ℝ → ℝ) (x : ℝ) :
    oddQuadraticCoordinate v 0 x=x := by simp [oddQuadraticCoordinate]

theorem oddQuadraticCoordinate_odd {v : ℝ → ℝ} (hv : IsOddField v) (t : ℝ) :
    IsOddField (oddQuadraticCoordinate v t) := by
  intro x
  have hd : deriv v (-x) = deriv v x := by
    have h := deriv_comp_neg (f:=v) (x:=x)
    rw [show (fun y : ℝ => v (-y))= -v from funext hv,deriv.neg] at h
    exact neg_injective h.symm
  change oddQuadraticCoordinate v t (-x) = -(oddQuadraticCoordinate v t x)
  rw [oddQuadraticCoordinate,oddQuadraticCoordinate,hv x,hd]
  ring

theorem oddQuadraticCoordinate_analyticAt {v : ℝ → ℝ} {z : ℝ×ℝ}
    (hv : AnalyticAt ℝ v z.2) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => oddQuadraticCoordinate v z.1 z.2) z :=
  (analyticAt_snd.add (analyticAt_fst.mul (hv.comp' analyticAt_snd))).add
    ((analyticAt_fst.mul analyticAt_fst).mul
      (analyticAt_const.mul ((hv.deriv.comp' analyticAt_snd).mul (hv.comp' analyticAt_snd))))

/-- A fixed compact collar has positive spatial derivative
for all sufficiently small times. -/
theorem oddQuadraticCoordinate_eventually_strictMonoOn {v : ℝ → ℝ}
    (hv : ContDiff ℝ shapeSmoothOrder v) :
    ∀ᶠ t in 𝓝 (0:ℝ), StrictMonoOn (oddQuadraticCoordinate v t) (Icc (-2) 2) := by
  let c := fun y => (1/2)*(deriv v y*v y)
  have hV' : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hc : ContDiff ℝ shapeSmoothOrder c := contDiff_const.mul (hV'.mul hv)
  have hdc : Continuous (deriv c) := (contDiff_infty_iff_deriv.mp hc).2.continuous
  let D := fun z : ℝ×ℝ => 1+z.1*deriv v z.2+(z.1*z.1)*deriv c z.2
  have hD : Continuous D :=
    (continuous_const.add (continuous_fst.mul (hV'.continuous.comp continuous_snd))).add
      ((continuous_fst.mul continuous_fst).mul (hdc.comp continuous_snd))
  have hS : ({0}:Set ℝ) ×ˢ Icc (-2:ℝ) 2 ⊆ D ⁻¹' Ioi 0 := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    change t=0 at ht
    simp [D,ht]
  obtain ⟨A,B,hA,_,h0,hB,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (isOpen_Ioi.preimage hD) hS
  filter_upwards [hA.mem_nhds (h0 (mem_singleton _))] with t ht
  have hdc₀ : Differentiable ℝ c := hc.differentiable (by simp [shapeSmoothOrder])
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact ((continuous_id.add (continuous_const.mul hv.continuous)).add
      (continuous_const.mul hc.continuous)).continuousOn
  · intro y hy
    have hh : 0 < D (t,y) := hAB (show (t,y) ∈ A ×ˢ B from ⟨ht,hB (interior_subset hy)⟩)
    have hd : HasDerivAt (oddQuadraticCoordinate v t) (D (t,y)) y :=
      ((hasDerivAt_id y).add ((hv.differentiable (by simp [shapeSmoothOrder]) y).hasDerivAt.const_mul t)).add
        ((hdc₀ y).hasDerivAt.const_mul (t*t))
    rwa [hd.deriv]

/-- A single inverse function, with the relevant branch
selected on the fixed compact collar. -/
def oddQuadraticInverse (v : ℝ → ℝ) (t y : ℝ) : ℝ :=
  invFunOn (oddQuadraticCoordinate v t) (Icc (-2) 2) y

/-- The selected inverse is analytic near each zero-time
point on the smaller interval, and its exact inverse
equation holds on a neighborhood in the parameter plane. -/
theorem oddQuadraticInverse_analyticAt {v : ℝ → ℝ}
    (hvS : ContDiff ℝ shapeSmoothOrder v) {y : ℝ} (hy : y ∈ Icc (-1) 1)
    (hvA : AnalyticAt ℝ v y) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) (0,y) ∧
      oddQuadraticInverse v 0 y=y ∧
      (fun z : ℝ×ℝ => oddQuadraticCoordinate v z.1 (oddQuadraticInverse v z.1 z.2))
        =ᶠ[𝓝 (0,y)] Prod.snd := by
  let p : ℝ×ℝ := (0,y)
  let J := fun z : ℝ×ℝ => (z.1,oddQuadraticCoordinate v z.1 z.2)
  have hJ0 : J p=p := by simp [J,p]
  let A := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ ℝ)
    (v y • ContinuousLinearMap.id ℝ ℝ)
  have hJa : AnalyticAt ℝ J p := analyticAt_fst.prod (oddQuadraticCoordinate_analyticAt hvA)
  have hJd : HasFDerivAt J (A : ℝ×ℝ →L[ℝ] ℝ×ℝ) p := by
    have hF : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hS : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have hV := hvA.differentiableAt.hasFDerivAt.comp p hS
    have hTv := hF.mul hV
    have hT2 := hF.mul hF
    have hc : AnalyticAt ℝ (fun x => (1/2)*(deriv v x*v x)) y :=
      analyticAt_const.mul (hvA.deriv.mul hvA)
    have hVd := hc.differentiableAt.hasFDerivAt.comp p hS
    have hQuad := hT2.mul hVd
    have hCalc := hF.prodMk ((hS.add hTv).add hQuad)
    convert hCalc using 1
    ext <;> simp [A,p,ContinuousLinearEquiv.skewProd_apply]
  let E := hJa.contDiffAt.toOpenPartialHomeomorph J hJd (by simp : (⊤:WithTop ℕ∞)≠0)
  have hpS : p∈E.source := hJa.contDiffAt.mem_toOpenPartialHomeomorph_source hJd (by simp)
  have hpT : p∈E.target := by
    have hh : J p ∈ E.target :=
      hJa.contDiffAt.image_mem_toOpenPartialHomeomorph_target hJd (by simp)
    rwa [hJ0] at hh
  have hEp : E.symm p=p := by
    have hh : E.symm (J p)=p := E.left_inv hpS
    rwa [hJ0] at hh
  have hEa : AnalyticAt ℝ E.symm p := by
    have hEa0 : ContDiffAt ℝ ⊤ E.symm (J p) :=
      hJa.contDiffAt.to_localInverse hJd (by simp)
    rw [hJ0] at hEa0
    exact hEa0.analyticAt
  have hpI : (E.symm p).2 ∈ Ioo (-2:ℝ) 2 := by
    rw [hEp]
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hLift : ∀ᶠ z in 𝓝 p, (E.symm z).2 ∈ Ioo (-2:ℝ) 2 :=
    (continuous_snd.continuousAt.comp hEa.continuousAt).preimage_mem_nhds (isOpen_Ioo.mem_nhds hpI)
  have hMono : ∀ᶠ z in 𝓝 p,
      StrictMonoOn (oddQuadraticCoordinate v z.1) (Icc (-2) 2) := by
    have ht : Tendsto (Prod.fst : ℝ×ℝ → ℝ) (𝓝 p) (𝓝 0) := continuous_fst.continuousAt.tendsto
    exact ht.eventually (oddQuadraticCoordinate_eventually_strictMonoOn hvS)
  have hEv : ∀ᶠ z in 𝓝 p, oddQuadraticInverse v z.1 z.2 = (E.symm z).2 ∧
      oddQuadraticCoordinate v z.1 (oddQuadraticInverse v z.1 z.2) = z.2 := by
    filter_upwards [E.open_target.mem_nhds hpT,hLift,hMono] with z hz hzI hzM
    have h := E.right_inv hz
    change J (E.symm z)=z at h
    have hFirst : (E.symm z).1=z.1 := by
      have hh := congrArg (fun u : ℝ×ℝ => u.1) h
      exact hh
    have hSecond : oddQuadraticCoordinate v z.1 (E.symm z).2=z.2 := by
      have h₂ : oddQuadraticCoordinate v (E.symm z).1 (E.symm z).2=z.2 := congrArg Prod.snd h
      rwa [hFirst] at h₂
    have hI : (E.symm z).2 ∈ Icc (-2:ℝ) 2 := Ioo_subset_Icc_self hzI
    have hEq : oddQuadraticInverse v z.1 z.2=(E.symm z).2 := by
      unfold oddQuadraticInverse
      rw [←hSecond]
      exact hzM.injOn.leftInvOn_invFunOn hI
    exact ⟨hEq,hEq.symm ▸ hSecond⟩
  refine ⟨(analyticAt_snd.comp' hEa).congr ?_,?_,hEv.mono (fun _ hz => hz.2)⟩
  · exact hEv.mono (fun _ hz => hz.1.symm)
  · have hEq : (fun z : ℝ×ℝ => oddQuadraticInverse v z.1 z.2) =ᶠ[𝓝 p]
        (fun z : ℝ×ℝ => (E.symm z).2) := hEv.mono (fun _ hz => hz.1)
    exact hEq.eq_of_nhds.trans (congrArg Prod.snd hEp)

#print axioms oddQuadraticCoordinate_odd
#print axioms oddQuadraticCoordinate_eventually_strictMonoOn
#print axioms oddQuadraticInverse_analyticAt

end
end FeigenbaumTangency
