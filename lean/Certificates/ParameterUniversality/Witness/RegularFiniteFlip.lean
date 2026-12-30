import Witness.CycleContactChain

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def RegularFlip (U : ℝ→ℝ→ℝ) (t x : ℝ) : Prop :=
  ∃ X : ℝ→ℝ, X t=x ∧ DifferentiableAt ℝ X t ∧
    (∀ᶠ s in 𝓝 t, U s (U s (X s))=X s) ∧
    (∀ᶠ z in 𝓝 ((t,x):ℝ×ℝ), U z.1 (U z.1 z.2)=z.2 → X z.1=z.2) ∧
    HasDerivAt (fun s => periodTwoSlope U s (X s)) (finiteContact U t x) t ∧
    0<finiteContact U t x

variable {P : ℝ×ℝ→ℝ} {U : ℝ→ℝ→ℝ} {t x : ℝ}

private theorem contact_lift (h : OldSmoothReturnLift P U t)
    (hx : x∈Ioo (-1:ℝ) 1) (hy : U t x∈Ioo (-1:ℝ) 1) :
    finiteContact (fun s y => P (s,y)) t x=finiteContact U t x := by
  let V := fun s y => P (s,y)
  have he (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) : V t =ᶠ[𝓝 u] U t := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hY
    exact h.agrees.self_of_nhds hY
  have hv (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) : timeVelocity V t =ᶠ[𝓝 u] timeVelocity U t := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hY
    exact (show (fun s => V s y) =ᶠ[𝓝 t] fun s => U s y from h.agrees.mono fun _ e => e hY).deriv_eq
  change finiteContact V t x=_
  dsimp only [finiteContact]
  rw [(he _ hx).eq_of_nhds,(he _ hx).deriv_eq,(he _ hy).deriv_eq,
    (he _ hx).deriv.deriv_eq,(he _ hy).deriv.deriv_eq,
    (hv _ hx).eq_of_nhds,(hv _ hy).eq_of_nhds,(hv _ hx).deriv_eq,(hv _ hy).deriv_eq]

private theorem lift_germ (h : OldSmoothReturnLift P U t)
    (hx : x∈Ioo (-1:ℝ) 1) (hy : U t x∈Ioo (-1:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((t,x):ℝ×ℝ), P (z.1,P z)=U z.1 (U z.1 z.2) ∧
      periodTwoSlope (fun s y => P (s,y)) z.1 z.2=periodTwoSlope U z.1 z.2 := by
  have hP : P (t,x)∈Ioo (-1:ℝ) 1 :=
    by rw [show P (t,x)=U t x from h.agrees.self_of_nhds (Ioo_subset_Icc_self hx)]; exact hy
  filter_upwards [(continuous_fst.continuousAt (x:=(t,x))).tendsto.eventually h.agrees,
    (continuous_snd.continuousAt (x:=(t,x))).tendsto.eventually (isOpen_Ioo.mem_nhds hx),
    (h.smooth.continuous.continuousAt (x:=(t,x))).tendsto.eventually (isOpen_Ioo.mem_nhds hP)]
      with z he hz hw
  have hag (u : ℝ) (hu : u∈Ioo (-1:ℝ) 1) :
      (fun y => P (z.1,y)) =ᶠ[𝓝 u] U z.1 := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    exact he hy
  have hEq : P z=U z.1 z.2 := (hag z.2 hz).eq_of_nhds
  constructor
  · exact (hag _ hw).eq_of_nhds.trans (congrArg (U z.1) hEq)
  · unfold periodTwoSlope
    change deriv (fun y => P (z.1,y)) (P z)*deriv (fun y => P (z.1,y)) z.2=_
    rw [(hag _ hw).deriv_eq,(hag _ hz).deriv_eq,hEq]

theorem regular_flip_of_lift (h : OldSmoothReturnLift P U t)
    (hx : x∈Ioo (-1:ℝ) 1) (hy : U t x∈Ioo (-1:ℝ) 1)
    (hfix : U t (U t x)=x) (hflip : periodTwoSlope U t x= -1)
    (hpos : 0<finiteContact U t x) : RegularFlip U t x := by
  let R := fun z : ℝ×ℝ => P (z.1,P z)
  have hR : ContDiff ℝ shapeSmoothOrder R := h.smooth.comp (contDiff_fst.prodMk h.smooth)
  have hn := lift_germ h hx hy
  have h0 : R (t,x)=x := hn.self_of_nhds.1.trans hfix
  have h1 := hn.self_of_nhds.2.trans hflip
  have hF : ContDiff ℝ shapeSmoothOrder (fun y => P (t,y)) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hD := hF.differentiable (by simp [shapeSmoothOrder])
  have hflip' : planePartial (0,1) R (t,x)= -1 := by
    have hd : deriv (fun y => R (t,y)) x=planePartial (0,1) R (t,x) := by
      simpa only [iteratedDeriv_one,iterate_one] using spaceSlice_iteratedDeriv_eq_planePartial hR 1 t x
    rw [←hd]
    change deriv ((fun y => P (t,y)) ∘ (fun y => P (t,y))) x= -1
    rw [deriv_comp x (hD _) (hD x)]
    exact h1
  obtain ⟨X,hX,hY,huniq,hder,_⟩ := local_flip_multiplier_criterion hR h0 hflip'
  have hnear : Tendsto (fun s => (s,X s)) (𝓝 t) (𝓝 (t,x)) := by
    rw [←hX]
    exact continuousAt_id.prodMk hder.continuousAt
  refine ⟨X,hX,hder.differentiableAt,?_,?_,?_,hpos⟩
  · filter_upwards [hnear.eventually hn,hY] with s hs he
    exact hs.1.symm.trans he
  · filter_upwards [hn,huniq] with z hz hu he
    exact hu.mp (hz.1.trans he)
  · have hh := implicit_multiplier_derivative h.smooth hder hY (by rw [hX]; exact h1)
    rw [hX,contact_lift h hx hy] at hh
    exact hh.congr_of_eventuallyEq ((hnear.eventually hn).mono fun s hs => hs.2.symm)

#print axioms regular_flip_of_lift
end
end FeigenbaumTangency.LanfordFlipBox
