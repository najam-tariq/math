import NT.DynamicalSystems.BasinCrisis.ReferenceQuarterAttraction
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightStatistics

namespace BasinCrisis

open Set Filter Function Real
open scoped Topology BasinCrisis

noncomputable section

theorem referenceQuarter_circle_attracts {δ ν ρ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/8) (hρ : ρ∈Ioo (-(1/4:ℝ)) 0)
    (hFix : referenceAngleLift δ ν (1/4) ρ=ρ)
    (θ : Circle) (hθ : θ≠(ρ:Circle)) :
    Tendsto (fun n : ℕ => ((angle δ ν quarter)^[n]) θ) atTop (𝓝 (((1/2-ρ:ℝ)):Circle)) := by
  letI : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
  let J := AddCircle.equivIco (1:ℝ) ρ
  let y : ℝ := (J θ).val
  have hy : (y:Circle)=θ := J.symm_apply_apply θ
  have hy' : y∈Ioo ρ (ρ+1) := ⟨lt_of_le_of_ne (J θ).2.1 (fun h => hθ (by rw [←hy,←h])),(J θ).2.2⟩
  have h := referenceQuarter_lift_attracts hδ hδ' (by linarith only [hρ.1]) hρ.2 hFix hy'
  have hSemi : Semiconj (fun x : ℝ => (x:Circle)) (referenceAngleLift δ ν (1/4)) (angle δ ν quarter) :=
    fun x => referenceAngleLift_projects δ ν (1/4) x
  have ht := (AddCircle.continuous_mk' (p:=1)).continuousAt.tendsto.comp h
  have ht' : Tendsto (fun n : ℕ => ((((referenceAngleLift δ ν (1/4))^[n]) y):Circle))
      atTop (𝓝 (((1/2-ρ:ℝ)):Circle)) := ht
  refine ht'.congr fun n => ?_
  exact (hSemi.iterate_right n y).trans (congrArg (fun z => ((angle δ ν quarter)^[n]) z) hy)

/-- At the fixed quarter base coordinate there is one interior
height fixed point; every height in the upper band tends to it. -/
theorem referenceQuarter_height_attracts {ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) :
    ∃ z₀∈Ioo (0:ℝ) highTop, realHeight ε η μ quarter z₀=z₀ ∧
      ∀ z∈Icc (0:ℝ) highTop, Tendsto (fun n : ℕ => ((realHeight ε η μ quarter)^[n]) z)
        atTop (𝓝 z₀) := by
  let f := realHeight ε η μ quarter
  have hf : Continuous f := by
    unfold f realHeight
    exact (continuous_id.sub (continuous_const.mul (radial_contDiff 0).continuous)).add continuous_const
  have hMono : MonotoneOn f (Icc (0:ℝ) highTop) :=
    (height_strict_mono P.positive_step.le hεB hB₀ η μ quarter).monotoneOn.mono
      (Icc_subset_Icc (by norm_num) (by norm_num))
  have hLow : 0<f 0 := by
    simp only [f,realHeight,radial_zero,mul_zero,sub_zero,zero_add,forcing,cos1_quarter,mul_one]
    exact mul_pos P.positive_step (sub_pos.mpr (hμ.trans_lt P.positive_forcing))
  have hUp : f highTop<highTop :=
    P.upper_endpoint_inward_of_bound (abs_le.mp hμρ).1 P.high_inward quarter
  have hg : Continuous (fun z : ℝ => f z-z) := hf.sub continuous_id
  have hTop : (0:ℝ)≤highTop := by norm_num
  obtain ⟨z₀,hz₀,hFix⟩ := intermediate_value_Icc' hTop hg.continuousOn
    (show (0:ℝ)∈Icc (f highTop-highTop) (f 0-0) from ⟨sub_nonpos.mpr hUp.le,by simpa using hLow.le⟩)
  change f z₀-z₀=0 at hFix
  have hFix' : f z₀=z₀ := sub_eq_zero.mp hFix
  have hInterior : z₀∈Ioo (0:ℝ) highTop := by
    refine ⟨lt_of_le_of_ne hz₀.1 ?_,lt_of_le_of_ne hz₀.2 ?_⟩
    · intro he
      rw [←he] at hFix'
      exact hLow.ne' hFix'
    · intro he
      rw [he] at hFix'
      exact hUp.ne hFix'
  have hMap : MapsTo f (Icc (0:ℝ) highTop) (Icc (0:ℝ) highTop) := fun y hy =>
    ⟨hLow.le.trans (hMono ⟨le_rfl,hTop⟩ hy hy.1),
     (hMono hy ⟨hTop,le_rfl⟩ hy.2).trans hUp.le⟩
  have hRadial : StrictMonoOn radial (Icc (0:ℝ) highTop) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (radial_contDiff 0).continuous.continuousOn
    intro z hz
    rw [interior_Icc] at hz
    exact hz.1.trans_le (radial_deriv_lower_on_upper (Ioo_subset_Icc_self hz))
  refine ⟨z₀,hInterior,hFix',fun z hz => ?_⟩
  refine monotone_interval_iterate_tendsto hf hMap hMono (fun y hy hy' => ?_) hz
  apply hRadial.injOn hy hz₀
  have he : ε*radial y=ε*radial z₀ := by
    unfold f realHeight at hy' hFix'
    linarith only [hy',hFix']
  exact mul_left_cancel₀ P.positive_step.ne' he

set_option maxHeartbeats 1600000 in
/-- For the reference map a phase off the repeller on the
quarter sheet converges to one common fixed point in the
upper band, for every initial height in that band. -/
theorem referenceQuarter_sheet_attracts {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hεB : ε*B₀<1)
    (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) {rep : ℝ} (hRep : rep∈Ioo (-(1/4:ℝ)) 0)
    (hFix : referenceAngleLift δ ν (1/4) rep=rep) (k : ℕ) :
    ∃ z₀∈Ioo (0:ℝ) highTop,
      ∀ (θ : Circle) (z : ℝ), θ≠(rep:Circle) → z∈Icc 0 highTop →
      Tendsto (fun n : ℕ => ((reference k δ ν ε η μ)^[n]) (quarter,θ,z))
        atTop (𝓝 (quarter,((1/2-rep:ℝ):Circle),z₀)) := by
  obtain ⟨z₀,hz₀,_,hHeight⟩ := referenceQuarter_height_attracts P hεB hB₀ hμ hμρ
  refine ⟨z₀,hz₀,fun θ z hθ hz => ?_⟩
  let A := angle δ ν quarter
  let Z := realHeight ε η μ quarter
  have hIter (n : ℕ) : ((reference k δ ν ε η μ)^[n]) (quarter,θ,z)=
      (quarter,((A^[n]) θ),((Z^[n]) z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,reference,iterate_succ_apply',iterate_succ_apply',quarter_fixed]
  have hA := referenceQuarter_circle_attracts hδ hδ' hRep hFix θ hθ
  simpa only [hIter] using (tendsto_const_nhds (x:=quarter)).prodMk_nhds (hA.prodMk_nhds (hHeight z hz))

set_option maxHeartbeats 1300000 in
/-- For the explicit reference all length-two plaques obeying
the angular slope bound have an interior point converging to
the same quarter-sheet fixed point. The second branch is taken
on the first iterate when the first phase is near the repeller. -/
theorem reference_long_plaque_reaches_quarter
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ≤0) (hμρ : |μ|≤ρ) (k : ℕ) (hk : 321≤k) :
    ∃ s∈openSlab 0 highTop, reference k δ ν ε η μ s=s ∧
      ∀ (a : ℝ) (θ : ℝ→Circle) (z : ℝ→ℝ),
        (∀ t∈Icc a (a+2), z t∈Icc 0 highTop) →
        (∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), dist (θ x) (θ y)≤(δ/320)*|x-y|) →
        ∃ u∈Ioo a (a+2),
          Tendsto (fun n : ℕ => ((reference k δ ν ε η μ)^[n]) ((u:Circle),θ u,z u))
            atTop (𝓝 s) := by
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  obtain ⟨rep,hRep,hSin,hCos,hFix,hOpp⟩ := quarter_repelling_phase hδ hν₀ hν'
  let F := reference k δ ν ε η μ
  obtain ⟨z₀,hz₀,hAtt⟩ := referenceQuarter_sheet_attracts P hδ hδ' hεB hB₀ hμ hμρ hRep hFix k
  let s : State := (quarter,((1/2-rep:ℝ):Circle),z₀)
  have hCircleNe : (((1/2-rep:ℝ)):Circle)≠(rep:Circle) := by
    intro he
    have hDiff : (((1/2-rep-rep:ℝ)):Circle)=0 := by
      rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp hDiff
    have h₁ : (0:ℝ)<1/2-rep-rep := by linarith only [hRep.2]
    have h₂ : (1/2-rep-rep:ℝ)<1 := by linarith only [hRep.1]
    rw [zsmul_eq_mul,mul_one] at hj
    have hj₁ : (0:ℤ)<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith only [h₁,hj])
    have hj₂ : j<(1:ℤ) := by exact_mod_cast (show (j:ℝ)<(1:ℝ) by linarith only [h₂,hj])
    omega
  have hFs : F s=s := by
    have ht := hAtt _ _ hCircleNe (Ioo_subset_Icc_self hz₀)
    have h₁ := ((reference_continuous k δ ν ε η μ).continuousAt.tendsto.comp ht)
    have h₂ := ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h₁ (by simpa only [Function.comp_def,iterate_succ_apply'] using h₂)
  refine ⟨s,hz₀,hFs,fun a θ z hz hSlope => ?_⟩
  obtain ⟨u,v,hu,hv,huQ,hvQ,hCase⟩ :=
    reference_two_branch_phase_margin_at hδ hδ' hν hν' rep hOpp k hk a θ hSlope
  rcases hCase with h|h
  · refine ⟨u,hu,?_⟩
    rw [huQ]
    apply hAtt _ _ _ (hz u (Ioo_subset_Icc_self hu))
    intro he
    rw [he,dist_self] at h
    linarith only [h,hν₀]
  · refine ⟨v,hv,?_⟩
    let y : State := ((v:Circle),θ v,z v)
    have hBase : (F y).1=quarter := hvQ
    have hHeight : (F y).2.2∈Icc 0 highTop :=
      reference_precritical_band_forward P hμ hμρ (hz v (Ioo_subset_Icc_self hv))
    have hAngle : (F y).2.1≠(rep:Circle) := by
      intro he
      change angle δ ν (v:Circle) (θ v)=(rep:Circle) at he
      rw [he,dist_self] at h
      linarith only [h,hν₀]
    have hAtt' : Tendsto (fun n : ℕ => (F^[n]) (F y)) atTop (𝓝 s) := by
      have he : F y=(quarter,(F y).2.1,(F y).2.2) := Prod.ext hBase rfl
      rw [he]
      exact hAtt _ _ hAngle hHeight
    apply (tendsto_add_atTop_iff_nat (f:=fun n => (F^[n]) y) 1).mp
    simpa only [iterate_succ_apply] using hAtt'

#print axioms referenceQuarter_circle_attracts
#print axioms referenceQuarter_height_attracts
#print axioms referenceQuarter_sheet_attracts
#print axioms reference_long_plaque_reaches_quarter

end
end BasinCrisis
