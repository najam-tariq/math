import NT.DynamicalSystems.InformationDimension.BakerErgodic
import NT.DynamicalSystems.InformationDimension.OrbitWindows

open Set Filter Real MeasureTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section

namespace Strips

variable (B : Strips)

theorem stableCode_continuous : Continuous B.stableCode := by
  apply Metric.continuous_iff'.mpr
  intro a ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one B.ratio_pos.le B.ratio_lt_one
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show 0<ε/2 by positivity))).exists
  let U := ⋂ i : Fin m, (fun x : Address => x i) ⁻¹' {a i}
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    (isOpen_discrete {a i}).preimage (continuous_apply i.val))
  have ha : a ∈ U := by simp [U]
  filter_upwards [hU.mem_nhds ha] with x hx
  have hp : prefixWord m x=prefixWord m a := by
    apply prefixWord_congr
    intro i hi
    exact mem_iInter.mp hx (⟨i,hi⟩ : Fin m)
  have h₁ := B.stable_prefix_error x m
  have h₂ := B.stable_prefix_error a m
  rw [hp] at h₁
  have h := dist_triangle (B.stableCode x) (B.mapWord (prefixWord m a) 0) (B.stableCode a)
  rw [Real.dist_eq,Real.dist_eq,dist_comm (B.mapWord _ 0),Real.dist_eq] at h
  have hm' : B.ratio^m < ε/2 := hm
  rw [Real.dist_eq]
  linarith only [h,h₁,h₂,hm']

def annularAttractor : Set ℂ :=
  polarPoint '' (range B.stableCode ×ˢ Icc (0:ℝ) 1)

theorem annularAttractor_compact : IsCompact B.annularAttractor :=
  ((isCompact_range B.stableCode_continuous).prod isCompact_Icc).image polarPoint_continuous

theorem annularAttractor_image :
    B.annularAttractor = polarPoint '' (range B.stableCode ×ˢ phasePeriod) := by
  apply Set.Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    by_cases h : x.2=1
    · refine ⟨(x.1,0),⟨hx.1,by norm_num [phasePeriod]⟩,?_⟩
      change annularPoint x.1 0=annularPoint x.1 x.2
      rw [h,annularPoint,annularPoint,show (1:ℝ)=0+1 by simp,ray_period_one]
    · exact ⟨x,⟨hx.1,⟨hx.2.1,lt_of_le_of_ne hx.2.2 h⟩⟩,rfl⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx.1,⟨hx.2.1,hx.2.2.le⟩⟩,rfl⟩

theorem annularLaw_supported_on_attractor : B.annularLaw B.annularAttractor=1 := by
  rw [B.annularLaw_from_addressLaw,← chartLaw,
    Measure.map_apply B.codedPoint_measurable B.annularAttractor_compact.isClosed.measurableSet]
  have ha : ∀ᵐ z ∂B.chartLaw, B.codedPoint z ∈ B.annularAttractor := by
    filter_upwards [B.chartMeasure_phase_ae] with z hz
    rw [B.annularAttractor_image]
    exact ⟨(B.stableCode z.1,z.2),⟨⟨z.1,rfl⟩,hz⟩,rfl⟩
  have he : B.codedPoint ⁻¹' B.annularAttractor =ᵐ[B.chartLaw] univ :=
    ha.mono (fun z hz => propext (show z ∈ B.codedPoint ⁻¹' B.annularAttractor ↔ z∈univ from
      ⟨fun _ => mem_univ _,fun _ => hz⟩))
  rw [measure_congr he,measure_univ]

namespace InteriorPlacement

variable {B}

theorem annularAttractor_invariant (H : B.InteriorPlacement) :
    H.planarBaker '' B.annularAttractor = B.annularAttractor := by
  rw [B.annularAttractor_image]
  apply Set.Subset.antisymm
  · rintro u ⟨_,⟨z,⟨⟨a,ha⟩,hz⟩,rfl⟩,rfl⟩
    have htr : z ∈ halfOpenTrap := ⟨ha ▸ H.codedStable_halfOpen a,hz⟩
    change H.planarBaker (annularPoint z.1 z.2) ∈ _
    rw [H.planarBaker_on_trap htr]
    refine ⟨B.chartStep z,⟨?_,B.param.phaseAdvance_mem hz⟩,rfl⟩
    refine ⟨prependDigit (B.param.phaseBranch z.2) a,?_⟩
    rw [B.stableCode_prepend]
    change B.offset (B.param.phaseBranch z.2)+B.scale (B.param.phaseBranch z.2)*B.stableCode a =
      B.offset (B.param.phaseBranch z.2)+B.scale (B.param.phaseBranch z.2)*z.1
    rw [ha]
  · rintro u ⟨z,⟨⟨a,ha⟩,hz⟩,rfl⟩
    let b := a 0
    let v := (B.stableCode (tailAddress 1 a),B.param.phaseInsert b z.2)
    have hvθ : v.2 ∈ phasePeriod := B.param.phaseInsert_mem b hz
    have hv : v ∈ halfOpenTrap := ⟨H.codedStable_halfOpen _,hvθ⟩
    have hvz : B.chartStep v=z := by
      refine Prod.ext ?_ (B.param.phaseAdvance_insert b hz)
      change B.offset (B.param.phaseBranch (B.param.phaseInsert b z.2))+
        B.scale (B.param.phaseBranch (B.param.phaseInsert b z.2))*B.stableCode (tailAddress 1 a) = z.1
      rw [B.param.phaseBranch_insert b hz,← ha]
      exact (B.stableCode_decomp 1 a).symm
    refine ⟨polarPoint v,⟨v,⟨⟨tailAddress 1 a,rfl⟩,hvθ⟩,rfl⟩,?_⟩
    change H.planarBaker (annularPoint v.1 v.2) = polarPoint z
    rw [H.planarBaker_on_trap hv,hvz]
    rfl

theorem annularAttractor_attracts (H : B.InteriorPlacement) {z : ℝ × ℝ}
    (hz : z ∈ halfOpenTrap) :
    Tendsto (fun n => Metric.infDist ((H.planarBaker^[n]) (polarPoint z)) B.annularAttractor)
      atTop (𝓝 0) := by
  let a : Address := fun _ => false
  let u := (B.stableCode a,z.2)
  have hu : u ∈ halfOpenTrap := ⟨H.codedStable_halfOpen a,hz.2⟩
  have huA : polarPoint u ∈ B.annularAttractor := by
    rw [B.annularAttractor_image]
    exact ⟨u,⟨⟨a,rfl⟩,hz.2⟩,rfl⟩
  have huAt (n : ℕ) : (H.planarBaker^[n]) (polarPoint u) ∈ B.annularAttractor := by
    induction n with
    | zero => exact huA
    | succ n ih =>
      rw [Function.iterate_succ_apply',← H.annularAttractor_invariant]
      exact ⟨_,ih,rfl⟩
  have ht := B.chartStep_tendsto_stable_shadow (u := z) (v := u) rfl
  apply squeeze_zero (fun _ => Metric.infDist_nonneg) _ ht
  intro n
  apply (Metric.infDist_le_dist_of_mem (huAt n)).trans
  rw [H.planarBaker_iterate_on_trap hz,H.planarBaker_iterate_on_trap hu]
  have hθ := (B.chartStep_shadowing (u := z) (v := u) rfl n).1
  rw [dist_eq_norm]
  unfold polarPoint annularPoint
  rw [hθ]
  rw [← sub_mul,norm_mul,ray_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  ring_nf <;> exact le_rfl

#print axioms annularAttractor_compact
#print axioms annularAttractor_invariant

end InteriorPlacement
end Strips
end
end FOY
