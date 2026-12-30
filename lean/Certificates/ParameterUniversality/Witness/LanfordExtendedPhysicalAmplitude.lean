import Witness.LanfordAdjacentPhase
import Witness.LanfordActualPhysicalCenters

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Monotonicity and continuity of the trial amplitude on the full
seed interval used for the two edges and all intervening cells. -/
theorem LanfordCertifiedPhaseGraph.trialAmplitude_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    {c : ℝ} (hc : c<0) :
    let J := Icc (0:ℝ) (5/12)
    ContinuousOn (g.trialAmplitude c) J ∧ StrictMonoOn (g.trialAmplitude c) J ∧
      (g.trialAmplitude c 0=0) ∧ (∀ s∈J, 0<s → 0<g.trialAmplitude c s) := by
  let J := Icc (0:ℝ) (5/12)
  have hDom := (g.extended_seed_preparation hp hN).2
  have hMap : MapsTo g.seedCoord J (Icc (-lanfordPhaseRadius) lanfordPhaseRadius) :=
    fun s hs => abs_le.mp (hDom s hs).1
  have hLin : Continuous g.seedCoord := by
    rw [show g.seedCoord=(fun s => g.seedCoord 1*s) from funext g.seedCoord_linear]
    exact continuous_const.mul continuous_id
  have hOrigin : g.seedCoord 0=0 := by rw [g.seedCoord_linear,mul_zero]
  have hκ : g.κ 0=0 := by
    have h := (hDom 0 (by norm_num [J])).1
    rw [hOrigin] at h
    have hh := g.phase_quad 0 h
    rw [sub_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,abs_nonpos_iff] at hh
    exact hh
  have hk := g.seedSlope_neg hp hN
  have hPositive (s : ℝ) (hs : s∈J) (hs0 : 0<s) : 0 < g.κ (g.seedCoord s)/c :=
    div_pos_of_neg_of_neg ((hDom s hs).2.1 hs0).2 hc
  refine ⟨((g.phase_continuous.comp hLin.continuousOn hMap).div_const c).sqrt,?_,?_,?_⟩
  · intro s hs t ht hst
    have hSig : g.seedCoord t<g.seedCoord s := by
      rw [g.seedCoord_linear t,g.seedCoord_linear s]
      exact mul_lt_mul_of_neg_left hst hk
    have hPhase := g.phase_strictMono (hMap ht) (hMap hs) hSig
    have hCut : g.κ (g.seedCoord s)/c < g.κ (g.seedCoord t)/c := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hPhase (inv_lt_zero.mpr hc)
    have hsG : 0≤g.κ (g.seedCoord s)/c := by
      rcases eq_or_lt_of_le hs.1 with hs' | hs'
      · simp [←hs',hOrigin,hκ]
      · exact (hPositive s hs hs').le
    exact Real.sqrt_lt_sqrt hsG hCut
  · simp [LanfordCertifiedPhaseGraph.trialAmplitude,hOrigin,hκ]
  · exact fun s hs hs0 => Real.sqrt_pos.2 (hPositive s hs hs0)

/-- The same negative-time scaled amplitude parametrizes every
physical multiplier between the endpoint multipliers. -/
theorem LanfordCertifiedPhaseGraph.negative_multiplier_image {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {c pStar eps l u : ℝ}
    (hc : c<0) (hpStar : 0<pStar) (heps : 0<eps)
    (hl : 0≤l) (hu : u≤(5:ℝ)/12) (hlu : l≤u) (n : ℕ) :
    let m := fun s => physicalParameter pStar eps
      (-g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)
    StrictAntiOn m (Icc l u) ∧ m '' (Icc l u)=Icc (m u) (m l) := by
  let r := (Real.sqrt g.lam)⁻¹
  let t := fun s => -g.trialAmplitude c s*r^n
  let m := fun s => physicalParameter pStar eps (t s)
  have hlam : 0<g.lam := by linarith only [g.lam_lower]
  have hPow : 0<r^n := pow_pos (inv_pos.mpr (Real.sqrt_pos_of_pos hlam)) _
  have hSub : Icc l u⊆Icc (0:ℝ) (5/12) := Icc_subset_Icc hl hu
  obtain ⟨hC,hMono,_,_⟩ := g.trialAmplitude_extended hp hN hc
  have hPhysical := physicalParameter_strictMono hpStar heps
  have hA : StrictAntiOn m (Icc l u) := by
    intro x hx y hy hxy
    exact hPhysical (mul_lt_mul_of_pos_right (neg_lt_neg (hMono (hSub hx) (hSub hy) hxy)) hPow)
  have hm : ContinuousOn m (Icc l u) :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_id.div_const eps)))).comp_continuousOn
      ((hC.mono hSub).neg.mul_const _)
  refine ⟨hA,Subset.antisymm ?_ (intermediate_value_Icc' hlu hm)⟩
  rintro z ⟨s,hs,rfl⟩
  exact ⟨hA.antitoneOn hs (right_mem_Icc.mpr hlu) hs.2,
    hA.antitoneOn (left_mem_Icc.mpr hlu) hs hs.1⟩

#print axioms LanfordCertifiedPhaseGraph.trialAmplitude_extended
#print axioms LanfordCertifiedPhaseGraph.negative_multiplier_image

end
end FeigenbaumTangency
