import Witness.LanfordSharpLowerEdge
import Witness.LanfordInverseSecant
import Witness.LanfordExtendedPhysicalAmplitude
import Witness.LanfordFiniteDepthSlopeCriterion

namespace FeigenbaumTangency
open Set
noncomputable section

/-- The positive trial amplitude has a Lipschitz bound on the extended
crossing, without an assumption that the phase has a derivative. -/
theorem LanfordCertifiedPhaseGraph.extended_amplitude_lipschitz {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {c : ℝ} (hc : c<0) (hLam : g.lam≤5) :
    ∃ L>0, ∀ x∈lanfordExtendedCrossing, ∀ y∈lanfordExtendedCrossing, x≤y →
      g.trialAmplitude c y-g.trialAmplitude c x≤L*(y-x) := by
  let a := (2057:ℝ)/5000
  let A := g.trialAmplitude c
  let k := g.seedCoord 1
  let B := 2*|k|/|c|
  let L := B/A a
  have ha : a∈Icc (0:ℝ) (5/12) := by norm_num [a]
  have ha0 : 0<a := by norm_num [a]
  have hSub : lanfordExtendedCrossing⊆Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc_left ha.1
  have hk := g.seedSlope_neg hp hN
  obtain ⟨_,hM,_,hPos⟩ := g.trialAmplitude_extended hp hN hc
  have hA : 0<A a := hPos a ha ha0
  have hc' : 0 < |c| := abs_pos.mpr hc.ne
  have hB : 0<B := div_pos (mul_pos (by norm_num) (abs_pos.mpr hk.ne)) hc'
  refine ⟨L, div_pos hB hA,?_⟩
  intro x hx y hy hxy
  have hX := hSub hx
  have hY := hSub hy
  have hAX : A a≤A x := hM.monotoneOn ha hX hx.1
  have hAY : A x≤A y := hM.monotoneOn hX hY hxy
  have hΔ : 0≤A y-A x := sub_nonneg.mpr hAY
  have hSq (z : ℝ) (hz : z∈lanfordExtendedCrossing) : (A z)^2=g.κ (g.seedCoord z)/c := by
    have hz' := hSub hz
    have hSign := ((g.extended_seed_preparation hp hN).2 z hz').2.1 (ha0.trans_le hz.1)
    exact Real.sq_sqrt ((div_pos_of_neg_of_neg hSign.2 hc).le)
  have hL := g.phase_small_lipschitz hp hLam (g.trial_seed_abs_small hX) (g.trial_seed_abs_small hY)
  have hSeed : |g.seedCoord y-g.seedCoord x|=|k| * (y-x) := by
    rw [g.seedCoord_linear y,g.seedCoord_linear x,←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)]
  rw [hSeed] at hL
  have hSD : |(A y)^2-(A x)^2|≤B*(y-x) := by
    rw [hSq x hx,hSq y hy,←sub_div,abs_div]
    exact (div_le_div_of_nonneg_right hL hc'.le).trans_eq (by dsimp only [B]; ring)
  have hLower : A a≤A y+A x := by
    linarith only [hAX,hAY,hA.le]
  have hProd := mul_le_mul_of_nonneg_left hLower hΔ
  have hBounds : (A y-A x)*A a≤B*(y-x) := hProd.trans
    (by rw [show (A y-A x)*(A y+A x)=(A y)^2-(A x)^2 by ring]; exact (le_abs_self _).trans hSD)
  exact ((le_div_iff₀ hA).2 hBounds).trans_eq (by dsimp only [L]; ring)

/-- The limiting endpoint has a positive lower secant slope in the
natural scaled time magnitude. The actual quadratic secant estimate
may therefore be proved in that magnitude instead of differentiating
the change of trial amplitude. -/
theorem LanfordCertifiedPhaseGraph.extended_endpoint_amplitude_slope {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {c : ℝ} (hc : c<0) (hLam : g.lam≤5) :
    ∃ k>0, ∀ x∈lanfordExtendedCrossing, ∀ y∈lanfordExtendedCrossing, x≤y →
      k*(g.trialAmplitude c y-g.trialAmplitude c x)≤
        lanfordRealCoeffMap (g.orbit 32 y) 1-lanfordRealCoeffMap (g.orbit 32 x) 1 := by
  obtain ⟨L,hL,hA⟩ := g.extended_amplitude_lipschitz hp hN hc hLam
  have hC : 0<(2:ℝ)*L := mul_pos (by norm_num) hL
  refine ⟨1/(2*L),div_pos (by norm_num) hC,?_⟩
  intro x hx y hy hxy
  have h := mul_le_mul_of_nonneg_left (hA x hx y hy hxy) (div_nonneg (by norm_num : (0:ℝ)≤1) hC.le)
  refine h.trans ?_
  rw [show (1/(2*L))*(L*(y-x))=(y-x)/2 by field_simp [hL.ne']]
  exact g.extended_endpoint_slope hp hN x hx y hy hxy

#print axioms LanfordCertifiedPhaseGraph.extended_amplitude_lipschitz
#print axioms LanfordCertifiedPhaseGraph.extended_endpoint_amplitude_slope

end
end FeigenbaumTangency
