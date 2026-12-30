import Witness.LanfordFiniteNeutralOrbit
import Witness.LanfordNeutralScaleLift

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

/-- For every sufficiently late depth, an actual time in the strict
amplitude band yields an exact dyadic orbit of the unnormalized
signed map with derivative minus one. -/
theorem raw_neutral_orbits {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hn : lanfordWeightedNewton p=p)
    {G : ℝ→ℝ→ℝ} {c : ℝ} (hc : c<0) (D : LanfordCertifiedNegativeFamily g G c) :
    ∀ᶠ n in atTop, ∃ s∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
      let t := -(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n
      let y := realReturnScale (G t) (n+32)*x
      minimalPeriod (G t) y=2^(n+33) ∧ HasDerivAt ((G t)^[2^(n+33)]) (-1) y := by
  have hSub : trialBand⊆Ioc (0:ℝ) (5/12) := fun _ h =>
    ⟨(by norm_num : (0:ℝ)<14/100).trans_le h.1,h.2.trans (by norm_num)⟩
  have hSub' : trialBand⊆Icc (8923/100000:ℝ) (2057/5000) := by
    apply Icc_subset_Icc <;> norm_num
  have hStep := (lanford_full_bulk_reference.mono hSub' g hp hn).1
  have hPre := (g.actual_moving_itinerary hp hn (N:=32) isCompact_Icc hSub hc D.width_pos
    D.match_local D.local_prefix hStep (-1) (by norm_num)).2
  filter_upwards [actual_finite_neutral_two g hp hn hc D,hPre] with n h hP
  obtain ⟨s,hs,x,hx,hper,hd⟩ := h
  let t := -(g.trialAmplitude c s)*((Real.sqrt g.lam)⁻¹)^n
  have hN (j : ℕ) (hj : j<n+32) : finiteNormalizedTimeReturn G j t 1≠0 := by
    simpa only [neg_one_mul,t] using (hP s (Ioo_subset_Icc_self hs) j hj).ne
  obtain ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=t) (n:=n+32) (by omega) hN
  exact ⟨s,hs,x,hx,neutral_two_scale_lift h0 hS hper hd⟩

/-- Existence for the calibrated signed family, without an assumed
local jet bound or an assumed limiting crossing. -/
theorem exists_signed_finite_neutral_orbits :
    ∃ (G : ℝ→ℝ→ℝ) (lam : ℝ) (A : ℝ→ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      ∀ᶠ n : ℕ in atTop, ∃ s∈Ioo (14/100:ℝ) (16/100), ∃ x∈Ioo (commonLeft:ℝ) (commonRight:ℝ),
        let t := -A s*((Real.sqrt lam)⁻¹)^n
        let y := realReturnScale (G t) (n+32)*x
        minimalPeriod (G t) y=2^(n+33) ∧ HasDerivAt ((G t)^[2^(n+33)]) (-1) y := by
  obtain ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,hΦ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,⟨D⟩⟩ :=
    exists_lanford_certified_negative_family
  exact ⟨oddQuadraticConjugate F v hΦ,g.lam,g.trialAmplitude c,hLo,hHi,
    raw_neutral_orbits g (Metric.ball_subset_closedBall hp) hN hc D⟩

#print axioms raw_neutral_orbits
#print axioms exists_signed_finite_neutral_orbits
end
end FeigenbaumTangency.LanfordFlipBox
