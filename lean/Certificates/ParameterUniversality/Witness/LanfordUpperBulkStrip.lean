import Witness.LanfordInheritedEdge

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The left part of the extended crossing precedes the limiting
inherited root. The raw doubled return is therefore nonzero there,
without needing a new numerical cell at each trial amplitude. -/
theorem LanfordCertifiedPhaseGraph.actual_upper_bulk_strip {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    {G : ℝ → ℝ → ℝ} {c β C : ℝ} (hc : c < 0) (hβ : 0<β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hCtl : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C)
    {d : ℝ} (hd : |d|=1) :
    ∀ᶠ n : ℕ in atTop, ∀ s∈Icc ((2057:ℝ)/5000) (413/1000),
      ¬ IsPeriodicPt (G (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+34)) (0:ℝ) := by
  let I := Icc ((2057:ℝ)/5000) (413/1000)
  have hI : IsCompact I := isCompact_Icc
  have he : I⊆lanfordExtendedCrossing := Icc_subset_Icc_right (by norm_num)
  have hS : I⊆Ioc (0:ℝ) (5/12) := fun s hs =>
    ⟨(by norm_num : (0:ℝ)<2057/5000).trans_le hs.1,hs.2.trans (by norm_num)⟩
  have hlo : lanfordDepth32Low∈lanfordExtendedCrossing := by norm_num [lanfordExtendedCrossing,lanfordDepth32Low]
  obtain ⟨_,_,_,hNeg,_,_,_⟩ := lanford_phase_certified_depth32_bracket hp hNewton g
  have hRef (s : ℝ) (hs : s∈I) : lanfordRealCoeffMap (g.orbit 32 s) 1<0 := by
    have hh : s≤lanfordDepth32Low := hs.2.trans (by norm_num [lanfordDepth32Low])
    exact ((g.extended_endpoint_strictMono hp hNewton).monotoneOn (he hs) hlo hh).trans_lt
      (hNeg.trans_lt (by norm_num))
  obtain ⟨hIt,hPre⟩ := g.actual_moving_itinerary (N:=32) hp hNewton hI hS hc hβ hLocal hPrefix
    (fun j hj s hs => g.extended_reference_windows hp hNewton j hj s (he hs)) d hd
  have hNegActual := (hIt 32 le_rfl).eventually_neg_endpoint hI hRef
  have hEq := g.actual_inherited_edge hp hNewton hc hβ hLocal hPrefix hCtl hd
  filter_upwards [hPre,hNegActual,hEq] with n hn hneg hEqN s hs hPer
  have hi := (hEqN s (he hs)).1 hPer
  have hDen := raw_scale_ne_zero_of_finite_prefix (by omega : 0<n+32)
    (fun j hj => (hn s hs j hj).ne)
  have hZ := hneg s hs
  rw [finite_return_endpoint_raw_ratio hDen.1 hDen.2,
    show n+32+1=n+33 by omega,show realReturnScale _ (n+33)=0 from hi,zero_div] at hZ
  exact lt_irrefl _ hZ

#print axioms LanfordCertifiedPhaseGraph.actual_upper_bulk_strip

end
end FeigenbaumTangency
