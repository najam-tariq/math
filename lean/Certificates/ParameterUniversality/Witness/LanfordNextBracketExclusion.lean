import Witness.LanfordExtendedCrossingComplete
import Witness.LanfordActualRawShell

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A locally positive limiting endpoint has a uniformly positive
actual counterpart on a compact trial interval. -/
theorem OldParamMovingLimit.eventually_pos_endpoint {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hPos : ∀ s∈I, 0<G s 1) :
    ∀ᶠ n in atTop, ∀ s∈I, 0<Fs n s 1 := by
  have hNeg : OldParamMovingLimit I (fun n s x => -Fs n s x) (fun s x => -G s x) := by
    intro s hs x hx hx₀ ns ss xs hn hss hxs
    exact (h s hs x hx hx₀ ns ss xs hn hss hxs).neg
  simpa only [neg_lt_zero] using hNeg.eventually_neg_endpoint hI (fun s hs => neg_lt_zero.mpr (hPos s hs))

/-- At the lower edge of the bulk shell there are no raw period
2^(n+34) returns of the same analytic family. The proof compares
exactly the same time at the next depth, where the endpoint is
uniformly positive beyond the right edge of the next bracket. -/
theorem LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    {d : ℝ} (hd : |d|=1) :
    ∀ᶠ n : ℕ in atTop, ∀ s∈Icc (g.previousAmplitude lanfordDepth32High) ((8904:ℝ)/100000),
      ¬ IsPeriodicPt (G (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+34)) (0:ℝ) := by
  let I := Icc lanfordDepth32High ((5:ℝ)/12)
  let T := fun (n : ℕ) (s : ℝ) => d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n
  have hI : IsCompact I := isCompact_Icc
  have hSub : I ⊆ Ioc (0:ℝ) (5/12) := fun s hs =>
    ⟨(by norm_num [lanfordDepth32High] : 0<lanfordDepth32High).trans_le hs.1,hs.2⟩
  have hExt : I ⊆ lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32High])
  have hIt := g.actual_moving_itinerary (N:=32) hp hNewton hI hSub hc hβ hLocal hPrefix
    (fun j hj s hs => g.extended_reference_windows hp hNewton j hj s (hExt hs)) d hd
  have hP : ∀ᶠ n : ℕ in atTop, ∀ s∈I, 0<finiteNormalizedTimeReturn G (n+32) (T n s) 1 :=
    (hIt.1 32 le_rfl).eventually_pos_endpoint hI (fun s hs =>
      (by norm_num : (0:ℝ)<1/10^8).trans_le (g.next_bracket_extension_positive hp hNewton s hs))
  have hNo : ∀ᶠ n in atTop, ∀ s∈I, ¬ IsPeriodicPt (G (T n s)) (2^(n+33)) (0:ℝ) := by
    filter_upwards [hP,hIt.2] with n hpN hPre s hs hPer
    have hDen := raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=T n s) (n:=n+32)
      (by omega) (fun j hj => (hPre s hs j hj).ne)
    have hRaw : realReturnScale (G (T n s)) (n+32+1)=0 := by
      rw [show n+32+1=n+33 by omega]
      exact hPer
    have hz := hpN s hs
    rw [finite_return_endpoint_raw_ratio hDen.1 hDen.2,hRaw,zero_div] at hz
    exact (lt_irrefl _ hz).elim
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hNo] with n hn x hx
  obtain ⟨s,hs,_,_,hTime⟩ := (g.next_bracket_seam_extended hp hNewton hLo hHi).2.2 x hx
  change ¬ IsPeriodicPt (G (T n x)) (2^(n+34)) (0:ℝ)
  rw [show T n x=T (n+1) s from hTime c d n,show n+34=n+1+33 by omega]
  exact hn s hs

/-- The original endpoint is a subinterval of the extended exclusion. -/
theorem LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    {d : ℝ} (hd : |d|=1) :
    ∀ᶠ n : ℕ in atTop, ∀ s∈Icc (g.previousAmplitude lanfordDepth32High) ((89:ℝ)/1000),
      ¬ IsPeriodicPt (G (d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+34)) (0:ℝ) := by
  filter_upwards [g.actual_next_bracket_exclusion_extended hp hNewton hLo hHi hc hβ hLocal hPrefix hd]
    with n hn s hs
  exact hn s ⟨hs.1,hs.2.trans (by norm_num)⟩

#print axioms OldParamMovingLimit.eventually_pos_endpoint
#print axioms LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion_extended
#print axioms LanfordCertifiedPhaseGraph.actual_next_bracket_exclusion

end
end FeigenbaumTangency
