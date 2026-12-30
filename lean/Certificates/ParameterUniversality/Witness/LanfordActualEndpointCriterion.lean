import Witness.LanfordAmplitudeSlope
import Witness.LanfordActualRawShell
import Witness.LanfordOneSidedSlope

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology NNReal
noncomputable section

def lanfordScaledNegativeEndpoint (G : ℝ → ℝ → ℝ) (lam : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  finiteNormalizedTimeReturn G (n+32) (-a*((Real.sqrt lam)⁻¹)^n) 1

private theorem endpoint_continuous_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) :
    ContinuousOn (fun s => lanfordRealCoeffMap (g.orbit 32 s) 1) lanfordExtendedCrossing := by
  let E := (LanfordGrid.ExtendedCrossing.err 12:ℝ)/(LanfordGrid.unit:ℝ)
  let v := LanfordGrid.Point.weightedRow (LanfordGrid.ExtendedCrossing.vector 12)
  let K : ℝ≥0 := ⟨(|E|+‖v‖)/10,by positivity⟩
  apply (show LipschitzOnWith K (fun s => lanfordRealCoeffMap (g.orbit 32 s) 1)
    lanfordExtendedCrossing from ?_).continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h := (g.extended_crossing_chords hp hN 12 le_rfl).2 y hy x hx
  rw [show (12:ℕ)+20=32 by decide] at h
  have h' : ‖g.orbit 32 x-g.orbit 32 y‖≤(|E|+‖v‖) * |x-y| := by
    have hh := norm_add_le (g.orbit 32 x-g.orbit 32 y-(x-y) • v) ((x-y) • v)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at hh
    have he := mul_le_mul_of_nonneg_right (le_abs_self E) (abs_nonneg (x-y))
    change ‖g.orbit 32 x-g.orbit 32 y-(x-y) • v‖≤E*|x-y| at h
    nlinarith only [h,hh,he]
  have h0 := (wiener_abs_coeff_le (g.orbit 32 x-g.orbit 32 y) 0).trans h'
  change |g.orbit 32 x 0-g.orbit 32 y 0|≤_ at h0
  rw [Real.dist_eq,Real.dist_eq,lanfordRealCoeffMap_endpoint,lanfordRealCoeffMap_endpoint]
  rw [show 1-g.orbit 32 x 0/10-(1-g.orbit 32 y 0/10)=
        -(g.orbit 32 x 0-g.orbit 32 y 0)/10 by ring,
        abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  exact (div_le_div_of_nonneg_right h0 (by norm_num)).trans_eq (by
    change (|E|+‖v‖)*|x-y|/10=((|E|+‖v‖)/10) * |x-y|
    ring)

/-- The finite-depth monotonicity criterion for the actual matched
family. Either a two-sided quadratic remainder or an upper curvature
bound in scaled-time magnitude gives the required strict lower slope. -/
theorem LanfordCertifiedPhaseGraph.actual_negative_endpoint_mono_of_time_control {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (hLam : g.lam≤5)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    {M : ℝ} (hM : 0≤M)
    (hControl : (∀ᶠ n : ℕ in atTop, ∀ x∈Icc (g.trialAmplitude c lanfordDepth32Low)
        (g.trialAmplitude c lanfordDepth32High), ∃ D : ℝ,
      ∀ y∈Icc (g.trialAmplitude c lanfordDepth32Low) (g.trialAmplitude c (5/12)),
        |lanfordScaledNegativeEndpoint G g.lam n y-lanfordScaledNegativeEndpoint G g.lam n x-
          D*(y-x)|≤M*(y-x)^2) ∨
      (∀ᶠ n : ℕ in atTop, ConcaveOn ℝ
        (Icc (g.trialAmplitude c lanfordDepth32Low) (g.trialAmplitude c (5/12)))
        (fun x => lanfordScaledNegativeEndpoint G g.lam n x-M*x^2))) :
    ∀ᶠ n : ℕ in atTop,
      StrictMonoOn (fun s => lanfordScaledNegativeEndpoint G g.lam n (g.trialAmplitude c s))
        lanfordTrialBracket := by
  let A := g.trialAmplitude c
  let I := Icc lanfordDepth32Low ((5:ℝ)/12)
  let l := A lanfordDepth32Low
  let h := A lanfordDepth32High
  let b := A (5/12)
  let J := Icc l b
  let H := lanfordScaledNegativeEndpoint G g.lam
  let Z := fun s => lanfordRealCoeffMap (g.orbit 32 s) 1
  have hI : IsCompact I := isCompact_Icc
  have hll : lanfordDepth32Low≤(5:ℝ)/12 := by norm_num [lanfordDepth32Low]
  have hie : I⊆lanfordExtendedCrossing := Icc_subset_Icc_left (by norm_num [lanfordDepth32Low])
  have hip : I⊆Ioc (0:ℝ) (5/12) := fun x hx =>
    ⟨(by norm_num [lanfordDepth32Low] : 0<lanfordDepth32Low).trans_le hx.1,hx.2⟩
  have hDom : I⊆Icc (0:ℝ) (5/12) := fun x hx => Ioc_subset_Icc_self (hip hx)
  have hHigh : lanfordDepth32High∈Icc (0:ℝ) (5/12) := by norm_num [lanfordDepth32High]
  obtain ⟨hAC,hAM,_,_⟩ := g.trialAmplitude_extended hp hNewton hc
  have hb : h<b := hAM hHigh (by norm_num) (by norm_num [lanfordDepth32High])
  have hImage (t : ℝ) (ht : t∈J) : ∃ s∈I, A s=t :=
    intermediate_value_Icc hll (hAC.mono hDom) ht
  let pre := fun t : ℝ => if ht : t∈J then (hImage t ht).choose else lanfordDepth32Low
  have hPre (t : ℝ) (ht : t∈J) : pre t∈I ∧ A (pre t)=t := by
    simpa only [pre,dif_pos ht] using (hImage t ht).choose_spec
  let Z' := fun a => Z (pre a)
  have hIt := g.actual_moving_itinerary (N:=32) hp hNewton hI hip hc hβ hLocal hPrefix
    (fun j hj s hs => g.extended_reference_windows hp hNewton j hj s (hie hs)) (-1) (by norm_num)
  have hApprox : ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, |H n (A s)-Z s|≤ε := by
    intro ε hε
    have hh := (hIt.1 32 le_rfl).uniform_endpoint hI ((endpoint_continuous_extended g hp hNewton).mono hie) ε hε
    simpa only [H,Z,A,lanfordScaledNegativeEndpoint,neg_one_mul] using hh
  obtain ⟨k,hk,hSlope⟩ := g.extended_endpoint_amplitude_slope hp hNewton hc hLam
  have hSlope' (x : ℝ) (hx : x∈J) (y : ℝ) (hy : y∈J) (hxy : x≤y) :
      k*(y-x)≤Z' y-Z' x := by
    obtain ⟨hxI,hxA⟩ := hPre x hx
    obtain ⟨hyI,hyA⟩ := hPre y hy
    have hOrd : pre x≤pre y := by
      by_contra! hRev
      have hLt := hAM (hDom hyI) (hDom hxI) hRev
      change A (pre y) < A (pre x) at hLt
      rw [hxA,hyA] at hLt
      exact hxy.not_gt hLt
    have hh := hSlope (pre x) (hie hxI) (pre y) (hie hyI) hOrd
    change k*(A (pre y)-A (pre x))≤Z' y-Z' x at hh
    rwa [hxA,hyA] at hh
  let w := b-h
  have hw : 0<w := sub_pos.mpr hb
  have hJ : Icc l (h+w)=J := by
    rw [show h+w=b by dsimp only [w]; ring]
  have hUniform : ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈J, |H n s-Z' s|≤ε := by
    intro ε hε
    filter_upwards [hApprox ε hε] with n hn u hu
    have h' := hn (pre u) (hPre u hu).1
    rwa [(hPre u hu).2] at h'
  have hMono : ∀ᶠ n : ℕ in atTop, StrictMonoOn (H n) (Icc l h) := by
    rcases hControl with hRem|hUpper
    · have hRem' : ∀ᶠ n in atTop, ∀ x∈Icc l h, ∃ D : ℝ,
          ∀ y∈J, |H n y-H n x-D*(y-x)|≤M*(y-x)^2 := hRem
      exact eventually_strictMonoOn_of_quadratic_secants (l:=l) (u:=h) (w:=w)
        hw hk hM (by rw [hJ]; exact hSlope') (by rw [hJ]; exact hUniform)
        (by rw [hJ]; exact hRem')
    · have hUpper' : ∀ᶠ n in atTop, ConcaveOn ℝ J (fun x => H n x-M*x^2) := hUpper
      exact eventually_strictMonoOn_of_oneSidedCurvature (l:=l) (u:=h) (w:=w)
        hw hk hM (by rw [hJ]; exact hSlope') (by rw [hJ]; exact hUniform)
        (by rw [hJ]; exact hUpper')
  have hL : lanfordDepth32Low∈Icc (0:ℝ) (5/12) := ⟨by norm_num [lanfordDepth32Low],hll⟩
  have hT : lanfordTrialBracket⊆I := Icc_subset_Icc_right (by norm_num [lanfordDepth32High])
  have hMaps : MapsTo A lanfordTrialBracket (Icc l h) := fun s hs =>
    ⟨hAM.monotoneOn hL (hDom (hT hs)) hs.1,hAM.monotoneOn (hDom (hT hs)) hHigh hs.2⟩
  exact hMono.mono (fun n hn x hx y hy hxy =>
    hn (hMaps hx) (hMaps hy) (hAM (hDom (hT hx)) (hDom (hT hy)) hxy))

theorem LanfordCertifiedPhaseGraph.actual_negative_endpoint_mono_of_time_remainder {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p) (hLam : g.lam≤5)
    {G : ℝ → ℝ → ℝ} {c β : ℝ} (hc : c < 0) (hβ : 0 < β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    {M : ℝ} (hM : 0≤M)
    (hRem : ∀ᶠ n : ℕ in atTop, ∀ x∈Icc (g.trialAmplitude c lanfordDepth32Low)
        (g.trialAmplitude c lanfordDepth32High), ∃ D : ℝ,
      ∀ y∈Icc (g.trialAmplitude c lanfordDepth32Low) (g.trialAmplitude c (5/12)),
        |lanfordScaledNegativeEndpoint G g.lam n y-lanfordScaledNegativeEndpoint G g.lam n x-
          D*(y-x)|≤M*(y-x)^2) :
    ∀ᶠ n : ℕ in atTop,
      StrictMonoOn (fun s => lanfordScaledNegativeEndpoint G g.lam n (g.trialAmplitude c s))
        lanfordTrialBracket :=
  g.actual_negative_endpoint_mono_of_time_control hp hNewton hLam hc hβ
    hLocal hPrefix hM (Or.inl hRem)

#print axioms LanfordCertifiedPhaseGraph.actual_negative_endpoint_mono_of_time_control
#print axioms LanfordCertifiedPhaseGraph.actual_negative_endpoint_mono_of_time_remainder

end
end FeigenbaumTangency
