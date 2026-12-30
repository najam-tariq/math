import Witness.LanfordCrossingChordComplete
import Witness.LanfordActualSignedCenters
import Witness.GapTransfer

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- In a closed sign bracket, every eventually exact root sequence
converges to the limiting root when the convergence of endpoints is uniform. -/
theorem tendsto_roots_of_uniform_strictMono {l u z : ℝ} {Z : ℝ → ℝ} {H : ℕ → ℝ → ℝ}
    {s : ℕ → ℝ} (hz : z∈Ioo l u) (hZ : Z z=0) (hM : StrictMonoOn Z (Icc l u))
    (hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc l u, |H n x-Z x|≤ε)
    (hRoots : ∀ᶠ n in atTop, s n∈Icc l u ∧ H n (s n)=0) :
    Tendsto s atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (ε/2) (min ((z-l)/2) ((u-z)/2))
  have hd : 0<d := by dsimp only [d]; exact lt_min (by linarith) (lt_min (by linarith [hz.1]) (by linarith [hz.2]))
  have h1 : d≤ε/2 := min_le_left _ _
  have h2 : d≤(z-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : d≤(u-z)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : z-d∈Icc l u := ⟨by linarith,by linarith [hz.2]⟩
  have hH : z+d∈Icc l u := ⟨by linarith [hz.1],by linarith⟩
  have hZ' : z∈Icc l u := Ioo_subset_Icc_self hz
  have hNeg : Z (z-d)<0 := (hM hL hZ' (by linarith)).trans_eq hZ
  have hPos : 0<Z (z+d) := hZ.symm.trans_lt (hM hZ' hH (by linarith))
  let m := min (-Z (z-d)/2) (Z (z+d)/2)
  have hm : 0 < m := by dsimp only [m]; exact lt_min (by linarith) (by linarith)
  have hmL : m≤ -Z (z-d)/2 := min_le_left _ _
  have hmH : m≤ Z (z+d)/2 := min_le_right _ _
  filter_upwards [hRoots,hU m hm] with n hn hnu
  have hA := hnu (s n) hn.1
  rw [hn.2,zero_sub,abs_neg] at hA
  obtain ⟨hA₁,hA₂⟩ := abs_le.mp hA
  have hhL : z-d<s n := by
    by_contra! h
    have hh := hM.monotoneOn hn.1 hL h
    linarith only [hh,hA₁,hmL,hNeg]
  have hhH : s n<z+d := by
    by_contra! h
    have hh := hM.monotoneOn hH hn.1 h
    linarith only [hh,hA₂,hmH,hPos]
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

/-- Any exact sequence of negative centers in this trial bracket has
the square-root gap law in a regular increasing physical coordinate.
This gives no exhaustion statement for roots outside the bracket. -/
theorem LanfordCertifiedPhaseGraph.bracketed_negative_gap {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) {c : ℝ} (hc : c<0)
    {G : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {v : ℝ} (hm : HasDerivAt m v 0) (hv : 0<v)
    (s : ℕ → ℝ)
    (hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ lanfordTrialBracket,
      |finiteNormalizedTimeReturn G (n+32)
        (-g.trialAmplitude c x*((Real.sqrt g.lam)⁻¹)^n) 1 -
          lanfordRealCoeffMap (g.orbit 32 x) 1|≤ε)
    (hPre : ∀ᶠ n in atTop, ∀ x∈lanfordTrialBracket, ∀ j<n+32,
      finiteNormalizedTimeReturn G j (-g.trialAmplitude c x*((Real.sqrt g.lam)⁻¹)^n) 1<0)
    (hCenters : ∀ᶠ n in atTop, s n∈lanfordTrialBracket ∧
      IsPeriodicPt (G (-g.trialAmplitude c (s n)*((Real.sqrt g.lam)⁻¹)^n)) (2^(n+33)) (0:ℝ)) :
    let b := fun n : ℕ => m (-g.trialAmplitude c (s n)*((Real.sqrt g.lam)⁻¹)^n)
    (∀ᶠ n in atTop, b n<b (n+1)) ∧ Tendsto (gapRatio b) atTop (𝓝 (Real.sqrt g.lam)) := by
  obtain ⟨z,hz,_⟩ := g.depth32_endpoint_unique_zero hp hN
  let q := (Real.sqrt g.lam)⁻¹
  let A := g.trialAmplitude c
  let τ := fun n : ℕ => -A (s n)*q^n
  let Z := fun x => lanfordRealCoeffMap (g.orbit 32 x) 1
  let H := fun (n : ℕ) (x : ℝ) => finiteNormalizedTimeReturn G (n+32) (-A x*q^n) 1
  obtain ⟨_,_,_,hNeg,hPos,_,_⟩ := lanford_phase_certified_depth32_bracket hp hN g
  have hzI : z∈Ioo lanfordDepth32Low lanfordDepth32High := by
    have hz0 : Z z=0 := hz.2
    have hn : Z lanfordDepth32Low≤ -(1:ℝ)/10^8 := hNeg
    have hh : (1:ℝ)/10^8 ≤ Z lanfordDepth32High := hPos
    refine ⟨lt_of_le_of_ne hz.1.1 ?_,lt_of_le_of_ne hz.1.2 ?_⟩
    · intro he
      rw [he,hz0] at hn
      norm_num at hn
    · intro he
      rw [←he,hz0] at hh
      norm_num at hh
  have hRoots : ∀ᶠ n in atTop, s n∈lanfordTrialBracket ∧ H n (s n)=0 := by
    filter_upwards [hCenters,hPre] with n hn hpre
    have h := raw_scale_ne_zero_of_finite_prefix (G:=G) (t:=τ n) (n:=n+32) (by omega)
      (fun j hj => (hpre (s n) hn.1 j hj).ne)
    have hRaw : realReturnScale (G (τ n)) (n+32+1)=0 := by
      change ((G (τ n))^[2^(n+32+1)]) 0=0
      rw [show n+32+1=n+33 by omega]
      exact hn.2
    exact ⟨hn.1,by
      change finiteNormalizedTimeReturn G (n+32) (τ n) 1=0
      rw [finite_return_endpoint_raw_ratio h.1 h.2,hRaw,zero_div]⟩
  have hs := tendsto_roots_of_uniform_strictMono (Z:=Z) (H:=H) hzI hz.2
    (g.depth32_endpoint_strictMono hp hN) hU hRoots
  have hSpec := g.trialAmplitude_spec hp hN hc
  have hAz : 0 < A z := (hSpec.2.2 z hz.1).1
  have hA : Tendsto (fun n => A (s n)) atTop (𝓝 (A z)) :=
    (hSpec.1 z hz.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs,hRoots.mono (fun _ h => h.1)⟩)
  have hLam : 1 < g.lam := by linarith only [g.lam_lower]
  have hsqrt : 1 < Real.sqrt g.lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hLam
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 (0:ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hq])
  have hτ : Tendsto τ atTop (𝓝 0) := by simpa only [mul_zero] using hA.neg.mul hPow
  have hτne : ∀ᶠ n in atTop, τ n ≠ 0 :=
    hRoots.mono (fun n hn => mul_ne_zero (neg_ne_zero.mpr ((hSpec.2.2 (s n) hn.1).1.ne')) (pow_ne_zero _ hq.ne'))
  have hR : Tendsto (fun n => τ n/q^n) atTop (𝓝 (-Real.sqrt ((A z)^2))) := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hAz]
    apply hA.neg.congr
    intro n
    dsimp only [τ]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hq.ne')]
  have hh := physical_distances_from_root_scale hm hq hτ hτne hR
  rw [Real.sqrt_sq_eq_abs,abs_of_pos hAz] at hh
  simpa only [q,inv_inv] using geometric_distances_gap_ratio hq hq' (mul_pos hv hAz) hh

#print axioms tendsto_roots_of_uniform_strictMono
#print axioms LanfordCertifiedPhaseGraph.bracketed_negative_gap

end
end FeigenbaumTangency
