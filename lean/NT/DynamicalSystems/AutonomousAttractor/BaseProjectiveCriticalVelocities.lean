import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def initialLevelSpeed (r : ℝ) : ℝ := (1/Real.sqrt (1-r^2))/(2*Real.pi)

def initialEndpointVelocity (δ τ : ℝ) (i : InitialArcLabel) (right : Bool) : ℝ :=
  let v := initialLevelSpeed (initialEndpointLevel δ τ i right)
  if i.2 = true then -v else v

def initialVelocityRank : InitialArcLabel → ℕ
  | (false,true) => 0
  | (true,true) => 1
  | (true,false) => 2
  | (false,false) => 3

def initialVelocityMargin : ℝ := min (initialLevelSpeed 0)
  (initialLevelSpeed (9/16) - initialLevelSpeed (7/16))/2

private theorem levelSqrt_pos {r : ℝ} (hr : |r| < 1) : 0 < Real.sqrt (1-r^2) := by
  have h : r^2 < (1:ℝ)^2 := sq_lt_sq.mpr (by simpa using hr)
  exact Real.sqrt_pos.mpr (by linarith)

private theorem levelSpeed_pos {r : ℝ} (hr : |r| < 1) : 0 < initialLevelSpeed r :=
  div_pos (one_div_pos.mpr (levelSqrt_pos hr)) (by positivity)

private theorem levelSpeed_lt {r s : ℝ} (h : |r| < |s|) (hs : |s| < 1) :
    initialLevelSpeed r < initialLevelSpeed s := by
  have hsq := sq_lt_sq.mpr h
  have h₁ : Real.sqrt (1-s^2) < Real.sqrt (1-r^2) := by
    have hp : 0 < 1-s^2 := Real.sqrt_pos.mp (levelSqrt_pos hs)
    exact (Real.sqrt_lt_sqrt_iff hp.le).mpr (by linarith)
  exact div_lt_div_of_pos_right (one_div_lt_one_div_of_lt (levelSqrt_pos hs) h₁) (by positivity)

private theorem levelSpeed_le {r s : ℝ} (h : |r| ≤ |s|) (hs : |s| < 1) :
    initialLevelSpeed r ≤ initialLevelSpeed s := by
  rcases h.lt_or_eq with hh | he
  · exact (levelSpeed_lt hh hs).le
  · have hp : r^2=s^2 := by rw [← sq_abs r,← sq_abs s,he]
    unfold initialLevelSpeed
    rw [hp]

theorem initialVelocityMargin_pos : 0 < initialVelocityMargin := by
  have h₀ := levelSpeed_pos (r := 0) (by norm_num)
  have h₁ := levelSpeed_lt (r := 7/16) (s := 9/16) (by norm_num) (by norm_num)
  exact div_pos (lt_min h₀ (sub_pos.mpr h₁)) (by norm_num)

/-- Endpoint derivatives are taken in the actual real lift of each
critical arc. The projection to the circle introduces no seam. -/
theorem initialEndpoint_hasDerivAt {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (right : Bool) :
    HasDerivAt (fun s => initialEndpoint δ s i right) (initialEndpointVelocity δ τ i right) τ := by
  let r := initialEndpointLevel δ τ i right
  have hr : |r| < 1 := initialEndpointLevel_abs_lt_one hδ₀ hδ₁ hτ i right
  have hr₁ := (abs_lt.mp hr).1.ne'
  have hr₂ := (abs_lt.mp hr).2.ne
  have hlift : HasDerivAt (fun s => initialEndpointLevel δ s i right) (-1) τ := by
    by_cases hi : right = i.2 <;>
      simpa [initialEndpointLevel,initialLevel,hi,sub_eq_add_neg] using
        (((hasDerivAt_id τ).const_sub (if i.1 = true then (1/2:ℝ) else -1/2)).add_const
          (if right = i.2 then δ else -δ))
  have h := ((Real.hasDerivAt_arcsin hr₁ hr₂).comp τ hlift).div_const (2*Real.pi)
  have hs : HasDerivAt (fun s => sineInverse (initialEndpointLevel δ s i right))
      (-initialLevelSpeed r) τ := by
    convert h using 1
    simp [initialLevelSpeed,neg_div]
  by_cases hi : i.2 = true
  · simpa [initialEndpoint,initialEndpointVelocity,hi] using hs
  · simpa [initialEndpoint,initialEndpointVelocity,hi] using hs.const_sub (1/2:ℝ)

def initialLevelRange (positive : Bool) : Set ℝ :=
  if positive = true then Icc (1/16) (7/16) else Icc (-15/16) (-9/16)

private theorem levelSpeed_bounds {p : Bool} {r : ℝ} (hr : r∈initialLevelRange p) :
    initialLevelSpeed 0 ≤ initialLevelSpeed r ∧
      (p = true → initialLevelSpeed r ≤ initialLevelSpeed (7/16)) ∧
      (p = false → initialLevelSpeed (9/16) ≤ initialLevelSpeed r) := by
  have hsmall : |r| < 1 := by
    cases p <;> simp [initialLevelRange] at hr <;> exact abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  refine ⟨levelSpeed_le (by simp) hsmall,?_,?_⟩
  · intro hi
    rw [initialLevelRange,if_pos hi] at hr
    refine levelSpeed_le ?_ (by norm_num)
    rw [abs_of_nonneg (by linarith [hr.1] : 0≤r),abs_of_nonneg (by norm_num : (0:ℝ)≤7/16)]
    exact hr.2
  · intro hi
    rw [initialLevelRange,if_neg (by rw [hi]; decide)] at hr
    refine levelSpeed_le ?_ hsmall
    rw [abs_of_neg (by linarith [hr.2] : r<0),abs_of_nonneg (by norm_num : (0:ℝ)≤9/16)]
    linarith [hr.2]

private def signedLevelSpeed (i : InitialArcLabel) (r : ℝ) : ℝ :=
  if i.2 = true then -initialLevelSpeed r else initialLevelSpeed r

private theorem signedLevelSpeed_ordered {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    {r s : ℝ} (hr : r∈initialLevelRange i.1) (hs : s∈initialLevelRange j.1) :
    signedLevelSpeed i r + initialVelocityMargin < signedLevelSpeed j s := by
  obtain ⟨p,a⟩ := i
  obtain ⟨q,c⟩ := j
  let vi := initialLevelSpeed r
  let vj := initialLevelSpeed s
  have hi : initialLevelSpeed 0 ≤ vi ∧ (p = true → vi ≤ initialLevelSpeed (7/16)) ∧
      (p = false → initialLevelSpeed (9/16) ≤ vi) := levelSpeed_bounds hr
  have hj : initialLevelSpeed 0 ≤ vj ∧ (q = true → vj ≤ initialLevelSpeed (7/16)) ∧
      (q = false → initialLevelSpeed (9/16) ≤ vj) := levelSpeed_bounds hs
  have hm := initialVelocityMargin_pos
  have hm₀ : 2*initialVelocityMargin ≤ initialLevelSpeed 0 := by
    unfold initialVelocityMargin
    linarith only [min_le_left (initialLevelSpeed 0) (initialLevelSpeed (9/16)-initialLevelSpeed (7/16))]
  have hm₁ : 2*initialVelocityMargin ≤ initialLevelSpeed (9/16)-initialLevelSpeed (7/16) := by
    unfold initialVelocityMargin
    linarith only [min_le_right (initialLevelSpeed 0) (initialLevelSpeed (9/16)-initialLevelSpeed (7/16))]
  change (if a = true then -vi else vi) + initialVelocityMargin <
    (if c = true then -vj else vj)
  cases p <;> cases a <;> cases q <;> cases c <;>
    simp [initialVelocityRank] at hij hi hj ⊢ <;> linarith

/-- Across different arcs, the signs of the relative endpoint
velocities have one ordering independent of the endpoint choices,
with a uniform strictly positive gap. -/
theorem initialEndpointVelocity_ordered {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) {i j : InitialArcLabel} (hij : initialVelocityRank i < initialVelocityRank j)
    (ri rj : Bool) :
    initialEndpointVelocity δ τ i ri + initialVelocityMargin < initialEndpointVelocity δ τ j rj := by
  have hb (k : InitialArcLabel) (right : Bool) :
      initialEndpointLevel δ τ k right∈initialLevelRange k.1 := by
    have h := initialEndpointLevel_bounds hδ₀ hδ₁ hτ k right
    by_cases hp : k.1 = true <;> simpa [initialLevelRange,hp] using h
  exact signedLevelSpeed_ordered hij (hb i ri) (hb j rj)

private theorem initialArc_sine_range {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) {θ : UnitAddCircle}
    (hθ : θ∈initialArc δ τ i) : BaseSine.sine θ∈initialLevelRange i.1 := by
  have hs := initialArc_sine_mem hδ₀ hδ₁ hτ i hθ
  have ht₀ := hτ.1
  have ht₁ := hτ.2
  by_cases hp : i.1=true <;> simp [initialLevel,initialLevelRange,hp] at hs ⊢ <;>
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem initialArc_signed_cosine {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) {θ : UnitAddCircle} (hθ : θ∈initialArc δ τ i) :
    BaseSine.cosine θ =
      if i.2=true then Real.sqrt (1-BaseSine.sine θ^2) else -Real.sqrt (1-BaseSine.sine θ^2) := by
  obtain ⟨u,rfl,hu⟩ := initialArc_real_branch hδ₀ hδ₁ hτ i hθ
  have hs := BaseSine.pythag (u:UnitAddCircle)
  have he : 1-BaseSine.sine (u:UnitAddCircle)^2=BaseSine.cosine (u:UnitAddCircle)^2 := by linarith
  rw [he,Real.sqrt_sq_eq_abs]
  by_cases hi : i.2=true
  · rw [if_pos hi] at hu ⊢
    have hpos : 0<BaseSine.cosine (u:UnitAddCircle) := by
      rw [BaseSine.cosine_coe]
      exact Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [mul_lt_mul_of_pos_left hu.1 (by positivity : 0 < 2*Real.pi)],
          by nlinarith [mul_lt_mul_of_pos_left hu.2 (by positivity : 0 < 2*Real.pi)]⟩
    rw [abs_of_pos hpos]
  · rw [if_neg hi] at hu ⊢
    have hpos : 0<Real.cos (2*Real.pi*(1/2-u)) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [mul_lt_mul_of_pos_left hu.2 (by positivity : 0 < 2*Real.pi)],
        by nlinarith [mul_lt_mul_of_pos_left hu.1 (by positivity : 0 < 2*Real.pi)]⟩
    have hneg : BaseSine.cosine (u:UnitAddCircle)<0 := by
      rw [BaseSine.cosine_coe]
      rw [show 2*Real.pi*(1/2-u)=Real.pi-2*Real.pi*u by ring,Real.cos_pi_sub] at hpos
      linarith
    rw [abs_of_neg hneg,neg_neg]

private theorem initialArc_phaseRatio {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) {θ : UnitAddCircle} (hθ : θ∈initialArc δ τ i) :
    (BaseSine.slope θ)⁻¹ = -signedLevelSpeed i (BaseSine.sine θ) := by
  rw [BaseSine.slope,initialArc_signed_cosine hδ₀ hδ₁ hτ i hθ]
  unfold signedLevelSpeed initialLevelSpeed
  split <;> simp [div_eq_mul_inv,mul_comm,mul_inv_rev]

/-- On two different actual critical arcs, Jäger's twist-to-phase
derivative ratios have a uniform signed gap. The twist derivative is
one, so the ratios are the reciprocals of the phase slopes. -/
theorem initialArc_phaseRatio_ordered {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) {i j : InitialArcLabel}
    (hij : initialVelocityRank i < initialVelocityRank j) {θ φ : UnitAddCircle}
    (hθ : θ∈initialArc δ τ i) (hφ : φ∈initialArc δ τ j) :
    (BaseSine.slope φ)⁻¹ + initialVelocityMargin < (BaseSine.slope θ)⁻¹ := by
  have h := signedLevelSpeed_ordered hij
    (initialArc_sine_range hδ₀ hδ₁ hτ i hθ) (initialArc_sine_range hδ₀ hδ₁ hτ j hφ)
  rw [initialArc_phaseRatio hδ₀ hδ₁ hτ i hθ,initialArc_phaseRatio hδ₀ hδ₁ hτ j hφ]
  linarith only [h]

theorem initialArc_phaseSlope_ne_zero {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) {θ : UnitAddCircle} (hθ : θ∈initialArc δ τ i) :
    BaseSine.slope θ ≠ 0 := by
  have hr := initialArc_sine_range hδ₀ hδ₁ hτ i hθ
  have hs : |BaseSine.sine θ| < 1 := by
    unfold initialLevelRange at hr
    split at hr <;> exact abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [BaseSine.slope,initialArc_signed_cosine hδ₀ hδ₁ hτ i hθ]
  have h := (levelSqrt_pos hs).ne'
  split
  · exact mul_ne_zero (by positivity) h
  · exact mul_ne_zero (by positivity) (neg_ne_zero.mpr h)

/-- The uniform ratio gap holds for every pair of phases from
different initial components, without selecting a representative. -/
theorem initialArc_phaseRatio_separated {δ τ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) {i j : InitialArcLabel} (hij : i≠j)
    {θ φ : UnitAddCircle} (hθ : θ∈initialArc δ τ i) (hφ : φ∈initialArc δ τ j) :
    initialVelocityMargin < |(BaseSine.slope θ)⁻¹-(BaseSine.slope φ)⁻¹| := by
  have hinj : ∀ x y : InitialArcLabel, initialVelocityRank x = initialVelocityRank y → x=y := by
    decide +kernel
  rcases lt_or_gt_of_ne (fun h => hij (hinj i j h)) with h | h
  · have he := initialArc_phaseRatio_ordered hδ₀ hδ₁ hτ h hθ hφ
    exact (by linarith : initialVelocityMargin < (BaseSine.slope θ)⁻¹-(BaseSine.slope φ)⁻¹).trans_le
      (le_abs_self _)
  · have he := initialArc_phaseRatio_ordered hδ₀ hδ₁ hτ h hφ hθ
    exact (by linarith : initialVelocityMargin < -((BaseSine.slope θ)⁻¹-(BaseSine.slope φ)⁻¹)).trans_le
      (neg_le_abs _)

theorem firstCritical_explicit_phase_slope (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {θ : UnitAddCircle} (hθ : θ∈firstCritical b τ) :
    Real.pi/2 ≤ |BaseSine.slope θ| := by
  rw [firstCritical_four_arcs b τ hb hτ] at hθ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hθ
  have hδ := initialBandRadius_pos_le hb
  have hr' := initialArc_sine_range hδ.1.le hδ.2 hτ i hi
  have hr : |BaseSine.sine θ| ≤ (15/16:ℝ) := by
    unfold initialLevelRange at hr'
    split at hr' <;> exact abs_le.mpr ⟨by linarith [hr'.1],by linarith [hr'.2]⟩
  have hs : BaseSine.sine θ^2 ≤ (15/16:ℝ)^2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ)≤15/16)])
  have hsqrt : (1/4:ℝ) ≤ Real.sqrt (1-BaseSine.sine θ^2) := by
    have hp : 0≤1-BaseSine.sine θ^2 := by nlinarith
    refine (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt hp]
    nlinarith
  have hc : (1/4:ℝ) ≤ |BaseSine.cosine θ| := by
    rw [initialArc_signed_cosine hδ.1.le hδ.2 hτ i hi]
    split <;> simpa only [abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt
  rw [BaseSine.slope,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  calc
    _ = (2*Real.pi)*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

#print axioms initialEndpoint_hasDerivAt
#print axioms initialEndpointVelocity_ordered
#print axioms initialArc_phaseRatio_ordered
#print axioms initialArc_phaseRatio_separated
#print axioms firstCritical_explicit_phase_slope

end
end AutonomousStrange.BaseProjective
