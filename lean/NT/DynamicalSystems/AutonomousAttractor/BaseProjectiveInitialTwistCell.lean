import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherTwistExclusion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- A quantitatively sized surviving interval can be found by padding
the bad strips, rather than counting the components of their complement. -/
def initialTwistCellRadius (M : ℕ) : ℝ :=
  min (1/64) (initialVelocityMargin/(8192*(M:ℝ)))

theorem initialTwistCellRadius_pos {M : ℕ} (hM : 0 < M) : 0 < initialTwistCellRadius M := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  exact lt_min (by norm_num) (div_pos initialVelocityMargin_pos (by positivity))

private theorem initialRealAnchor_abs_sub_le (b : ℝ) (hb : 24 ≤ b)
    {t u : ℝ} (ht : t∈initialTwistWindow) (hu : u∈initialTwistWindow) (i : InitialArcLabel) :
    |initialRealAnchor b t i-initialRealAnchor b u i| ≤ |t-u| := by
  let δ := initialBandRadius b
  let L (τ : ℝ) := initialEndpointLevel δ τ i false
  have hδ := initialBandRadius_pos_le hb
  have hL (s : ℝ) (hs : s∈initialTwistWindow) : L s∈Icc (-15/16:ℝ) (15/16) := by
    have h := initialEndpointLevel_bounds hδ.1.le hδ.2 hs i false
    split at h <;> exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hdiff : L t-L u=u-t := by
    unfold L initialEndpointLevel initialLevel
    split <;> split <;> ring
  have h := sineInverse_abs_sub_le (hL u hu) (hL t ht)
  rw [hdiff,abs_sub_comm u t] at h
  change |initialEndpoint δ t i false-initialEndpoint δ u i false| ≤ _
  unfold initialEndpoint
  by_cases hi : i.2=true
  · simpa only [if_pos hi] using h
  · rw [if_neg hi,if_neg hi,
      show (1/2-sineInverse (L t))-(1/2-sineInverse (L u)) =
        -(sineInverse (L t)-sineInverse (L u)) by ring,abs_neg]
    exact h

theorem initialAnchor_dist_twist_le (b : ℝ) (hb : 24 ≤ b)
    {t u : ℝ} (ht : t∈initialTwistWindow) (hu : u∈initialTwistWindow) (i : InitialArcLabel) :
    dist (initialAnchor b t i) (initialAnchor b u i) ≤ |t-u| :=
  (circle_dist_le_lift_dist (initialRealAnchor b t i) (initialRealAnchor b u i)).trans
    (initialRealAnchor_abs_sub_le b hb ht hu i)

/-- The exact description of the bad twists by a finite shift and an
ordered pair of distinct initial arcs, independent of their measures. -/
private theorem mem_initialBadTwists_iff (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R t : ℝ) :
    t∈initialBadTwists b ω M R ↔
      ∃ (k : Fin M) (i j : InitialArcLabel), i≠j ∧ t∈anchorExclusion b
        (((k.1:ℤ)+1) • ω) R i j := by
  unfold initialBadTwists
  change t∈(⋃ k : Fin M × InitialArcLabel × InitialArcLabel,
      if k.2.1=k.2.2 then ∅ else anchorExclusion b (((k.1.1:ℤ)+1) • ω) R k.2.1 k.2.2) ↔ _
  constructor
  · intro ht
    obtain ⟨⟨k,i,j⟩,hk⟩ := mem_iUnion.mp ht
    by_cases h : i=j
    · simp only [h,if_true,mem_empty_iff_false] at hk
    · exact ⟨k,i,j,h,by simpa only [if_neg h] using hk⟩
  · rintro ⟨k,i,j,h,hk⟩
    exact mem_iUnion.mpr ⟨(k,i,j),by simpa only [if_neg h] using hk⟩

/-- Moving the twist by at most d can increase an anchor distance by
at most 2d. The statement concerns the actual circle distances. -/
private theorem initialBadTwists_translate_to_padded (b : ℝ) (hb : 24 ≤ b)
    (ω : UnitAddCircle) (M : ℕ) (R : ℝ) {t u d : ℝ}
    (hu : u∈initialTwistWindow) (hdu : |t-u| ≤ d)
    (ht : t∈initialBadTwists b ω M R) :
    u∈initialBadTwists b ω M (R+2*d) := by
  obtain ⟨k,i,j,hij,ht,hclose⟩ := (mem_initialBadTwists_iff b ω M R t).mp ht
  let v := (((k.1:ℤ)+1) • ω)
  let A (s : ℝ) := initialAnchor b s j
  let B (s : ℝ) := initialAnchor b s i+v
  have ha : dist (A u) (A t) ≤ d := by
    rw [dist_comm]
    exact (initialAnchor_dist_twist_le b hb ht hu j).trans hdu
  have hb' : dist (B t) (B u) ≤ d := by
    change dist (initialAnchor b t i+v) (initialAnchor b u i+v) ≤ d
    rw [dist_add_right]
    exact (initialAnchor_dist_twist_le b hb ht hu i).trans hdu
  have h₁ := dist_triangle (A u) (A t) (B u)
  have h₂ := dist_triangle (A t) (B t) (B u)
  change dist (A t) (B t) ≤ R at hclose
  exact (mem_initialBadTwists_iff b ω M _ u).mpr ⟨k,i,j,hij,hu,by
    change dist (A u) (B u) ≤ R+2*d
    linarith only [ha,hb',h₁,h₂,hclose]⟩

/-- For every eligible frequency, the initial good twist set contains
an open interval of radius 2ρ about a point of the middle eighth of
the window. The whole closed interval of radius ρ is available for
the next exclusion step. -/
theorem initialGoodTwists_contains_cell (b : ℝ) (hb : 24 ≤ b)
    (ω : UnitAddCircle) {M : ℕ} (hM : 0 < M)
    (hlarge : 147456*(M:ℝ)/initialVelocityMargin ≤ b) :
    ∃ t∈Ioo (3/16:ℝ) (5/16),
      Ioo (t-2*initialTwistCellRadius M) (t+2*initialTwistCellRadius M) ⊆
        initialGoodTwists b ω M (30/b+6/b) ∧
      Icc (t-initialTwistCellRadius M) (t+initialTwistCellRadius M) ⊆
        initialGoodTwists b ω M (30/b+6/b) := by
  have hb₀ : 0 < b := by linarith
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hη := initialVelocityMargin_pos
  let ρ := initialTwistCellRadius M
  let R := 30/b+6/b
  have hρ : 0 < ρ := initialTwistCellRadius_pos hM
  have hρ₁ : ρ ≤ 1/64 := min_le_left _ _
  have hρ₂ : ρ ≤ initialVelocityMargin/(8192*(M:ℝ)) := min_le_right _ _
  have hterm₀ : 128*(M:ℝ)*R/initialVelocityMargin ≤ 1/32 := by
    have h := (div_le_iff₀ hη).mp hlarge
    rw [show 128*(M:ℝ)*R/initialVelocityMargin =
        (4608*(M:ℝ))/(b*initialVelocityMargin) by dsimp [R]; ring]
    exact (div_le_iff₀ (mul_pos hb₀ hη)).mpr (by linarith only [h])
  have hterm₁ : 128*(M:ℝ)*(4*ρ)/initialVelocityMargin ≤ 1/16 := by
    have h := (le_div_iff₀ (show 0 < 8192*(M:ℝ) by positivity)).mp hρ₂
    apply (div_le_iff₀ hη).mpr
    rw [show 128*(M:ℝ)*(4*ρ)=(ρ*(8192*(M:ℝ)))/16 by ring,one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hcost : 128*(M:ℝ)*(R+4*ρ)/initialVelocityMargin < 1/8 := by
    rw [show 128*(M:ℝ)*(R+4*ρ)/initialVelocityMargin =
      128*(M:ℝ)*R/initialVelocityMargin+128*(M:ℝ)*(4*ρ)/initialVelocityMargin by ring]
    linarith only [hterm₀,hterm₁]
  have hmeasure :=
    (initialBadTwists_volume_le hb (show 0 ≤ R+4*ρ by dsimp only [R]; positivity) ω M).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/8)).mpr hcost)
  let J := Ioo (3/16:ℝ) (5/16)
  have hJ : volume J=ENNReal.ofReal (1/8:ℝ) := by
    unfold J
    rw [Real.volume_Ioo]
    norm_num
  have hex : (J \ initialBadTwists b ω M (R+4*ρ)).Nonempty := by
    by_contra h
    have hsub : J⊆initialBadTwists b ω M (R+4*ρ) := fun t ht =>
      by_contra fun hk => h ⟨t,ht,hk⟩
    exact hmeasure.not_ge (hJ ▸ measure_mono hsub)
  obtain ⟨t,ht,hgood⟩ := hex
  have htwin : t∈initialTwistWindow := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hopen : Ioo (t-2*ρ) (t+2*ρ) ⊆ initialGoodTwists b ω M R := by
    intro u hu
    have huwin : u∈Ioo (1/8:ℝ) (3/8) :=
      ⟨by linarith only [hu.1,ht.1,hρ₁],by linarith only [hu.2,ht.2,hρ₁]⟩
    refine ⟨huwin,fun hbad => hgood ?_⟩
    have hdu : |u-t| ≤ 2*ρ := abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    have hh := initialBadTwists_translate_to_padded b hb ω M R htwin hdu hbad
    simpa only [show R+2*(2*ρ)=R+4*ρ by ring] using hh
  refine ⟨t,ht,hopen,?_⟩
  exact (show Icc (t-ρ) (t+ρ) ⊆ Ioo (t-2*ρ) (t+2*ρ) from fun _ hu =>
    ⟨by linarith only [hu.1,hρ],by linarith only [hu.2,hρ]⟩).trans hopen

#print axioms initialTwistCellRadius_pos
#print axioms initialGoodTwists_contains_cell

end
end AutonomousStrange.BaseProjective
