import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveInitialRecurrence

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

private abbrev InitialReturnIndex (M : ℕ) := Fin M × InitialArcLabel × InitialArcLabel

private def initialReturnExclusion (b : ℝ) (ω : UnitAddCircle) (R : ℝ) {M : ℕ}
    (k : InitialReturnIndex M) : Set ℝ :=
  if k.2.1 = k.2.2 then ∅
  else anchorExclusion b (((k.1.1:ℤ)+1) • ω) R k.2.1 k.2.2

def initialBadTwists (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) : Set ℝ :=
  ⋃ k : InitialReturnIndex M, initialReturnExclusion b ω R k

def initialGoodTwists (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) : Set ℝ :=
  Ioo (1/8) (3/8) \ initialBadTwists b ω M R

theorem initialBadTwists_closed (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) :
    IsClosed (initialBadTwists b ω M R) := by
  apply isClosed_iUnion_of_finite
  intro k
  unfold initialReturnExclusion
  split
  · exact isClosed_empty
  · exact anchorExclusion_closed _ _ _ _ _

theorem initialBadTwists_measurable (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) :
    MeasurableSet (initialBadTwists b ω M R) :=
  (initialBadTwists_closed b ω M R).measurableSet

theorem initialGoodTwists_open (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) :
    IsOpen (initialGoodTwists b ω M R) :=
  isOpen_Ioo.sdiff (initialBadTwists_closed b ω M R)

theorem initialGoodTwists_measurable (b : ℝ) (ω : UnitAddCircle) (M : ℕ) (R : ℝ) :
    MeasurableSet (initialGoodTwists b ω M R) :=
  measurableSet_Ioo.diff (initialBadTwists_measurable b ω M R)

/-- The union bound runs over the literal four critical components and
the first M positive shifts. The diagonal is treated by the separate
Diophantine argument. -/
theorem initialBadTwists_volume_le {b R : ℝ} (hb : 24 ≤ b) (hR : 0 ≤ R)
    (ω : UnitAddCircle) (M : ℕ) :
    volume (initialBadTwists b ω M R) ≤ ENNReal.ofReal (128*(M:ℝ)*R/initialVelocityMargin) := by
  let z := ENNReal.ofReal (8*R/initialVelocityMargin)
  have he (k : InitialReturnIndex M) : volume (initialReturnExclusion b ω R k) ≤ z := by
    unfold initialReturnExclusion
    split
    · simp
    · exact anchorExclusion_volume_le hb hR _ (by assumption)
  calc
    _ ≤ ∑ k : InitialReturnIndex M, volume (initialReturnExclusion b ω R k) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ _ : InitialReturnIndex M, z := Finset.sum_le_sum (fun k _ => he k)
    _ = _ := by
      have hn : Fintype.card (InitialReturnIndex M) = M*16 := by
        simp [InitialReturnIndex,InitialArcLabel,Fintype.card_prod,Fintype.card_bool]
      rw [Finset.sum_const,Finset.card_univ,hn,nsmul_eq_mul]
      have hc : ((M*16:ℕ):ℝ≥0∞) = ENNReal.ofReal ((M:ℝ)*16) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using
          (ENNReal.ofReal_natCast (M*16)).symm
      rw [hc]
      change ENNReal.ofReal ((M:ℝ)*16) * ENNReal.ofReal (8*R/initialVelocityMargin) = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem initialGoodTwists_positive {b R : ℝ} (hb : 24 ≤ b) (hR : 0 ≤ R)
    (ω : UnitAddCircle) (M : ℕ)
    (hsmall : 128*(M:ℝ)*R/initialVelocityMargin < 1/4) :
    0 < volume (initialGoodTwists b ω M R) := by
  have hbad := (initialBadTwists_volume_le hb hR ω M).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/4)).mpr hsmall)
  have hs : volume (Ioo (1/8:ℝ) (3/8)) = ENNReal.ofReal (1/4:ℝ) := by
    rw [Real.volume_Ioo]
    norm_num
  by_contra! hz
  have hz' : volume (initialGoodTwists b ω M R)=0 := bot_unique hz
  have hsum := measure_diff_add_inter (μ := volume) (Ioo (1/8:ℝ) (3/8))
    (initialBadTwists_measurable b ω M R)
  change volume (initialGoodTwists b ω M R) +
    volume (Ioo (1/8:ℝ) (3/8) ∩ initialBadTwists b ω M R) = _ at hsum
  rw [hz',zero_add,hs] at hsum
  exact hbad.not_ge (hsum ▸ measure_mono inter_subset_right)

/-- Every point of the actual critical set stays separated from each
of its first M translates on the surviving twist set. The condition
on the width is the same-component Diophantine requirement. -/
theorem initialGoodTwists_return_distance {b σ ε τ : ℝ} (hb : 24 ≤ b)
    (hσ : 0 < σ) {ω : UnitAddCircle} (hω : ω∈BaseDiophantine.good σ) {M : ℕ}
    (hwidth : ε+3/b ≤ σ/(M:ℝ)^2)
    (hτ : τ∈initialGoodTwists b ω M (ε+6/b))
    {n : ℕ} (hn : 0 < n) (hnM : n ≤ M)
    {x y : UnitAddCircle} (hx : x∈firstCritical b τ) (hy : y∈firstCritical b τ) :
    ε < dist y (x+(n:ℤ) • ω) := by
  have ht : τ∈initialTwistWindow := Ioo_subset_Icc_self hτ.1
  rw [firstCritical_four_arcs b τ hb ht] at hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  by_cases hij : i=j
  · subst j
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hcmp : (n:ℝ)^2 ≤ (M:ℝ)^2 := by gcongr
    have hgap : ε+3/b ≤ σ/((n:ℤ):ℝ)^2 := by
      simpa only [Int.cast_natCast] using
        hwidth.trans (div_le_div_of_nonneg_left hσ.le (sq_pos_of_pos hpos) hcmp)
    exact initialArc_no_same_return hb ht hω (by exact_mod_cast hn.ne') hgap i hi hj
  · by_contra! hclose
    have h₁ := initialArc_dist_anchor_le b τ hb ht i hi
    have h₂ := initialArc_dist_anchor_le b τ hb ht j hj
    let v : UnitAddCircle := (n:ℤ) • ω
    have hshift : dist (x+v) (initialAnchor b τ i+v) ≤ 3/b := by rwa [dist_add_right]
    have hdist : dist (initialAnchor b τ j) (initialAnchor b τ i+v) ≤ ε+6/b := calc
      _ ≤ dist (initialAnchor b τ j) y + dist y (initialAnchor b τ i+v) := dist_triangle _ _ _
      _ ≤ dist (initialAnchor b τ j) y +(dist y (x+v)+dist (x+v) (initialAnchor b τ i+v)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
      _ ≤ 3/b+(ε+3/b) := add_le_add (by rwa [dist_comm]) (add_le_add hclose hshift)
      _ = _ := by ring
    let k : Fin M := ⟨n-1,by omega⟩
    have hk : ((k.1:ℤ)+1)=(n:ℤ) := by dsimp [k]; omega
    have hbad : τ∈initialBadTwists b ω M (ε+6/b) := by
      refine mem_iUnion.mpr ⟨(k,i,j),?_⟩
      unfold initialReturnExclusion
      rw [if_neg hij,hk]
      exact ⟨ht,hdist⟩
    exact hτ.2 hbad

/-- Uniform first-scale exclusion on positive twist measure, for any
prescribed finite return horizon. The threshold depends only on the
Diophantine constant and the horizon, not on its individual frequency. -/
theorem initialTwist_positive_measure_no_short_returns (σ : ℝ) (hσ : 0 < σ) (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b≥B, ∀ ω∈BaseDiophantine.good σ,
      ∃ U : Set ℝ, IsOpen U ∧ 0 < volume U ∧ U ⊆ Ioo (1/8) (3/8) ∧
        ∀ τ∈U, ∀ n : ℕ, 0 < n → n ≤ M →
          ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(n:ℤ) • ω) := by
  let m : ℝ := M
  let η := initialVelocityMargin
  let B := 24+33*m^2/σ+20000*m/η
  have hm : 0 < m := by
    change 0 < (M:ℝ)
    exact_mod_cast hM
  have hη : 0 < η := initialVelocityMargin_pos
  have hT : 0 ≤ 33*m^2/σ := by positivity
  have hV : 0 ≤ 20000*m/η := by positivity
  have hB : 24 ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro b hb ω hω
  have hb₂₄ := hB.trans hb
  have hb₀ : 0 < b := by linarith
  have h1 : 33*m^2 ≤ b*σ := (div_le_iff₀ hσ).mp (by dsimp [B] at hb; linarith)
  have hsame : 30/b+3/b ≤ σ/m^2 := by
    rw [← add_div]
    exact (div_le_div_iff₀ hb₀ (sq_pos_of_pos hm)).mpr (by linarith [h1,mul_comm b σ])
  have h2 : 20000*m < b*η := (div_lt_iff₀ hη).mp (by dsimp [B] at hb; linarith)
  have hR : 0 ≤ 30/b+6/b := by positivity
  have hsmall : 128*m*(30/b+6/b)/η < 1/4 := by
    have he : 4*(128*m*(30/b+6/b)/η) = 18432*m/(b*η) := by
      field_simp [hb₀.ne',hη.ne']
      <;> ring
    have hf : 18432*m/(b*η) < 1 := (div_lt_one (mul_pos hb₀ hη)).mpr (by linarith)
    linarith only [he,hf]
  let U := initialGoodTwists b ω M (30/b+6/b)
  refine ⟨U,initialGoodTwists_open _ _ _ _,initialGoodTwists_positive hb₂₄ hR ω M hsmall,
    fun _ hτ => hτ.1,?_⟩
  intro τ hτ n hn hnM x hx y hy
  exact initialGoodTwists_return_distance hb₂₄ hσ hω hsame hτ hn hnM hx hy

/-- Displacements between a point of the critical set and a point
of any of its first M translates. Distance of this set from zero is
the mutual separation used in the first slow-recurrence condition. -/
def initialDisplacements (b τ : ℝ) (ω : UnitAddCircle) (M : ℕ) : Set UnitAddCircle :=
  ⋃ k : Fin M, image2 (fun y x => y-(x+(((k.1:ℤ)+1) • ω)))
    (firstCritical b τ) (firstCritical b τ)

theorem initialTwist_positive_measure_set_separation (σ : ℝ) (hσ : 0 < σ) (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b≥B, ∀ ω∈BaseDiophantine.good σ,
      ∃ U : Set ℝ, IsOpen U ∧ 0 < volume U ∧ U ⊆ Ioo (1/8) (3/8) ∧
        ∀ τ∈U, 9*(3/b) < Metric.infDist 0 (initialDisplacements b τ ω M) := by
  obtain ⟨B,hB,hall⟩ := initialTwist_positive_measure_no_short_returns σ hσ M hM
  refine ⟨B,hB,?_⟩
  intro b hb ω hω
  obtain ⟨U,ho,hv,hsub,hret⟩ := hall b hb ω hω
  refine ⟨U,ho,hv,hsub,?_⟩
  intro τ hτ
  have hb₂₄ := hB.trans hb
  have ht := Ioo_subset_Icc_self (hsub hτ)
  have hδ := initialBandRadius_pos_le hb₂₄
  have hne : (firstCritical b τ).Nonempty := by
    rw [firstCritical_four_arcs b τ hb₂₄ ht]
    have ha := (initialArc_nonempty_open_connected hδ.1 hδ.2 ht (true,true)).1
    exact ha.mono (subset_iUnion _ (true,true))
  have hne' : (initialDisplacements b τ ω M).Nonempty := by
    let k : Fin M := ⟨0,hM⟩
    exact (hne.image2 hne :
      (image2 (fun y x => y-(x+(((k.1:ℤ)+1) • ω))) (firstCritical b τ) (firstCritical b τ)).Nonempty).mono
      (subset_iUnion _ k)
  have hdist : 30/b ≤ Metric.infDist 0 (initialDisplacements b τ ω M) := by
    apply (Metric.le_infDist hne').mpr
    intro d hd
    obtain ⟨k,y,hy,x,hx,rfl⟩ := mem_iUnion.mp hd
    rw [dist_comm,dist_zero_right,← dist_eq_norm]
    have hp := hret τ hτ (k.1+1) (by omega) (by omega) x hx y hy
    simpa only [Nat.cast_add,Nat.cast_one] using hp.le
  have hb₀ : 0 < b := by linarith only [hb₂₄]
  have he : 9*(3/b) < 30/b := by
    rw [show 9*(3/b) = (27:ℝ)/b by ring]
    exact div_lt_div_of_pos_right (by norm_num) hb₀
  exact he.trans_le hdist

#print axioms initialBadTwists_volume_le
#print axioms initialGoodTwists_return_distance
#print axioms initialTwist_positive_measure_no_short_returns
#print axioms initialTwist_positive_measure_set_separation

end
end AutonomousStrange.BaseProjective
