import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformMixedChoices
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdMixedSeparation

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- One earlier noninitial moving region, together with its return
window and separation horizon. A finite family of these entries can
be used without a stage-specific counting proof. -/
structure PastMovingLevel (U : Set ℝ) (η : ℝ) where
  size : ℕ
  horizon : ℕ
  width : ℝ
  arcs : MovingArcs U width η 2

/-- Positive clean windows for the initial arcs and any finite
history of actual moving arcs give nearby mixed seed labels. Only
the initial arcs require their separate comparison estimate. -/
theorem squareHorizon_mixed_choices_of_moving_history {ι : Type*} [Fintype ι]
    (A j : ℕ) (hA : 65536 ≤ A) (b : ℝ) (hb : 24 ≤ b)
    {U : Set ℝ} (hconv : Convex ℝ U) (hwin : U⊆initialTwistWindow) (e : ℝ)
    (ω : UnitAddCircle) (M L : ℕ) {η : ℝ} (past : ι→PastMovingLevel U η)
    (parent : ℝ→Set UnitAddCircle)
    (hsize : M+1+∑ a,((past a).size+1) ≤ 2*squareHorizon A j)
    (hRatio : ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ)+
      ∑ a, (((past a).size+2:ℕ):ℝ)/(((past a).horizon+1:ℕ):ℝ) ≤ 1/30)
    (hW : ∀ a, 0 < (past a).width)
    (hE₀ : e < 1/(4*b)) (hE : ∀ a, e ≤ (past a).width/8)
    (hret₀ : ∀ τ∈U, ∀ k : ℕ, 0 < k → k ≤ L →
      ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(k:ℤ) • ω))
    (hret : ∀ τ∈U, ∀ a, ∀ k : ℕ, 0 < k → k ≤ (past a).horizon →
      ∀ x∈(past a).arcs.region τ, ∀ y∈(past a).arcs.region τ,
        10*(past a).width < dist y (x+(k:ℤ) • ω))
    (hnest₀ : ∀ τ∈U, parent τ⊆firstCritical b τ)
    (hnest : ∀ τ∈U, ∀ a, parent τ⊆(past a).arcs.region τ) :
    ∀ t∈U, ∃ q : ℕ, SquareScheduleReturn A j q ∧ M < q ∧ (∀ a, (past a).size < q) ∧
      ∀ u∈U, |u-t|≤e →
        mixedSeedGap (parent u) (firstCritical b u) ω M q (1/(2*b)) ∧
        ∀ a, mixedSeedGap (parent u) ((past a).arcs.region u) ω (past a).size q (past a).width := by
  have hb₀ : 0 < b := by linarith
  let J (τ : ℝ) (a : Option ι) (i : InitialArcLabel) := a.elim
    (initialArc (initialBandRadius b) τ i) (fun a => (past a).arcs.piece τ i)
  let R (a : Option ι) := a.elim (13/b) (fun a => 4*(past a).width)
  let W (a : Option ι) := a.elim (3/b) (fun a => (past a).width)
  let Δ (a : Option ι) := a.elim (30/b) (fun a => 10*(past a).width)
  let ε (a : Option ι) := a.elim (1/(2*b)) (fun a => (past a).width)
  let D (a : Option ι) := a.elim L (fun a => (past a).horizon)
  let s (a : Option ι) := a.elim M (fun a => (past a).size)
  have hJ₀ (τ : ℝ) (hτ : τ∈U) : (⋃ i,J τ none i)=firstCritical b τ :=
    (firstCritical_four_arcs b τ hb (hwin hτ)).symm
  have hJ (τ : ℝ) (a : ι) : (⋃ i,J τ (some a) i)=(past a).arcs.region τ := rfl
  have hsize' : (∑ a,s a)+Fintype.card (Option ι) ≤ 2*squareHorizon A j := by
    rw [Fintype.sum_option,Fintype.card_option]
    change M+(∑ a,(past a).size)+(Fintype.card ι+1) ≤ _
    have h := hsize
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at h
    simp only [nsmul_one,Nat.cast_id] at h
    omega
  have hRatio' : (∑ a, ((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ)) ≤ 1/30 := by
    rw [Fintype.sum_option]
    exact hRatio
  have hW' (τ : ℝ) (hτ : τ∈U) (a : Option ι) (i : InitialArcLabel) :
      ∀ x∈J τ a i, ∀ y∈J τ a i, dist x y ≤ W a := by
    cases a with
    | none => exact fun _ hx _ hy => initialArc_dist_le b τ hb (hwin hτ) i hx hy
    | some a => exact (past a).arcs.width τ hτ i
  have hgap (a : Option ι) : 2*R a+W a≤Δ a := by
    cases a with
    | none =>
      change 2*(13/b)+3/b ≤ 30/b
      rw [show 2*(13/b)+3/b=29/b by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hb₀.le
    | some a =>
      change 2*(4*(past a).width)+(past a).width ≤ 10*(past a).width
      linarith only [hW a]
  have hret' (τ : ℝ) (hτ : τ∈U) (a : Option ι) (k : ℕ) (hk : 0 < k) (hkD : k ≤ D a) :
      ∀ x∈(⋃ i,J τ a i), ∀ y∈(⋃ i,J τ a i), Δ a < dist y (x+(k:ℤ) • ω) := by
    cases a with
    | none => rw [hJ₀ τ hτ]; exact hret₀ τ hτ k hk hkD
    | some a => rw [hJ]; exact hret τ hτ a k hk hkD
  have hnest' (u : ℝ) (hu : u∈U) (a : Option ι) : parent u ⊆ ⋃ i,J u a i := by
    cases a with
    | none => rw [hJ₀ u hu]; exact hnest₀ u hu
    | some a => rw [hJ]; exact hnest u hu a
  have hstable (a : Option ι) (t u : ℝ) (ht : t∈U) (hu : u∈U) (hnear : |u-t|≤e) (k : ℤ) :
      (∀ x∈(⋃ i,J t a i), ∀ y∈(⋃ i,J t a i), R a < dist y (x+k • ω)) →
      ∀ x∈(⋃ i,J u a i), ∀ y∈(⋃ i,J u a i), ε a < dist y (x+k • ω) := by
    cases a with
    | none =>
      rw [hJ₀ t ht,hJ₀ u hu]
      exact initialCleanWindow_stable b hb ω (hwin ht) (hwin hu) (hnear.trans_lt hE₀) k
    | some a =>
      rw [hJ,hJ]
      exact (past a).arcs.cleanWindow_stable (hW a) subset_rfl hconv hu ht (hnear.trans (hE a)) ω k
  intro t ht
  obtain ⟨q,hq,hOld,hkeep⟩ := squareHorizon_stable_mixed_choices A j hA e J parent ω R W Δ ε D s
    hsize' hRatio' hW' hgap hret' hnest' hstable t ht
  refine ⟨q,hq,hOld none,fun a => hOld (some a),?_⟩
  intro u hu hnear
  refine ⟨?_,?_⟩
  · have hh := hkeep u hu hnear none
    rwa [hJ₀ u hu] at hh
  · intro a
    have hh := hkeep u hu hnear (some a)
    rwa [hJ] at hh

/-- A uniform persistence radius is small enough for an old width
as soon as its return lies below the previous horizon. -/
theorem uniform_mixed_radius_le_width (b c : ℝ) (hb : 24 ≤ b) (hc : c ≤ 1/8)
    {H s : ℕ} (hs : s+1 ≤ H) :
    8*c*(b⁻¹)^H ≤ secondBaseDiameter b s/8 := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have hpie : b⁻¹≤1/Real.pi := by
    rw [one_div]
    exact inv_anti₀ Real.pi_pos (by linarith only [Real.pi_lt_four,hb])
  calc
    _ ≤ 1*(b⁻¹)^H := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    _ ≤ (b⁻¹)^(s/2+1) := by
      rw [one_mul]
      exact pow_le_pow_of_le_one (by positivity) hi (by omega)
    _ = (b⁻¹)^(s/2)*b⁻¹ := pow_succ _ _
    _ ≤ (b⁻¹)^(s/2)*(1/Real.pi) := mul_le_mul_of_nonneg_left hpie (by positivity)
    _ = _ := by unfold secondBaseDiameter; ring

theorem uniform_mixed_radius_le_first_width (b c : ℝ) (hb : 24 ≤ b) (hc : c ≤ 1/8)
    {H M : ℕ} (hM : 2*M+1 ≤ H) :
    8*c*(b⁻¹)^H ≤ firstHigherWidth b M/8 := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have hpie : b⁻¹≤1/(2*Real.pi) := by
    rw [one_div]
    exact inv_anti₀ (show 0 < 2*Real.pi by positivity) (by linarith only [Real.pi_lt_four,hb])
  calc
    _ ≤ 1*(b⁻¹)^H := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    _ ≤ (b⁻¹)^(2*M+1) := by rw [one_mul]; exact pow_le_pow_of_le_one (by positivity) hi hM
    _ = ((b⁻¹)^2)^M*b⁻¹ := by rw [pow_succ,pow_mul]
    _ ≤ ((b⁻¹)^2)^M*(1/(2*Real.pi)) := mul_le_mul_of_nonneg_left hpie (by positivity)
    _ = (4/Real.pi)*((b⁻¹)^2)^M/8 := by ring
    _ ≤ _ := by
      unfold firstHigherWidth
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (by positivity)) (by norm_num)

theorem uniform_mixed_radius_lt_initial (b c : ℝ) (hb : 24 ≤ b) (hc : c ≤ 1/8)
    {H : ℕ} (hH : 2 ≤ H) : 8*c*(b⁻¹)^H < 1/(4*b) := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have h4 : b⁻¹ < (1/4:ℝ) := by
    rw [←one_div]
    exact (div_lt_iff₀ hb₀).mpr (by linarith)
  calc
    _ ≤ 1*(b⁻¹)^H := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
    _ ≤ (b⁻¹)^2 := by rw [one_mul]; exact pow_le_pow_of_le_one (by positivity) hi hH
    _ = b⁻¹*b⁻¹ := by ring
    _ < b⁻¹*(1/4) := mul_lt_mul_of_pos_left h4 (by positivity)
    _ = _ := by ring

#print axioms squareHorizon_mixed_choices_of_moving_history
#print axioms uniform_mixed_radius_le_width
#print axioms uniform_mixed_radius_le_first_width
#print axioms uniform_mixed_radius_lt_initial

end
end AutonomousStrange.BaseProjective
