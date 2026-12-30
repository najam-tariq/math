import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthRelativeExclusion
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingHistoryChoices

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- Both sixth seed shifts avoid all five earlier regions. -/
structure SixthMixedSeedSeparation (b : ℝ) (p : Parameter) (M m n q r s : ℕ) : Prop where
  initial : mixedSeedGap (fifthHigherCritical b p M m n q r) (firstCritical b p.2.2)
    (p.1:UnitAddCircle) M s (1/(2*b))
  first : mixedSeedGap (fifthHigherCritical b p M m n q r) (firstHigherCritical b p M)
    (p.1:UnitAddCircle) m s (firstHigherWidth b M)
  second : mixedSeedGap (fifthHigherCritical b p M m n q r) (secondHigherCritical b p M m)
    (p.1:UnitAddCircle) n s (secondBaseDiameter b m)
  third : mixedSeedGap (fifthHigherCritical b p M m n q r) (thirdHigherCritical b p M m n)
    (p.1:UnitAddCircle) q s (secondBaseDiameter b n)
  fourth : mixedSeedGap (fifthHigherCritical b p M m n q r) (fourthHigherCritical b p M m n q)
    (p.1:UnitAddCircle) r s (secondBaseDiameter b q)

def sixthOverlap (b : ℝ) (p : Parameter) (M m n q r s : ℕ) : Set Torus :=
  criticalOverlap b p (fifthHigherCritical b p M m n q r) s

def sixthHigherCritical (b : ℝ) (p : Parameter) (M m n q r s : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' sixthOverlap b p M m n q r s)

theorem sixthHigherCritical_subset_fifth (b : ℝ) (p : Parameter) (M m n q r s : ℕ) :
    sixthHigherCritical b p M m n q r s ⊆ fifthHigherCritical b p M m n q r := by
  intro θ hθ
  obtain ⟨z,hz,rfl⟩ := interior_subset hθ
  exact criticalOverlap_phase_mem b p _ s hz

set_option maxRecDepth 4096 in
/-- Assemble the four actual previous moving regions on the common
fifth cell. The generic history lemma selects every sixth label
with the radius required by the uniform transition. -/
theorem sixth_mixed_labels_on_fifth_cell (b α : ℝ) (hb : 24 ≤ b)
    {M m n q r L : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 512*(M+2) ≤ L+1)
    (htime₂ : 40*(M+2) ≤ m) (htime₃ : 40*(M+m+4) ≤ n) (htime₄ : 80*(M+m+n+6) ≤ q)
    (hqA : 1024*q ≤ fourthSelfHorizon b M)
    (hrA : 2*scaleGapMultiplier 0*r ≤ squareHorizon (fourthSelfHorizon b M) 1)
    (hA : 65536 ≤ fourthSelfHorizon b M) (hAM : 8*M ≤ fourthSelfHorizon b M)
    (hOld : M+m+n+q+4 ≤ fourthSelfHorizon b M)
    (hRat : (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
          ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40)
    {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U) (hwin : U⊆initialTwistWindow)
    (hErr₂ : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    let a := scaleAnisotropy b (by linarith)
    let p (τ : ℝ) : Parameter := (α,a,τ)
    let A := fourthSelfHorizon b M
    let e := 8*sixthStartConstant L*(b⁻¹)^A
    (∀ τ∈U, FifthOverlapOrbitControl b (p τ) M m n q r L (2*512*m) (2*512*n) (2*512*q) ∧
      thirdRegionSelfSeparation b (p τ) M m n A ∧
      (∀ k : ℕ, 0 < k → k ≤ squareHorizon A 1 →
        ∀ x∈fourthHigherCritical b (p τ) M m n q, ∀ y∈fourthHigherCritical b (p τ) M m n q,
          10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle)))) →
    ∀ t∈U, ∃ s, SquareScheduleReturn A 1 s ∧ r < s ∧
      ∀ u∈U, |u-t|≤e → SixthMixedSeedSeparation b (p u) M m n q r s := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let A := fourthSelfHorizon b M
  let c := sixthStartConstant L
  let e := 8*c*(b⁻¹)^A
  let η := initialVelocityMargin/2
  let ω := (α:UnitAddCircle)
  let I₀ (τ : ℝ) := firstCritical b τ
  let I₁ (τ : ℝ) := firstHigherCritical b (p τ) M
  let I₂ (τ : ℝ) := secondHigherCritical b (p τ) M m
  let I₃ (τ : ℝ) := thirdHigherCritical b (p τ) M m n
  let I₄ (τ : ℝ) := fourthHigherCritical b (p τ) M m n q
  let I₅ (τ : ℝ) := fifthHigherCritical b (p τ) M m n q r
  intro hctrl
  have hErr₁ : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 := by
    have hle : firstHigherVelocityError b ≤ secondHigherVelocityError b := by
      unfold firstHigherVelocityError secondHigherVelocityError
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hErr₂
  have hL₀ : 40*(M+2) ≤ L+1 := by omega
  have hL₁ : 80*(M+2) ≤ L+1 := by omega
  have hH : 120*(m+2) ≤ 2*512*m+1 := by omega
  have hQ : 120*(n+2) ≤ 2*512*n+1 := by omega
  have hH' : 80*(m+2) ≤ 2*512*m+1 := by omega
  have hQ' : 80*(n+2) ≤ 2*512*n+1 := by omega
  have hFourth (τ : ℝ) (hτ : τ∈U) := (hctrl τ hτ).1.earlier
  have hThird (τ : ℝ) (hτ : τ∈U) := (hFourth τ hτ).earlier
  have hSecond (τ : ℝ) (hτ : τ∈U) := (hThird τ hτ).earlier
  have hInitial (τ : ℝ) (hτ : τ∈U) := (hSecond τ hτ).initial
  have hWidth₃ (τ : ℝ) (hτ : τ∈U) :=
    thirdStrips_exponential_fiber_width b α τ hb hL₁ hH' htime₃ (hThird τ hτ)
  have hWidth₄ (τ : ℝ) (hτ : τ∈U) :=
    fourthStrips_exponential_fiber_width b α τ hb hL₁ hH' hQ' htime₄ (hFourth τ hτ)
  let D₁ := firstHigherMovingArcs b α hb hM hU hwin hInitial hErr₁
  let D₂ := secondHigherMovingArcs b α hb hM hm hL₀ htime₂ hU hwin hSecond hErr₂
  let D₃ := thirdHigherMovingArcs b α hb hM hm hn hL₁ hH' hU hwin hThird hWidth₃ hErr₂
  let D₄ := fourthHigherMovingArcs b α hb hM hm hn hq hL₁ hH hQ hU hwin hFourth hWidth₄ hErr₂
  let past : Fin 4→PastMovingLevel U η :=
    ![⟨m,1024*m,firstHigherWidth b M,D₁⟩,⟨n,1024*n,secondBaseDiameter b m,D₂⟩,
      ⟨q,1024*q,secondBaseDiameter b n,D₃⟩,⟨r,1024*r,secondBaseDiameter b q,D₄⟩]
  have hI₁ (τ : ℝ) (hτ : τ∈U) : D₁.region τ=I₁ τ :=
    firstHigherMovingArcs_region b α hb hM hU hwin hInitial hErr₁ hτ
  have hI₂ (τ : ℝ) (hτ : τ∈U) : D₂.region τ=I₂ τ :=
    secondHigherMovingArcs_region b α hb hM hm hL₀ htime₂ hU hwin hSecond hErr₂ hτ
  have hI₃ (τ : ℝ) (hτ : τ∈U) : D₃.region τ=I₃ τ :=
    thirdHigherMovingArcs_region b α hb hM hm hn hL₁ hH' hU hwin hThird hWidth₃ hErr₂ hτ
  have hI₄ (τ : ℝ) (hτ : τ∈U) : D₄.region τ=I₄ τ :=
    fourthHigherMovingArcs_region b α hb hM hm hn hq hL₁ hH hQ hU hwin hFourth hWidth₄ hErr₂ hτ
  have hsize : M+1+∑ a,((past a).size+1) ≤ 2*squareHorizon A 1 := by
    have hAr : A+1 ≤ squareHorizon A 1 := by
      have h2 : 2*A ≤ A*A := Nat.mul_le_mul_right A (by omega)
      change A+1 ≤ A^2
      rw [pow_two]
      omega
    have hrMul : r ≤ 2*scaleGapMultiplier 0*r := by
      change r ≤ 1024*r
      omega
    have hrH : r ≤ squareHorizon A 1 := hrMul.trans hrA
    change M+m+n+q+4 ≤ A at hOld
    rw [Fin.sum_univ_four]
    change M+1+((m+1)+(n+1)+(q+1)+(r+1)) ≤ _
    omega
  have hrSeparation : 1024*r ≤ squareHorizon A 1 := hrA
  have hRat' : ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ)+
      ∑ a, (((past a).size+2:ℕ):ℝ)/(((past a).horizon+1:ℕ):ℝ) ≤ 1/30 := by
    rw [Fin.sum_univ_four]
    change ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ)+
      (((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ)+((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ)+
       ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)+((r+2:ℕ):ℝ)/((1024*r+1:ℕ):ℝ)) ≤ 1/30
    have hh := scaleGap_ratio_bound 0 r (1024*r) (by omega) (by unfold scaleGapMultiplier; omega)
    have hh' : ((r+2:ℕ):ℝ)/((1024*r+1:ℕ):ℝ) ≤ 1/512 := by
      simpa only [pow_zero,mul_one,one_div] using hh
    linarith only [hh',hRat]
  have hw (i : Fin 4) : 0 < (past i).width := by
    fin_cases i
    · exact firstHigherWidth_pos b hb₀ M
    · exact secondBaseDiameter_pos b hb₀ m
    · exact secondBaseDiameter_pos b hb₀ n
    · exact secondBaseDiameter_pos b hb₀ q
  have hc₈ : c≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have he₀ : e<1/(4*b) := uniform_mixed_radius_lt_initial b c hb hc₈ (by omega)
  have he (i : Fin 4) : e ≤ (past i).width/8 := by
    fin_cases i
    · exact uniform_mixed_radius_le_first_width b c hb hc₈ (by omega)
    · exact uniform_mixed_radius_le_width b c hb hc₈ (by omega)
    · exact uniform_mixed_radius_le_width b c hb hc₈ (by omega)
    · exact uniform_mixed_radius_le_width b c hb hc₈ (by omega)
  have hret₀ (τ : ℝ) (hτ : τ∈U) := (hFourth τ hτ).separations.initialSelf
  have hret (τ : ℝ) (hτ : τ∈U) (i : Fin 4) (k : ℕ) (hk : 0 < k) (hkD : k ≤ (past i).horizon) :
      ∀ x∈(past i).arcs.region τ, ∀ y∈(past i).arcs.region τ,
        10*(past i).width < dist y (x+(k:ℤ) • ω) := by
    fin_cases i
    · change ∀ x∈D₁.region τ, ∀ y∈D₁.region τ, 10*firstHigherWidth b M < _
      rw [hI₁ τ hτ]
      exact (hFourth τ hτ).separations.firstSelf k hk hkD
    · change ∀ x∈D₂.region τ, ∀ y∈D₂.region τ, 10*secondBaseDiameter b m < _
      rw [hI₂ τ hτ]
      exact (hFourth τ hτ).separations.secondSelf k hk hkD
    · change ∀ x∈D₃.region τ, ∀ y∈D₃.region τ, 10*secondBaseDiameter b n < _
      rw [hI₃ τ hτ]
      exact (hctrl τ hτ).2.1 k hk (hkD.trans hqA)
    · change ∀ x∈D₄.region τ, ∀ y∈D₄.region τ, 10*secondBaseDiameter b q < _
      rw [hI₄ τ hτ]
      exact (hctrl τ hτ).2.2 k hk (hkD.trans hrSeparation)
  have hsub₄ (τ : ℝ) : I₅ τ⊆I₄ τ := fifthHigherCritical_subset_fourth b (p τ) M m n q r
  have hsub₃ (τ : ℝ) : I₅ τ⊆I₃ τ := (hsub₄ τ).trans (fourthHigherCritical_subset_third b (p τ) M m n q)
  have hsub₂ (τ : ℝ) : I₅ τ⊆I₂ τ := (hsub₃ τ).trans (thirdHigherCritical_subset_second b (p τ) M m n)
  have hsub₁ (τ : ℝ) : I₅ τ⊆I₁ τ := (hsub₂ τ).trans (secondHigherCritical_subset_first b (p τ) M m)
  have hnest₀ (τ : ℝ) (_ : τ∈U) : I₅ τ⊆I₀ τ := (hsub₁ τ).trans (firstHigherCritical_subset_initial b (p τ) M)
  have hnest (τ : ℝ) (hτ : τ∈U) (i : Fin 4) : I₅ τ⊆(past i).arcs.region τ := by
    fin_cases i
    · change I₅ τ⊆D₁.region τ
      rw [hI₁ τ hτ]; exact hsub₁ τ
    · change I₅ τ⊆D₂.region τ
      rw [hI₂ τ hτ]; exact hsub₂ τ
    · change I₅ τ⊆D₃.region τ
      rw [hI₃ τ hτ]; exact hsub₃ τ
    · change I₅ τ⊆D₄.region τ
      rw [hI₄ τ hτ]; exact hsub₄ τ
  intro t ht
  obtain ⟨s,hs,_,hold,hmix⟩ := squareHorizon_mixed_choices_of_moving_history A 1 hA b hb
    hconv hwin e ω M L past I₅ hsize hRat' hw he₀ he hret₀ hret hnest₀ hnest t ht
  refine ⟨s,hs,hold 3,?_⟩
  intro u hu hnear
  obtain ⟨h₀,higher⟩ := hmix u hu hnear
  refine ⟨h₀,?_,?_,?_,?_⟩
  · have h₁ := higher 0
    change mixedSeedGap (I₅ u) (D₁.region u) ω m s (firstHigherWidth b M) at h₁
    rwa [hI₁ u hu] at h₁
  · have h₂ := higher 1
    change mixedSeedGap (I₅ u) (D₂.region u) ω n s (secondBaseDiameter b m) at h₂
    rwa [hI₂ u hu] at h₂
  · have h₃ := higher 2
    change mixedSeedGap (I₅ u) (D₃.region u) ω q s (secondBaseDiameter b n) at h₃
    rwa [hI₃ u hu] at h₃
  · have h₄ := higher 3
    change mixedSeedGap (I₅ u) (D₄.region u) ω r s (secondBaseDiameter b q) at h₄
    rwa [hI₄ u hu] at h₄

#print axioms sixthHigherCritical_subset_fifth
#print axioms sixth_mixed_labels_on_fifth_cell

end
end AutonomousStrange.BaseProjective
