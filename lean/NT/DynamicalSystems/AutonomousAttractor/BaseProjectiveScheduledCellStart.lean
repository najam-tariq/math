import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveScheduledMovingCells
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthBranchMotion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- Quantitative data for the finite prefix before the squared
schedule starts. These are the literal sizes and widths in the
initial branch record, not auxiliary replacements for its marks. -/
structure FifthSchedulePrefix {b α : ℝ} {hb₀ : 0 < b} {c : ℝ} {A M L : ℕ} {U : Set ℝ}
    (D : ScheduledMovingCell b α hb₀ c A M L 0 3 U) (m n q : ℕ) : Prop where
  size_eq : D.size=fifthLegSize M m n q
  widths : ∀ i, (D.past i).width=(![firstHigherWidth b M,secondBaseDiameter b m,secondBaseDiameter b n] : Fin 3→ℝ) i
  split_eq : D.split=q
  first_cap : m ≤ firstNextReturnHorizon b M
  last_cap : q ≤ A
  lower : 40*(M+2) ≤ m
  order₁ : m ≤ n
  order₂ : n ≤ q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
/-- Install the actual fifth cell as stage zero of the reusable
iteration. Its four orbit marks are the initial arcs and the
closures of the first three moving higher regions. -/
theorem concrete_scheduledMovingCell_start (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0 < b) (m n q r : ℕ) (v d : ℝ),
        let A := fourthSelfHorizon b M
        let c := sixthStartConstant L
        let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
        let U := Ioo (v-2*d) (v+2*d)
        24 ≤ b ∧ 65536 ≤ A ∧ 8*M ≤ A ∧ (A:ℝ) ≤ b^(2*M) ∧
        0 < c ∧ c ≤ 1/8 ∧ 33/σ ≤ b ∧ 4608/(c*(initialVelocityMargin/2)) ≤ b ∧
        2+1024/(initialVelocityMargin/2) ≤ b ∧ 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 ∧
        c*(b⁻¹)^(2*squareHorizon A 0) ≤ d ∧ 0 < volume U ∧
        ∃ D : ScheduledMovingCell b α hb₀ c A M L 0 3 U,
          D.split=q ∧ D.next=r ∧ FifthSchedulePrefix D m n q ∧
          ∀ τ∈U, D.current τ=fifthHigherCritical b (p τ) M m n q r := by
  obtain ⟨B,hB,hStart⟩ := concrete_squareSchedule_start σ hσ M L hM hL
  let c := sixthStartConstant L
  let η := initialVelocityMargin/2
  let P : ℝ := 33/σ
  let Q : ℝ := 4608/(c*η)
  let E : ℝ := 2+1024/η
  let G : ℝ := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max B (max P (max Q (max E G))),hB.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbR := (le_max_right B (max P (max Q (max E G)))).trans hb
  have hbP := (le_max_left P (max Q (max E G))).trans hbR
  have hbQE := (le_max_right P (max Q (max E G))).trans hbR
  have hbQ := (le_max_left Q (max E G)).trans hbQE
  have hbEG := (le_max_right Q (max E G)).trans hbQE
  have hbE := (le_max_left E G).trans hbEG
  have hbG := (le_max_right E G).trans hbEG
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htm,htn,htq,hqA,hmN,hA,hM₁,hAb,hrMin,hrLo,hrHi,
    hOld,hRatio,hc,hd,hμ,hwin,_,hData⟩ := hStart b ((le_max_left _ _).trans hb) α hα
  have hb₀ : 0 < b := by linarith
  let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let A := fourthSelfHorizon b M
  let d := fifthMixedCellRadius b M m n L
  let U := Ioo (v-2*d) (v+2*d)
  have hU : U⊆initialTwistWindow := fun _ hτ => Ioo_subset_Icc_self (hwin hτ)
  have hc₈ : c ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hErr₂ : 2*secondHigherVelocityError b ≤ η :=
    velocityError_halved_gap b 608 hb' (by norm_num) hbG
  have hErr₁ : 2*firstHigherVelocityError b ≤ η := by
    have hle : firstHigherVelocityError b ≤ secondHigherVelocityError b := by
      unfold firstHigherVelocityError secondHigherVelocityError
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hErr₂
  have hL₀ : 40*(M+2) ≤ L+1 := by omega
  have hL₁ : 80*(M+2) ≤ L+1 := by omega
  have hL₂ : 120*(M+2) ≤ L+1 := by omega
  have hH : 120*(m+2) ≤ 1024*m+1 := by omega
  have hQ : 120*(n+2) ≤ 1024*n+1 := by omega
  have hP : 120*(q+2) ≤ 1024*q+1 := by omega
  have hrTime : 80*(M+m+n+q+8) ≤ r := by omega
  have hFifth (τ : ℝ) (hτ : τ∈U) :
      FifthOverlapOrbitControl b (p τ) M m n q r L (1024*m) (1024*n) (1024*q) := (hData τ hτ).2.1
  have hFourth (τ : ℝ) (hτ : τ∈U) := (hFifth τ hτ).earlier
  have hThird (τ : ℝ) (hτ : τ∈U) := (hFourth τ hτ).earlier
  have hSecond (τ : ℝ) (hτ : τ∈U) := (hThird τ hτ).earlier
  have hInitial (τ : ℝ) (hτ : τ∈U) := (hSecond τ hτ).initial
  have hWidth₃ (τ : ℝ) (hτ : τ∈U) :=
    thirdStrips_exponential_fiber_width b α τ hb' hL₁ (by omega : 80*(m+2) ≤ 1024*m+1) htn (hThird τ hτ)
  have hWidth₄ (τ : ℝ) (hτ : τ∈U) :=
    fourthStrips_exponential_fiber_width b α τ hb' hL₁
      (by omega : 80*(m+2) ≤ 1024*m+1) (by omega : 80*(n+2) ≤ 1024*n+1) htq (hFourth τ hτ)
  have hWidth₅ (τ : ℝ) (hτ : τ∈U) :=
    fifthStrips_exponential_fiber_width b α τ hb' hL₁ hH hQ hP hrTime (hFifth τ hτ)
  let I₁ (τ : ℝ) := firstHigherCritical b (p τ) M
  let I₂ (τ : ℝ) := secondHigherCritical b (p τ) M m
  let I₃ (τ : ℝ) := thirdHigherCritical b (p τ) M m n
  let I₄ (τ : ℝ) := fourthHigherCritical b (p τ) M m n q
  let I₅ (τ : ℝ) := fifthHigherCritical b (p τ) M m n q r
  let A₁ := firstHigherMovingArcs b α hb' hM isOpen_Ioo hU hInitial hErr₁
  let A₂ := secondHigherMovingArcs b α hb' hM hm hL₀ htm isOpen_Ioo hU hSecond hErr₂
  let A₃ := thirdHigherMovingArcs b α hb' hM hm hn hL₁
    (by omega : 80*(m+2) ≤ 1024*m+1) isOpen_Ioo hU hThird hWidth₃ hErr₂
  let A₄ := fourthHigherMovingArcs b α hb' hM hm hn hq hL₁ hH hQ isOpen_Ioo hU hFourth hWidth₄ hErr₂
  let A₅ := fifthMovingCriticalData b α hb' hb₀ hM hm hn hq hr hL₂ hH hQ hP isOpen_Ioo hU hFifth hWidth₅ hErr₂
  let old : Fin 3→PastMovingLevel U η :=
    ![⟨m,1024*m,firstHigherWidth b M,A₁⟩,⟨n,1024*n,secondBaseDiameter b m,A₂⟩,
      ⟨q,1024*q,secondBaseDiameter b n,A₃⟩]
  let J (τ : ℝ) := fifthLegRegion b (p τ) M m n
  let S := fifthLegSize M m n q
  let D := fifthLegHorizon L (1024*m) (1024*n) (1024*q)
  have h₁ (τ : ℝ) (hτ : τ∈U) : A₁.region τ=I₁ τ :=
    firstHigherMovingArcs_region b α hb' hM isOpen_Ioo hU hInitial hErr₁ hτ
  have h₂ (τ : ℝ) (hτ : τ∈U) : A₂.region τ=I₂ τ :=
    secondHigherMovingArcs_region b α hb' hM hm hL₀ htm isOpen_Ioo hU hSecond hErr₂ hτ
  have h₃ (τ : ℝ) (hτ : τ∈U) : A₃.region τ=I₃ τ :=
    thirdHigherMovingArcs_region b α hb' hM hm hn hL₁
      (by omega : 80*(m+2) ≤ 1024*m+1) isOpen_Ioo hU hThird hWidth₃ hErr₂ hτ
  have h₄ (τ : ℝ) (hτ : τ∈U) : A₄.region τ=I₄ τ :=
    fourthHigherMovingArcs_region b α hb' hM hm hn hq hL₁ hH hQ isOpen_Ioo hU hFourth hWidth₄ hErr₂ hτ
  let hist : MovingTerminalHistory b α hb₀ U J S D I₃ I₄ I₅ q r := {
    stage := fun τ hτ => ⟨(hFifth τ hτ).scheme,(hFifth τ hτ).nested,(hFifth τ hτ).leg⟩
    motion := A₅
    literal := fun _ _ => rfl
    projection := fun τ hτ =>
      (fifthOverlap_closed_parent_projection b α τ hb' (hU hτ) hM hm hn hq hr hL₁ hH hQ (hFifth τ hτ)).trans
      (fifthOverlap_projection_subset_closure b α τ hb' (hU hτ) hM hm hn hq hr hL₂ hH hQ hP (hFifth τ hτ))
  }
  have hA₀ : squareHorizon A 0=A := by simp [squareHorizon]
  refine ⟨hb₀,m,n,q,r,v,d,hb',hA,hM₁,hAb,hc,hc₈,hbP,hbQ,hbE,hErr₂,
    by rwa [hA₀],hμ,?_,?_⟩
  refine {
    level := J
    size := S
    horizon := D
    past := old
    previous := I₃
    parent := I₄
    current := I₅
    split := q
    next := r
    history := hist
    top := A₄
    top_eq := h₄
    window := hU
    increasing := hr
    time := ⟨hrLo,hrHi⟩
    initial_size := rfl
    initial_horizon := rfl
    past_size := by intro i; fin_cases i <;> rfl
    past_horizon := by intro i; fin_cases i <;> rfl
    past_region := ?_
    past_nest := ?_
    margin := ![1/(2*b),firstHigherWidth b M/2,secondBaseDiameter b m/2,secondBaseDiameter b n/2]
    initial_margin := rfl
    past_margin := by intro i; fin_cases i <;> rfl
    margin_pos := ?_
    seed_gap := ?_
    total := ?_
    ratios := ?_
    nearby := ?_
    top_nearby := uniform_mixed_radius_le_width b c hb' hc₈ (by rw [hA₀]; omega)
    initial_gap := fun τ hτ => (hFourth τ hτ).separations.initialSelf
    past_gap := ?_
    top_gap := fun τ hτ k hk hkD => (hData τ hτ).2.2.2 k hk (hkD.trans hrHi)
  }
  · intro τ hτ i
    fin_cases i
    · change closure (I₁ τ)=closure (A₁.region τ); rw [h₁ τ hτ]
    · change closure (I₂ τ)=closure (A₂.region τ); rw [h₂ τ hτ]
    · change closure (I₃ τ)=closure (A₃.region τ); rw [h₃ τ hτ]
  · intro τ hτ i
    have hτ₄ := hist.current_subset hτ
    have hτ₃ : I₅ τ⊆I₃ τ := hτ₄.trans (fourthHigherCritical_subset_third b (p τ) M m n q)
    have hτ₂ : I₅ τ⊆I₂ τ := hτ₃.trans (thirdHigherCritical_subset_second b (p τ) M m n)
    fin_cases i
    · change I₅ τ⊆A₁.region τ
      rw [h₁ τ hτ]
      exact hτ₂.trans (secondHigherCritical_subset_first b (p τ) M m)
    · change I₅ τ⊆A₂.region τ
      rw [h₂ τ hτ]
      exact hτ₂
    · change I₅ τ⊆A₃.region τ
      rw [h₃ τ hτ]
      exact hτ₃
  · intro i
    fin_cases i
    · change 0 < 1/(2*b)
      positivity
    · exact half_pos (firstHigherWidth_pos b hb₀ M)
    · exact half_pos (secondBaseDiameter_pos b hb₀ m)
    · exact half_pos (secondBaseDiameter_pos b hb₀ n)
  · intro τ hτ i
    have hmixed := (hFifth τ hτ).fifthMixed
    fin_cases i
    · exact hmixed.initial
    · exact mixedSeedGap.closure_right (firstHigherWidth_pos b hb₀ M) hmixed.first
    · exact mixedSeedGap.closure_right (secondBaseDiameter_pos b hb₀ m) hmixed.second
    · exact mixedSeedGap.closure_right (secondBaseDiameter_pos b hb₀ n) hmixed.third
  · rw [Fin.sum_univ_four,hA₀]
    change (M+2)+(m+2)+(n+2)+(q+2) ≤ 2*A
    omega
  · rw [Fin.sum_univ_four]
    change ((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ)+((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ)+
      ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ)+((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ) ≤ scheduledRatioBudget 0
    simpa only [scheduledRatioBudget,pow_zero,sub_self,mul_zero,add_zero] using hRatio
  · intro i
    rw [hA₀]
    fin_cases i
    · exact uniform_mixed_radius_le_first_width b c hb' hc₈ (by omega)
    · exact uniform_mixed_radius_le_width b c hb' hc₈ (by omega)
    · exact uniform_mixed_radius_le_width b c hb' hc₈ (by omega)
  · intro τ hτ i k hk hkD
    fin_cases i
    · change ∀ x∈A₁.region τ, ∀ y∈A₁.region τ, 10*firstHigherWidth b M < _
      rw [h₁ τ hτ]
      exact (hFourth τ hτ).separations.firstSelf k hk hkD
    · change ∀ x∈A₂.region τ, ∀ y∈A₂.region τ, 10*secondBaseDiameter b m < _
      rw [h₂ τ hτ]
      exact (hFourth τ hτ).separations.secondSelf k hk hkD
    · change ∀ x∈A₃.region τ, ∀ y∈A₃.region τ, 10*secondBaseDiameter b n < _
      rw [h₃ τ hτ]
      exact (hFifth τ hτ).thirdSelf k hk hkD
  · exact ⟨rfl,rfl,⟨rfl,fun i => by fin_cases i <;> rfl,rfl,hmN,by omega,htm,hn.le,hq.le⟩,fun _ _ => rfl⟩

#print axioms concrete_scheduledMovingCell_start

end
end AutonomousStrange.BaseProjective
