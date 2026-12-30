import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdSeedOrbits

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- Nesting, band endpoints, and explicit bounds for actual third
seed trajectories. Neither a third crossing nor a width claim is
part of this orbit certificate. -/
structure ThirdOverlapOrbitControl (b : ℝ) (p : Parameter) (M m n L H : ℕ) : Prop where
  earlier : SecondOverlapOrbitControl b p M m L
  firstSelf : firstHigherSelfSeparation b p M H
  secondMixed : secondSeedMixedSeparation b p M m
  thirdInitialMixed : mixedSeedGap (secondHigherCritical b p M m) (firstCritical b p.2.2)
    (p.1:UnitAddCircle) M n (1/(2*b))
  nested : thirdOverlap b p M m n ⊆ secondOverlap b p M m
  forward : ∀ z∈criticalForwardSeed b p (secondHigherCritical b p M m) n,
    forwardGood b p z (n-m) ∧ forwardGood b p z (n-1) ∧
    excursionBadCount (n-1) (forwardGood b p z) ≤
      ((n-1)/(L+1)+1)*(M+2)+((n-1)/(H+1)+1)*(m+2)
  backward : ∀ z∈criticalBackwardSeed b p (secondHigherCritical b p M m) n,
    backwardGood b p z (n-m) ∧ backwardGood b p z n ∧
    excursionBadCount n (backwardGood b p z) ≤
      (n/(L+1)+1)*(M+1)+(n/(H+1)+1)*(m+1)
  schedule : ∀ inverse, ∀ z∈(if inverse
      then criticalBackwardSeed b p (secondHigherCritical b p M m) n
      else criticalForwardSeed b p (secondHigherCritical b p M m) n),
    let t := thirdLegEnd n inverse
    let mark := SeparatedExcursions.twoLevelGap (L+1) (H+1)
    (∀ k ≤ t, SeparatedExcursions.ClearAt (thirdLegMark b p M z inverse)
      (SeparatedExcursions.twoLevelRecovery M m (itineraryOffset inverse)) k →
      itineraryGood b p z inverse k) ∧
    ∀ a i, i<t → thirdLegMark b p M z inverse a i → i+mark a≤t

/-- The quantitative gaps from the same fixed third-time cell.
These retain the longer second-region horizon, which a single third
seed leg uses only through time n. -/
structure ThirdSeedSeparationData (b : ℝ) (p : Parameter) (M m n L H Q : ℕ) : Prop where
  initialSelf : ∀ k : ℕ, 0 < k → k ≤ L →
    ∀ x∈firstCritical b p.2.2, ∀ y∈firstCritical b p.2.2,
      30/b < dist y (x+(k:ℤ) • (p.1:UnitAddCircle))
  firstSelf : firstHigherSelfSeparation b p M H
  secondSelf : ∀ k : ℕ, 0 < k → k ≤ Q →
    ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
      10*secondBaseDiameter b m < dist y (x+(k:ℤ) • (p.1:UnitAddCircle))
  secondMixed : secondSeedMixedSeparation b p M m
  thirdInitialMixed : mixedSeedGap (secondHigherCritical b p M m) (firstCritical b p.2.2)
    (p.1:UnitAddCircle) M n (1/(2*b))
  thirdFirstMixed : mixedSeedGap (secondHigherCritical b p M m) (firstHigherCritical b p M)
    (p.1:UnitAddCircle) m n (firstHigherWidth b M)

theorem concrete_thirdOverlap_orbit_control_on_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (t : ℝ),
        let d := thirdMixedCellRadius b M L
        let V := Ioo (t-2*d) (t+2*d)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧
        m < n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧ thirdSelfHorizon b M/(4*K₂) ≤ n ∧
        0 < d ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          ThirdOverlapOrbitControl b p M m n L (2*K₁*m) ∧
          ThirdSeedSeparationData b p M m n L (2*K₁*m) (2*K₂*n) := by
  obtain ⟨B,hB,h⟩ := concrete_third_with_fixed_seeds σ hσ M L K₁ K₂ hM hspace hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,t,hm,htime,hmN,hn,hnup,hnlow,hdpos,hVo,hVv,hVsub,hV⟩ := h b hb α hα
  let d := thirdMixedCellRadius b M L
  let V := Ioo (t-2*d) (t+2*d)
  refine ⟨hb',m,n,t,hm,htime,hmN,hn,hnup,hnlow,hdpos,hVo,hVv,hVsub,?_⟩
  intro τ hτ
  have hw : τ∈initialTwistWindow := Ioo_subset_Icc_self (hVsub hτ)
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  have hd := hV τ hτ
  have hmult : n≤2*K₂*n := by
    conv_lhs => rw [←one_mul n]
    exact Nat.mul_le_mul_right _ (by omega)
  have hₙ : ∀ k : ℕ, 0 < k → k≤n →
      ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
        10*secondBaseDiameter b m < dist y (x+(k:ℤ) • (α:UnitAddCircle)) :=
    fun k hk hk' => hd.2.2.2.2.1 k hk (hk'.trans hmult)
  have hH : 2*m≤2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hL : 7*(M+2) ≤ L := by omega
  have hc := hd.2.2.2.1
  have hs := hd.2.1
  have hmixed := hd.2.2.1
  have hX := hd.2.2.2.2.2.1
  have hY := hd.2.2.2.2.2.2
  have hLeg (z : Torus) (inverse : Bool) :=
    thirdSeed_orbit_control b α τ hb' hw hM hm hn hL hH z inverse hc hs hmixed hₙ hX hY
  refine ⟨?_,⟨hd.1,hs,hd.2.2.2.2.1,hmixed,hX,hY⟩⟩
  refine ⟨hc,hs,hmixed,hX,thirdOverlap_subset_secondOverlap b α τ hb' hw hM hm hn hL hH hc hs hmixed hₙ hX hY,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hgood,hfinish,_,hcount,_⟩ := hLeg z false hz.2 hz.1
    exact ⟨hgood,hfinish,hcount⟩
  · intro z hz
    obtain ⟨hgood,hfinish,_,hcount,_⟩ := hLeg z true hz.2 hz.1
    exact ⟨hgood,hfinish,hcount⟩
  · intro inverse z hz
    cases inverse
    · have hh := hLeg z false hz.2 hz.1
      exact ⟨hh.2.2.1,hh.2.2.2.2⟩
    · have hh := hLeg z true hz.2 hz.1
      exact ⟨hh.2.2.1,hh.2.2.2.2⟩

theorem concrete_thirdOverlap_orbit_control (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (V : Set ℝ),
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧
        m < n ∧ thirdSelfHorizon b M/(4*K₂) ≤ n ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          ThirdOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ) M m n L (2*K₁*m) := by
  obtain ⟨B,hB,h⟩ := concrete_thirdOverlap_orbit_control_on_cell σ hσ M L K₁ K₂
    hM hspace hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,t,hm,htime,hmN,hn,_,hnlow,_,hVo,hVv,hVsub,hV⟩ := h b hb α hα
  exact ⟨hb',m,n,Ioo (t-2*thirdMixedCellRadius b M L) (t+2*thirdMixedCellRadius b M L),
    hm,htime,hmN,hn,hnlow,hVo,hVv,hVsub,fun τ hτ => (hV τ hτ).1⟩

#print axioms concrete_thirdOverlap_orbit_control_on_cell
#print axioms concrete_thirdOverlap_orbit_control

end
end AutonomousStrange.BaseProjective
