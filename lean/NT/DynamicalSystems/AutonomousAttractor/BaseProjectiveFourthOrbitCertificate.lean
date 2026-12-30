import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthSeedOrbits

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions MeasureTheory
open scoped BigOperators
noncomputable section

/-- The actual fourth seed has recovered both at the shorter
strip's split and at the terminal fiber in either direction. -/
theorem fourthSeed_orbit_control (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q L H Q : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1) (hQ : 2*n ≤ Q)
    (z : Torus) (inverse : Bool) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let t := thirdLegEnd q inverse
    let S := fourthLegSize M m n
    let D := fourthLegHorizon L H Q
    let mark := fourthLegMark b p M m z inverse
    let R := excursionRecovery S (itineraryOffset inverse)
    let good := itineraryGood b p z inverse
    ThirdOverlapOrbitControl b p M m n L H →
    ThirdSeedSeparationData b p M m n L H Q →
    FourthMixedSeedSeparation b p M m n q →
    (∀ k : ℕ, 0 < k → k ≤ q →
      ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
        10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    good 0 → markedPhase p z inverse t∈thirdHigherCritical b p M m n →
    good (q-n) ∧ good t ∧ (∀ k ≤ t, ClearAt mark R k → good k) ∧
      excursionBadCount t good ≤ ∑ a, (t/(D a+1)+1)*R a ∧
      (∀ a i, i < t → mark a i → i+(D a+1) ≤ t) ∧
    ClearAt mark R (q-n) ∧ fourthLegBeforeRecovery b p M m n z inverse t := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let I := firstCritical b τ
  let J := firstHigherCritical b p M
  let K := secondHigherCritical b p M m
  let V := thirdHigherCritical b p M m n
  let ω := (α:UnitAddCircle)
  let t := thirdLegEnd q inverse
  let S := fourthLegSize M m n
  let D := fourthLegHorizon L H Q
  let C := fourthLegRegion b p M m
  let mark := fourthLegMark b p M m z inverse
  let R := excursionRecovery S (itineraryOffset inverse)
  let good := itineraryGood b p z inverse
  intro hc hs hmix hself hstart ht
  have hw₁ := firstHigherWidth_pos b hb₀ M
  have hw₂ := secondBaseDiameter_pos b hb₀ m
  have hw₃ := secondBaseDiameter_pos b hb₀ n
  have htK := thirdHigherCritical_subset_second b p M m n ht
  have htJ := secondHigherCritical_subset_first b p M m htK
  have htI := firstHigherCritical_subset_initial b p M htJ
  have htC (a : Fin 3) : markedPhase p z inverse t∈C a := by
    fin_cases a
    · exact htI
    · exact subset_closure htJ
    · exact subset_closure htK
  have hN := fourthLegRegion_noShortReturn b p hb₀ hc.earlier.initialLong hs
  have hStartGap (a : Fin 3) : ∃ ε>0, mixedSeedGap V (C a) ω (S a) q ε := by
    fin_cases a
    · exact ⟨1/(2*b),by positivity,hmix.initial⟩
    · exact ⟨firstHigherWidth b M/2,by positivity,mixedSeedGap.closure_right hw₁ hmix.first⟩
    · exact ⟨secondBaseDiameter b m/2,by positivity,mixedSeedGap.closure_right hw₂ hmix.second⟩
  have hLead (a : Fin 3) (i : ℕ) (_ : i < t) (hi : mark a i) :
      itineraryLead (S a) inverse ≤ i := by
    obtain ⟨ε,hε,hg⟩ := hStartGap a
    exact itineraryLead_of_terminal_mixed p z inverse (S a) q ε hε hg ht
      (fourthLegMark_mem b p M m z inverse a i hi)
  have hN₃ := noShortReturn_closure_of_separation V ω _ (by positivity : 0 < 10*secondBaseDiameter b n)
    q hself
  have hNo (i : ℕ) (hi : i < t) : markedPhase p z inverse i∉closure V := by
    intro hiV
    have he := markedPhase_spaced p z inverse (closure V) q hN₃ hi hiV (subset_closure ht)
    cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] at he <;> omega
  obtain ⟨hgood,hcount,hbefore⟩ := fourthLeg_orbit_control b α τ hb hτ hM hm hn hL hH hQ
    z inverse t hc hs hLead hNo hstart
  have hEnd (a : Fin 3) (i : ℕ) (hi : i < t) (ha : mark a i) : i+(D a+1) ≤ t :=
    markedPhase_spaced p z inverse (C a) (D a) (hN a) hi
      (fourthLegMark_mem b p M m z inverse a i ha) (htC a)
  have hclearEnd : ClearAt mark R t := by
    intro a i hi ha
    have he := hEnd a i hi ha
    fin_cases a
    · change i+(L+1) ≤ t at he
      change i+itineraryRecovery M inverse ≤ t
      cases inverse <;> simp only [itineraryRecovery,Bool.false_eq_true,if_false,if_true] <;> omega
    · change i+(H+1) ≤ t at he
      change i+itineraryRecovery m inverse ≤ t
      cases inverse <;> simp only [itineraryRecovery,Bool.false_eq_true,if_false,if_true] <;> omega
    · change i+(Q+1) ≤ t at he
      change i+itineraryRecovery n inverse ≤ t
      cases inverse <;> simp only [itineraryRecovery,Bool.false_eq_true,if_false,if_true] <;> omega
  have hsplit : q-n ≤ t := by
    cases inverse <;> simp only [t,thirdLegEnd,Bool.false_eq_true,if_false,if_true] <;> omega
  have hclearSplit : ClearAt mark R (q-n) := by
    intro a i hi ha
    fin_cases a
    · change i+itineraryRecovery M inverse ≤ q-n
      exact itinerary_split_clear_of_terminal_mixed p z inverse M n q hq (1/(2*b)) (by positivity)
        hs.thirdInitialMixed htK ha.1 hi
    · change i+itineraryRecovery m inverse ≤ q-n
      exact itinerary_split_clear_of_terminal_mixed p z inverse m n q hq (firstHigherWidth b M/2) (by positivity)
        (mixedSeedGap.closure_right hw₁ hs.thirdFirstMixed) htK ha.1 hi
    · have he := hEnd 2 i (hi.trans_le hsplit) ha
      change i+(Q+1) ≤ t at he
      change i+itineraryRecovery n inverse ≤ q-n
      cases inverse <;>
        simp only [t,thirdLegEnd,itineraryRecovery,Bool.false_eq_true,if_false,if_true] at he ⊢ <;> omega
  exact ⟨hgood _ hsplit hclearSplit,hgood _ le_rfl hclearEnd,hgood,hcount,hEnd,hclearSplit,hbefore⟩

/-- A new pre-collision overlap lies in its shorter parent once
both actual seed orbits have the required bands at the split. -/
theorem criticalOverlap_subset_of_split_bands (b : ℝ) (p : Parameter)
    {J K : Set UnitAddCircle} {n q : ℕ} (hn : 0 < n) (hq : n ≤ q) (hK : K⊆J)
    (hF : ∀ x∈criticalForwardSeed b p K q, forwardGood b p x (q-n))
    (hB : ∀ y∈criticalBackwardSeed b p K q, backwardGood b p y (q-n)) :
    criticalOverlap b p K q ⊆ criticalOverlap b p J n := by
  let F := baseReturn p
  intro z hz
  have hzJ := hK (criticalOverlap_phase_mem b p K q hz)
  obtain ⟨x,hx,hxz⟩ := hz.1
  obtain ⟨y,hy,hyz⟩ := hz.2
  let a := (F^[q-n]) x
  let c := (F.symm^[q-n]) y
  have ha : (F^[n-1]) a=z := by
    dsimp only [a]
    rw [← iterate_add_apply,show n-1+(q-n)=q-1 by omega]
    exact hxz
  have hcc : (F.symm^[n+1]) c=z := by
    dsimp only [c]
    rw [← iterate_add_apply,show n+1+(q-n)=q+1 by omega]
    exact hyz
  have hFa : phaseOrbit p a.1 (n-1)=z.1 :=
    (baseReturn_first_iterate p a (n-1)).symm.trans (congrArg Prod.fst ha)
  have hBc : backPhaseOrbit p c.1 (n+1)=z.1 :=
    (baseReturn_symm_first_iterate p c (n+1)).symm.trans (congrArg Prod.fst hcc)
  exact ⟨⟨a,⟨hFa.symm ▸ hzJ,hF x hx⟩,ha⟩,⟨c,⟨hBc.symm ▸ hzJ,hB y hy⟩,hcc⟩⟩

structure FourthOverlapOrbitControl (b : ℝ) (p : Parameter) (M m n q L H Q : ℕ) : Prop where
  earlier : ThirdOverlapOrbitControl b p M m n L H
  separations : ThirdSeedSeparationData b p M m n L H Q
  fourthMixed : FourthMixedSeedSeparation b p M m n q
  thirdSelf : ∀ k : ℕ, 0 < k → k ≤ q →
    ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
      10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (p.1:UnitAddCircle))
  nested : fourthOverlap b p M m n q ⊆ thirdOverlap b p M m n
  leg : ∀ inverse, ∀ z∈(if inverse
      then criticalBackwardSeed b p (thirdHigherCritical b p M m n) q
      else criticalForwardSeed b p (thirdHigherCritical b p M m n) q),
    let t := thirdLegEnd q inverse
    let S := fourthLegSize M m n
    let D := fourthLegHorizon L H Q
    let mark := fourthLegMark b p M m z inverse
    let R := excursionRecovery S (itineraryOffset inverse)
    let good := itineraryGood b p z inverse
    good (q-n) ∧ good t ∧ (∀ k ≤ t, ClearAt mark R k → good k) ∧
      excursionBadCount t good ≤ ∑ a, (t/(D a+1)+1)*R a ∧
      (∀ a i, i < t → mark a i → i+(D a+1) ≤ t) ∧
      ClearAt mark R (q-n) ∧ fourthLegBeforeRecovery b p M m n z inverse t

/-- Quantitative self-separation for the third region. The full
fourth horizon is stronger than the bound used by a single seed. -/
def thirdRegionSelfSeparation (b : ℝ) (p : Parameter) (M m n D : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ D →
    ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
      10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (p.1:UnitAddCircle))

/-- The concrete fourth-time selection supplies nesting and all
orbit budgets simultaneously on the actual positive-measure cell. -/
theorem concrete_fourthOverlap_orbit_control_with_separation (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧
        n < q ∧ 128*thirdSelfHorizon b M ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        0 < e ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
          thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) := by
  obtain ⟨B,hB,h⟩ := concrete_fourth_with_fixed_seeds σ hσ M L K₁ K₂ K₃ hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,_,hqup,he,hVo,hVμ,hVsub,hdata⟩ := h b hb α hα
  have hK₁m : 128*m≤2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hK₂n : 128*n≤2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hH120 : 120*(m+2) ≤ 2*K₁*m+1 := by omega
  have hQ120 : 120*(n+2) ≤ 2*K₂*n+1 := by omega
  have hH : 80*(m+2) ≤ 2*K₁*m+1 := by omega
  refine ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hnup,hq,hqlow,hqup,hH120,hQ120,he,hVo,hVμ,hVsub,?_⟩
  intro τ hτ
  have hw : τ∈initialTwistWindow := Ioo_subset_Icc_self (hVsub hτ)
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let J := secondHigherCritical b p M m
  let K := thirdHigherCritical b p M m n
  obtain ⟨hc,hs,hsep,hmix⟩ := hdata τ hτ
  have hSelf (k : ℕ) (hk : 0 < k) (hkq : k≤q) :
      ∀ x∈K, ∀ y∈K, 10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
    have hmult : q≤2*K₃*q := by
      conv_lhs => rw [← one_mul q]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hsep k hk (hkq.trans (hmult.trans hqup))
  have hLeg (z : Torus) (inv : Bool) :=
    fourthSeed_orbit_control b α τ hb' hw hM hm hn hq hL hH (by omega : 2*n≤2*K₂*n)
      z inv hc hs hmix hSelf
  have hF (z : Torus) (hz : z∈criticalForwardSeed b p K q) :=
    hLeg z false hz.2 hz.1
  have hB (z : Torus) (hz : z∈criticalBackwardSeed b p K q) :=
    hLeg z true hz.2 hz.1
  have hNested : fourthOverlap b p M m n q ⊆ thirdOverlap b p M m n :=
    criticalOverlap_subset_of_split_bands b p (by omega) hq.le
      (thirdHigherCritical_subset_second b p M m n) (fun z hz => (hF z hz).1)
      (fun z hz => (hB z hz).1)
  refine ⟨⟨hc,hs,hmix,hSelf,hNested,?_⟩,hsep⟩
  intro inv z hz
  cases inv
  · exact hF z hz
  · exact hB z hz

theorem concrete_fourthOverlap_orbit_control (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧
        n < q ∧ 128*thirdSelfHorizon b M ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        0 < e ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V, FourthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ)
          M m n q L (2*K₁*m) (2*K₂*n) := by
  obtain ⟨B,hB,h⟩ := concrete_fourthOverlap_orbit_control_with_separation σ hσ M L K₁ K₂ K₃
    hM hL hK₁ hK₂ hK₃
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,s,hm,_,hmN,hn,_,hnup,hq,hqlow,hqup,hH,hQ,he,hVo,hVμ,hVsub,hdata⟩ := h b hb α hα
  exact ⟨hb',m,n,q,s,hm,hmN,hn,hnup,hq,hqlow,hqup,hH,hQ,he,hVo,hVμ,hVsub,
    fun τ hτ => (hdata τ hτ).1⟩

#print axioms fourthSeed_orbit_control
#print axioms criticalOverlap_subset_of_split_bands
#print axioms concrete_fourthOverlap_orbit_control
#print axioms concrete_fourthOverlap_orbit_control_with_separation

end
end AutonomousStrange.BaseProjective
