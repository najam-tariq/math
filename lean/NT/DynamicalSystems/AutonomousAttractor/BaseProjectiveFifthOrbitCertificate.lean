import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthSeedOrbits

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- Specialize the fifth transition at any selected time. This
version works on any retained branch, not only the fixed-time cell. -/
theorem fifthOrbit_of_selected_time (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q r L K₁ K₂ K₃ K₄ : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (htime : 40*(M+2) ≤ m) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄)
    (hqu : 2*K₃*q ≤ fourthSelfHorizon b M) (hr : FifthReturnTimeBounds b M q K₄ r) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) →
    thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) →
    FifthMixedSeedSeparation b p M m n q r →
    (∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
      ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
        10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    FifthOverlapOrbitControl b p M m n q r L (2*K₁*m) (2*K₂*n) (2*K₃*q) := by
  dsimp only
  intro hc hs hmixed hself
  have hmul₁ : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hmul₂ : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hmul₃ : 128*q ≤ 2*K₃*q := Nat.mul_le_mul_right _ (by omega)
  have hrT : r ≤ fifthSelfHorizon b M := by
    have hmull : r ≤ 2*K₄*r := by
      conv_lhs => rw [← one_mul r]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hmull.trans hr.2.2.2
  exact fifthOverlap_orbit_control b α τ hb hτ hM hm hn hq hr.1 hL
    (by omega) (by omega) (by omega) hc (fun k hk hkP => hs k hk (hkP.trans hqu)) hmixed
    (fun k hk hkr => hself k hk (hkr.trans hrT))

/-- Both actual fifth legs, their counts, and torus nesting hold
on one concrete positive-measure cell. -/
theorem concrete_fifthOverlap_orbit_control (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hL : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧
        2*K₃*q ≤ fourthSelfHorizon b M ∧ 128*fourthSelfHorizon b M ≤ r ∧
        120*(m+2) ≤ 2*K₁*m+1 ∧ 120*(n+2) ≤ 2*K₂*n+1 ∧
        120*(q+2) ≤ 2*K₃*q+1 ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V, FifthOverlapOrbitControl b (α,scaleAnisotropy b (by linarith),τ)
          M m n q r L (2*K₁*m) (2*K₂*n) (2*K₃*q) := by
  obtain ⟨B,hB,h⟩ := concrete_fifth_with_fixed_seeds σ hσ M L K₁ K₂ K₃ K₄ hM hL hK₁ hK₂ hK₃ hK₄
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,htime,_,hn,_,_,hq,_,hqu,hr,hrlow,hrP,hrup,_,hVo,hVμ,hsub,hdata⟩ := h b hb α hα
  have hmul₁ : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hmul₂ : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hmul₃ : 128*q ≤ 2*K₃*q := Nat.mul_le_mul_right _ (by omega)
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr,hqu,hrlow,by omega,by omega,by omega,hVo,hVμ,hsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hs,hself,hmi⟩ := hdata τ hτ
  exact fifthOrbit_of_selected_time b α τ hb' (Ioo_subset_Icc_self (hsub hτ)) hM hm hn hq
    htime hL hK₁ hK₂ hK₃ hK₄ hqu ⟨hr,hrlow,hrP,hrup⟩ hc hs hmi hself

/-- Upgrade every retained label in the measured fifth parent
partition to a certificate of actual seed orbits, preserving the
partition and its exact loss bound. -/
theorem FifthRetainedParentFamily.certify_orbits (b α : ℝ) (hb : 24 ≤ b)
    {M m n q L K₁ K₂ K₃ K₄ : ℕ} {s : ℝ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (htime : 40*(M+2) ≤ m)
    (hL : 80*(M+2) ≤ L+1) (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄)
    (hqu : 2*K₃*q ≤ fourthSelfHorizon b M)
    (hU : Ioo (s-2*fourthMixedCellRadius b M m L) (s+2*fourthMixedCellRadius b M m L)⊆initialTwistWindow)
    (hfamily : FifthRetainedParentFamily b α (by linarith) M m n q L K₁ K₂ K₄ s) :
    let d := fourthMixedCellRadius b M m L
    let δ := min (fifthMixedCellRadius b M m n L) (fifthSelfCellRadius b M m L)
    let U := Ioo (s-2*d) (s+2*d)
    let A := fifthSelfHorizon b M
    let w := secondBaseDiameter b q
    ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ℕ) (left right : Fin C→ℝ),
      0 < C ∧ (C:ℝ) ≤ (4*d-2*δ)/δ+1 ∧
      (∀ j, Ioo (left j) (right j)⊆U ∧ left j < right j ∧ right j-left j ≤ δ ∧
        right j-left j=(4*d-2*δ)/(C:ℝ)) ∧
      Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
      volume (U \ ⋃ j, if keep j then Ioo (left j) (right j) else ∅) ≤
        ENNReal.ofReal (2*δ)+ENNReal.ofReal (128*(A:ℝ)*(12*w+8*δ)/(initialVelocityMargin/2)) ∧
      ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
        let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        FifthReturnTimeBounds b M q K₄ (label j) ∧
        FifthOverlapOrbitControl b p M m n q (label j) L (2*K₁*m) (2*K₂*n) (2*K₃*q) ∧
        (∀ k : ℕ, 0 < k → k ≤ A →
          ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
            10*w < dist y (x+(k:ℤ) • (α:UnitAddCircle))) := by
  dsimp only
  obtain ⟨C,keep,label,left,right,hC,hcard,hpiece,hpair,hloss,hlabel⟩ := hfamily
  refine ⟨C,keep,label,left,right,hC,hcard,hpiece,hpair,hloss,?_⟩
  intro j hj τ hτ
  obtain ⟨hr,hc,hs,hself,hmixed⟩ := hlabel j hj τ hτ
  exact ⟨hr,fifthOrbit_of_selected_time b α τ hb (hU ((hpiece j).1 hτ))
    hM hm hn hq htime hL hK₁ hK₂ hK₃ hK₄ hqu hr hc hs hmixed hself,hself⟩

#print axioms fifthOrbit_of_selected_time
#print axioms concrete_fifthOverlap_orbit_control
#print axioms FifthRetainedParentFamily.certify_orbits

end
end AutonomousStrange.BaseProjective
