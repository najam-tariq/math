import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthRelativeMixed
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalHistoryAppend
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalOverlapStage

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

def sixthLegRegion (b : ℝ) (p : Parameter) (M m n q : ℕ) : Fin 5→Set UnitAddCircle :=
  Fin.snoc (fifthLegRegion b p M m n) (closure (fourthHigherCritical b p M m n q))

def sixthLegSize (M m n q r : ℕ) : Fin 5→ℕ := Fin.snoc (fifthLegSize M m n q) r

def sixthLegHorizon (L H Q P D : ℕ) : Fin 5→ℕ := Fin.snoc (fifthLegHorizon L H Q P) D

abbrev SixthOverlapOrbitControl (b : ℝ) (p : Parameter) (M m n q r s L : ℕ) : Prop :=
  TerminalOverlapStage b p (sixthLegRegion b p M m n q) (sixthLegSize M m n q r)
    (sixthLegHorizon L (1024*m) (1024*n) (1024*q) (1024*r))
    (fourthHigherCritical b p M m n q) (fifthHigherCritical b p M m n q r) r s

/-- The sixth scheme is the actual fifth history plus one appended
region. The generic orbit theorem then gives both real seed legs
and the inclusion of the sixth torus overlap in the fifth. -/
theorem sixthOrbit_of_selected_label (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q r s L : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (htime₂ : 40*(M+2) ≤ m) (hL : 512*(M+2) ≤ L+1) (hs : r < s)
    (hrOld : 2*scaleGapMultiplier 0*r ≤ squareHorizon (fourthSelfHorizon b M) 1)
    (hsTime : SquareScheduleReturn (fourthSelfHorizon b M) 1 s) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    FifthOverlapOrbitControl b p M m n q r L (1024*m) (1024*n) (1024*q) →
    SixthMixedSeedSeparation b p M m n q r s →
    (∀ k : ℕ, 0 < k → k ≤ squareHorizon (fourthSelfHorizon b M) 1 →
      ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
        10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    (∀ k : ℕ, 0 < k → k ≤ squareHorizon (fourthSelfHorizon b M) 2 →
      ∀ x∈fifthHigherCritical b p M m n q r, ∀ y∈fifthHigherCritical b p M m n q r,
        10*secondBaseDiameter b r < dist y (x+(k:ℤ) • (α:UnitAddCircle))) →
    SixthOverlapOrbitControl b p M m n q r s L := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let I₄ := fourthHigherCritical b p M m n q
  let I₅ := fifthHigherCritical b p M m n q r
  let A := fourthSelfHorizon b M
  let ω := (α:UnitAddCircle)
  let C := fifthLegRegion b p M m n
  let S := fifthLegSize M m n q
  intro hc hmix hold hself
  have hw₁ := firstHigherWidth_pos b hb₀ M
  have hw₂ := secondBaseDiameter_pos b hb₀ m
  have hw₃ := secondBaseDiameter_pos b hb₀ n
  have hw₄ := secondBaseDiameter_pos b hb₀ q
  have hw₅ := secondBaseDiameter_pos b hb₀ r
  have hWindow (i : Fin 4) : ∃ ε>0, mixedSeedGap I₅ (C i) ω (S i) s ε := by
    fin_cases i
    · exact ⟨_,by positivity,hmix.initial⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₁ hmix.first⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₂ hmix.second⟩
    · exact ⟨_,by positivity,mixedSeedGap.closure_right hw₃ hmix.third⟩
  have hTop : ∃ ε>0, mixedSeedGap I₅ (closure I₄) ω r s ε :=
    ⟨_,by positivity,mixedSeedGap.closure_right hw₄ hmix.fourth⟩
  have hrA : 1024*r ≤ squareHorizon A 1 := hrOld
  have hsA : s ≤ squareHorizon A 2 := by
    have hmul : s≤2*scaleGapMultiplier 1*s := by
      change s≤2048*s
      omega
    exact hmul.trans hsTime.2
  have hrpos : 0 < r := by omega
  have hsub : I₅⊆I₄ := fifthHigherCritical_subset_fourth b p M m n q r
  have hOb := fourthHigherClosure_excursion_obstruction b α τ hb hτ hM hm hn hq hr
    (by omega : 120*(M+2) ≤ L+1) (by omega : 120*(m+2) ≤ 1024*m+1)
    (by omega : 120*(n+2) ≤ 1024*n+1) (by omega : 120*(q+2) ≤ 1024*q+1) hc
  have hadd : TerminalSeedScheme b p (sixthLegRegion b p M m n q) (sixthLegSize M m n q r)
      (sixthLegHorizon L (1024*m) (1024*n) (1024*q) (1024*r)) I₅ r s :=
    hc.scheme.append hrpos hr.le hsub (by omega)
      (noShortReturn_closure_of_separation I₄ ω _ (by positivity : 0 < 10*secondBaseDiameter b q)
        (1024*r) (fun k hk hkr => hold k hk (hkr.trans hrA)))
      (noShortReturn_closure_of_separation I₅ ω _ (by positivity : 0 < 10*secondBaseDiameter b r)
        s (fun k hk hks => hself k hk (hks.trans hsA))) hWindow hTop hOb
  exact terminalOverlapStage_of_scheme b α τ hb hrpos hs hsub hadd

/-- Upgrade every retained label to an actual sixth orbit
certificate. The original partition, the relative loss, and the
stage-one radius bound are preserved. -/
theorem concrete_sixth_retained_orbits (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let A := fourthSelfHorizon b M
        let d := fifthMixedCellRadius b M m n L
        let c := sixthStartConstant L
        let U := Ioo (v-2*d) (v+2*d)
        let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧ 40*(M+2) ≤ m ∧
        U⊆initialTwistWindow ∧ 65536≤A ∧ M+m+n+q+4≤A ∧
        128*A ≤ r ∧ 2*scaleGapMultiplier 0*r ≤ squareHorizon A 1 ∧
        (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
          ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40 ∧
        ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ℕ) (left right : Fin C→ℝ),
          0 < C ∧
          (∀ j, Ioo (left j) (right j)⊆U ∧
            c*(b⁻¹)^(2*squareHorizon A 1) ≤ (right j-left j)/4) ∧
          Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
          (let retained := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
           0 < volume retained ∧ volume (U \ retained)≤(4:ℝ≥0∞)⁻¹*volume U) ∧
          ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
            SquareScheduleReturn A 1 (label j) ∧ r < label j ∧
            SixthMixedSeedSeparation b (p τ) M m n q r (label j) ∧
            FifthOverlapOrbitControl b (p τ) M m n q r L (2*512*m) (2*512*n) (2*512*q) ∧
            SixthOverlapOrbitControl b (p τ) M m n q r (label j) L ∧
            (∀ k : ℕ, 0 < k → k ≤ squareHorizon A 2 →
              ∀ x∈fifthHigherCritical b (p τ) M m n q r,
                ∀ y∈fifthHigherCritical b (p τ) M m n q r,
                  10*secondBaseDiameter b r < dist y (x+(k:ℤ) • (α:UnitAddCircle))) := by
  obtain ⟨B,hB,h⟩ := concrete_sixth_relative_mixed_partition σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime,hqA,hrSupport,hrA,hU,hA,hOld,hRat,
    C,keep,label,left,right,hC,hpiece,hpair,hμ,hcert⟩ := h b hb α hα
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime,hU,hA,hOld,hrSupport,hrA,hRat,C,keep,label,left,right,hC,hpiece,hpair,hμ,?_⟩
  intro j hj τ hτ
  obtain ⟨hsTime,hs,hmix,hc,_,hold,hself⟩ := hcert j hj τ hτ
  exact ⟨hsTime,hs,hmix,hc,sixthOrbit_of_selected_label b α τ hb' (hU ((hpiece j).1 hτ))
    hM hm hn hq hr htime hL hs hrA hsTime hc hmix hold hself,hself⟩

#print axioms sixthOrbit_of_selected_label
#print axioms concrete_sixth_retained_orbits

end
end AutonomousStrange.BaseProjective
