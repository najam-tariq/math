import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingTerminalHistory
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthBranchGeometry

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- The fifth endpoint and width results furnish the generic
moving-critical-region data on any open parameter cell where the
already chosen time is fixed. -/
def fifthMovingCriticalData (b α : ℝ) (hb : 24 ≤ b) (hb₀ : 0 < b) {M m n q r L H Q P : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ H+1) (hQ : 120*(n+2) ≤ Q+1)
    (hP : 120*(q+2) ≤ P+1)
    {U : Set ℝ} (hU : IsOpen U) (hwin : U⊆initialTwistWindow)
    (hctrl : ∀ τ∈U, FifthOverlapOrbitControl b (α,scaleAnisotropy b hb₀,τ) M m n q r L H Q P)
    (hwidth : ∀ τ∈U,
      let p := (α,scaleAnisotropy b hb₀,τ)
      let J := fourthHigherCritical b p M m n q
      stripFiberWidthLE (criticalForwardStrip b p J r) ((b⁻¹)^(r/2)/2) ∧
      stripFiberWidthLE (criticalBackwardStrip b p J r) ((b⁻¹)^(r/2)/2))
    (hErr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2) :
    MovingCriticalData b α hb₀ U (fun τ => fifthHigherCritical b (α,scaleAnisotropy b hb₀,τ) M m n q r)
      r (secondBaseDiameter b r) := by
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  let D := fifthHigherMovingArcs b α hb hM hm hn hq hr hL hH hQ hP hU hwin hctrl hwidth hErr
  let S (τ : ℝ) (i : InitialArcLabel) := fifthHigherArcLift b (p τ) M m n q r i
  have hGeom (τ : ℝ) (hτ : τ∈U) (i : InitialArcLabel) :
      S τ i=Ioo (D.left i τ) (D.right i τ) ∧
      secondOrientedUpper b α a τ r i (D.left i τ)=0 ∧
      secondOrientedLower b α a τ r i (D.right i τ)=0 := by
    obtain ⟨l,uR,_,_,hlr,_,he,hl,huR⟩ := fifthHigherArcLift_geometry b α τ hb (hwin hτ)
      hM hm hn hq hr hL hH hQ hP i (hctrl τ hτ)
    change S τ i=Ioo l uR at he
    have hD₁ : D.left i τ=l := by change sInf (S τ i)=l; rw [he,csInf_Ioo hlr]
    have hD₂ : D.right i τ=uR := by change sSup (S τ i)=uR; rw [he,csSup_Ioo hlr]
    rw [hD₁,hD₂]
    exact ⟨he,hl,huR⟩
  refine ⟨D,fun τ hτ => fifthHigherMovingArcs_region b α hb hM hm hn hq hr hL hH hQ hP
    hU hwin hctrl hwidth hErr hτ,fun _ _ => isOpen_interior,?_,?_,?_,?_,?_,?_⟩
  · intro τ hτ i
    exact (fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP
      hU hτ hwin hctrl i true).choose_spec.1.continuousAt
  · intro τ hτ i side
    cases side
    · exact fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl i false
    · exact fifthHigherEndpoint_velocity_close b α τ hb hM hm hn hq hr hL hH hQ hP hU hτ hwin hctrl i true
  · intro τ hτ i u hu
    have h := (hGeom τ hτ i).1.symm ▸ hu
    have hReal := (show u∈S τ i from h).1.1.1.1.1
    have hδ := initialBandRadius_pos_le hb
    have hl := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i false
    have hR := initialEndpoint_fundamental hδ.1.le hδ.2 (hwin hτ) i true
    exact ⟨hl.1.trans hReal.1.le,hReal.2.le.trans hR.2⟩
  · intro τ hτ i u hu
    have h : u∈S τ i := (hGeom τ hτ i).1.symm ▸ hu
    exact ⟨u,h.1.1.1.1.1,rfl⟩
  · intro τ hτ i u hu x hx y hy
    have hu' : u∈closure (S τ i) := by rwa [(hGeom τ hτ i).1]
    exact fifthCurves_small_on_parentClosure b α τ hb (hwin hτ)
      hM hm hn hq hr i hx hy (hctrl τ hτ) (closure_mono inter_subset_left hu')
  · intro τ hτ i
    exact (hGeom τ hτ i).2

set_option maxRecDepth 4096 in
/-- On the retained sixth branches, the actual fifth parent meets
the inputs of the generic moving transition. All children have the
actual sixth motion and the closed fifth-parent obstruction, with
no change to the retained partition or its measure bound. -/
theorem concrete_sixth_retained_motion (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let A := fourthSelfHorizon b M
        let d := fifthMixedCellRadius b M m n L
        let c := sixthStartConstant L
        let U := Ioo (v-2*d) (v+2*d)
        let a := scaleAnisotropy b (by linarith)
        let p (τ : ℝ) : Parameter := (α,a,τ)
        ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ℕ) (left right : Fin C→ℝ),
          0 < C ∧
          (∀ j, Ioo (left j) (right j)⊆U ∧
            c*(b⁻¹)^(2*squareHorizon A 1) ≤ (right j-left j)/4) ∧
          Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
          (let retained := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
           0 < volume retained ∧ volume (U \ retained)≤(4:ℝ≥0∞)⁻¹*volume U) ∧
          ∀ j, keep j=true →
            let V := Ioo (left j) (right j)
            let s := label j
            let J (τ : ℝ) := sixthHigherCritical b (p τ) M m n q r s
            Nonempty (MovingTerminalHistory b α (by linarith) V
              (fun τ => sixthLegRegion b (p τ) M m n q) (sixthLegSize M m n q r)
              (sixthLegHorizon L (1024*m) (1024*n) (1024*q) (1024*r))
              (fun τ => fourthHigherCritical b (p τ) M m n q)
              (fun τ => fifthHigherCritical b (p τ) M m n q r) J r s) ∧
              ∀ τ∈V,
              SquareScheduleReturn A 1 s ∧ r < s ∧
              SixthMixedSeedSeparation b (p τ) M m n q r s ∧
              SixthOverlapOrbitControl b (p τ) M m n q r s L ∧
              (∀ k : ℕ, 0 < k → k ≤ squareHorizon A 2 →
                ∀ x∈fifthHigherCritical b (p τ) M m n q r, ∀ y∈fifthHigherCritical b (p τ) M m n q r,
                  10*secondBaseDiameter b r < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
              ∀ z : Torus, z.1∈closure (fifthHigherCritical b (p τ) M m n q r) → z.1∉closure (J τ) →
                ¬ ((((baseReturn (p τ)).symm^[s-1]) z).2∈firstContracting b ∧
                   (((baseReturn (p τ))^[s+1]) z).2∈firstExpanding b) := by
  obtain ⟨A₀,hA₀,h⟩ := concrete_sixth_retained_orbits σ hσ M L hM hL
  let E := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max A₀ E,hA₀.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime,hU,hA,hOld,hrSupport,hrA,hRat,
    C,keep,label,left,right,hC,hpiece,hpair,hμ,hdata⟩ := h b ((le_max_left _ _).trans hb) α hα
  have hb₀ : 0 < b := by linarith
  let A := fourthSelfHorizon b M
  let a := scaleAnisotropy b hb₀
  let p (τ : ℝ) : Parameter := (α,a,τ)
  have hRatio := sixth_recovery_ratio_bound M m n q r L (by omega) hRat
  have hL₁ : 120*(M+2) ≤ L+1 := by omega
  have hH : 120*(m+2) ≤ 1024*m+1 := by omega
  have hQ : 120*(n+2) ≤ 1024*n+1 := by omega
  have hP : 120*(q+2) ≤ 1024*q+1 := by omega
  have hrTime : 80*(M+m+n+q+8) ≤ r := by
    change 128*A ≤ r at hrSupport
    change M+m+n+q+4 ≤ A at hOld
    change 65536 ≤ A at hA
    omega
  have hrA' : 1024*r ≤ squareHorizon A 1 := hrA
  have herr : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) ((le_max_right _ _).trans hb)
  refine ⟨hb',m,n,q,r,v,C,keep,label,left,right,hC,hpiece,hpair,hμ,?_⟩
  intro j hj
  dsimp only
  let s := label j
  let V := Ioo (left j) (right j)
  let G (τ : ℝ) := fifthHigherCritical b (p τ) M m n q r
  let F (τ : ℝ) := fourthHigherCritical b (p τ) M m n q
  have hV : V⊆initialTwistWindow := (hpiece j).1.trans hU
  have hV₀ : ((left j+right j)/2)∈V := by
    have hh := (hpiece j).2
    have hc := sixthStartConstant_pos (show 0 < L by omega)
    have hc' : 0 < sixthStartConstant L*(b⁻¹)^(2*squareHorizon A 1) :=
      mul_pos hc (pow_pos (inv_pos.mpr hb₀) _)
    change left j < (left j+right j)/2 ∧ (left j+right j)/2 < right j
    constructor <;> linarith only [hh,hc']
  have hsTime : SquareScheduleReturn A 1 s := (hdata j hj _ hV₀).1
  have hs : r < s := (hdata j hj _ hV₀).2.1
  have hTail := sixth_bulk_tail_budget A M m n q r s hA hOld hrA' hsTime
  have hFifth (τ : ℝ) (hτ : τ∈V) := (hdata j hj τ hτ).2.2.2.1
  have hSixth (τ : ℝ) (hτ : τ∈V) : SixthOverlapOrbitControl b (p τ) M m n q r s L :=
    (hdata j hj τ hτ).2.2.2.2.1
  have hwidth (τ : ℝ) (hτ : τ∈V) := fifthStrips_exponential_fiber_width b α τ hb'
    (by omega : 80*(M+2) ≤ L+1) (by omega : 120*(m+2) ≤ 1024*m+1)
    (by omega : 120*(n+2) ≤ 1024*n+1) (by omega : 120*(q+2) ≤ 1024*q+1) hrTime (hFifth τ hτ)
  let old := fifthMovingCriticalData b α hb' hb₀ hM hm hn hq hr hL₁ hH hQ hP isOpen_Ioo hV hFifth hwidth herr
  have hmixed (τ : ℝ) (hτ : τ∈V) : ∃ h : ℕ, ∃ ε>0, mixedSeedGap (closure (G τ))
      (firstCritical b τ) (α:UnitAddCircle) h r ε := by
    have hε : 0 < 1/(2*b) := by positivity
    have hGF : G τ⊆F τ := fifthHigherCritical_subset_fourth b (p τ) M m n q r
    exact ⟨M,_,half_pos hε,mixedSeedGap.mono_left (closure_mono hGF)
      (mixedSeedGap.closure_left hε (hFifth τ hτ).fifthMixed.initial)⟩
  obtain ⟨new,hinside,hproj⟩ := MovingCriticalData.child_step b α hb' hb₀ isOpen_Ioo hV herr
    (by omega : 0 < r) hs old hSixth hmixed hRatio hTail
  refine ⟨⟨⟨hSixth,new,fun _ _ => rfl,hproj⟩⟩,?_⟩
  intro τ hτ
  obtain ⟨hTime,hGT,hmix,h5,h6,hSelf⟩ := hdata j hj τ hτ
  exact ⟨hTime,hGT,hmix,h6,hSelf,critical_excursion_obstruction b (p τ) _ _ s (hproj τ hτ)⟩

#print axioms concrete_sixth_retained_motion

end
end AutonomousStrange.BaseProjective
