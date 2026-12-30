import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthSeedOrbits
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalStageInterval

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory SeparatedExcursions
open scoped BigOperators ENNReal
noncomputable section

def sixthRawHigherArcLift (b : ℝ) (p : Parameter) (M m n q r s : ℕ) (i : InitialArcLabel) : Set ℝ :=
  fifthHigherArcLift b p M m n q r i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' (Prod.fst '' sixthOverlap b p M m n q r s)

def sixthHigherArcLift (b : ℝ) (p : Parameter) (M m n q r s : ℕ) (i : InitialArcLabel) : Set ℝ :=
  fifthHigherArcLift b p M m n q r i ∩ ((↑) : ℝ→UnitAddCircle) ⁻¹' sixthHigherCritical b p M m n q r s

/-- The generic interval transition applies to the sixth level with
the actual fifth chart and endpoint equations. -/
theorem sixthHigherArcLift_geometry (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m n q r s L : ℕ}
    (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q) (hr : q < r) (hs : r < s)
    (hL : 120*(M+2) ≤ L+1) (hH : 120*(m+2) ≤ 1024*m+1)
    (hQ : 120*(n+2) ≤ 1024*n+1) (hP : 120*(q+2) ≤ 1024*q+1)
    (hRatio : (∑ j, ((sixthLegSize M m n q r j+2:ℕ):ℝ)/
      ((sixthLegHorizon L (1024*m) (1024*n) (1024*q) (1024*r) j+1:ℕ):ℝ)) ≤ 1/30)
    (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let p : Parameter := (α,a,τ)
    let S := fifthHigherArcLift b p M m n q r i
    FifthOverlapOrbitControl b p M m n q r L (1024*m) (1024*n) (1024*q) →
    SixthOverlapOrbitControl b p M m n q r s L →
    ∃ l uR, l∈S ∧ uR∈S ∧ l < uR ∧
      sixthRawHigherArcLift b p M m n q r s i=Icc l uR ∧
      sixthHigherArcLift b p M m n q r s i=Ioo l uR ∧
      secondOrientedUpper b α a τ s i l=0 ∧ secondOrientedLower b α a τ s i uR=0 := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let p : Parameter := (α,a,τ)
  let S := fifthHigherArcLift b p M m n q r i
  let J := fifthHigherCritical b p M m n q r
  let V := fourthHigherCritical b p M m n q
  intro hc hstage
  obtain ⟨l,uR,_,_,hlr,_,hS,hleft,hright⟩ := fifthHigherArcLift_geometry b α τ hb hτ
    hM hm hn hq hr hL hH hQ hP i hc
  change S=Ioo l uR at hS
  have hSc : closure S=Icc l uR := by rw [hS,closure_Ioo hlr.ne]
  have hor : if i.2=true then
      firstStripUpperDiff b α a id (fun _ => τ) r l=0 ∧
      firstStripLowerDiff b α a id (fun _ => τ) r uR=0
    else firstStripLowerDiff b α a id (fun _ => τ) r l=0 ∧
      firstStripUpperDiff b α a id (fun _ => τ) r uR=0 := by
    by_cases hi : i.2=true
    · simpa only [if_pos hi,secondOrientedUpper,secondOrientedLower] using And.intro hleft hright
    · simpa only [if_neg hi,secondOrientedUpper,secondOrientedLower,neg_eq_zero] using And.intro hleft hright
  have hJ (u : ℝ) (hu : u∈Ioo l uR) : (u:UnitAddCircle)∈J := (show u∈S from hS.symm ▸ hu).2
  have hArc (u : ℝ) (hu : u∈Ioo l uR) : (u:UnitAddCircle)∈initialArc (initialBandRadius b) τ i := by
    have hu' : u∈S := hS.symm ▸ hu
    exact ⟨u,hu'.1.1.1.1.1,rfl⟩
  have hchart (u : ℝ) (hu : u∈Icc l uR) (x : UnitAddCircle) (hx : x∈firstContracting b)
      (y : UnitAddCircle) (hy : y∈firstExpanding b) :
      dist (firstForwardStripCurve α a id (fun _ => τ) x r u) 0 < 1/4 ∧
      dist (firstBackwardStripCurve α a id (fun _ => τ) y r u) 0 < 1/4 := by
    have huC : u∈closure S := hSc.symm ▸ hu
    exact fifthCurves_small_on_parentClosure b α τ hb hτ hM hm hn hq hr i hx hy hc
      (closure_mono inter_subset_left huC)
  have hε : 0 < 1/(2*b) := by positivity
  have hJV : J⊆V := fifthHigherCritical_subset_fourth b p M m n q r
  have hmix := mixedSeedGap.mono_left (closure_mono hJV)
    (mixedSeedGap.closure_left hε hc.fifthMixed.initial)
  have hout := TerminalOverlapStage.interval_step b α τ hb hτ isOpen_interior
    (by omega : 0 < r) hs hRatio i hlr hJ hArc (by positivity : 0 < (1/(2*b))/2) hmix hstage hchart hor
  simpa only [←hS,sixthRawHigherArcLift,sixthHigherArcLift,sixthOverlap,sixthHigherCritical] using hout


theorem sixth_recovery_ratio_bound (M m n q r L : ℕ) (hr : 2 ≤ r)
    (hOld : (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
      ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40) :
    (∑ j, ((sixthLegSize M m n q r j+2:ℕ):ℝ)/
      ((sixthLegHorizon L (1024*m) (1024*n) (1024*q) (1024*r) j+1:ℕ):ℝ)) ≤ 1/30 := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
  simp only [sixthLegSize,sixthLegHorizon,Fin.snoc_castSucc,Fin.snoc_last]
  change (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
      ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ))+
      ((r+2:ℕ):ℝ)/((1024*r+1:ℕ):ℝ) ≤ 1/30
  have hh := scaleGap_ratio_bound 0 r (1024*r) hr (by unfold scaleGapMultiplier; omega)
  have hh' : ((r+2:ℕ):ℝ)/((1024*r+1:ℕ):ℝ) ≤ 1/512 := by
    simpa only [pow_zero,mul_one,one_div] using hh
  linarith only [hOld,hh']

theorem sixth_bulk_tail_budget (A M m n q r s : ℕ) (hA : 65536 ≤ A)
    (hOld : M+m+n+q+4 ≤ A) (hr : 2*scaleGapMultiplier 0*r ≤ squareHorizon A 1)
    (hs : SquareScheduleReturn A 1 s) :
    60*(∑ j, (sixthLegSize M m n q r j+2)) ≤ s := by
  let H := squareHorizon A 1
  have hH : 524288 ≤ H := by
    have ha : A^2=H := by simp [H,squareHorizon]
    rw [←ha,pow_two]
    exact (show 524288≤8*A by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have hAH : A+6≤H := by
    have ha : A^2=H := by simp [H,squareHorizon]
    rw [←ha,pow_two]
    exact (show A+6≤2*A by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have hr' : r≤H := by
    change 1024*r≤H at hr
    omega
  have hs' : 128*H ≤ s := by
    refine le_trans ?_ hs.1
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4*scaleGapMultiplier 1)).mpr
    rw [squareHorizon_succ]
    change (128*H)*(4*scaleGapMultiplier 1) ≤ H^2
    rw [show (128*H)*(4*scaleGapMultiplier 1)=524288*H by unfold scaleGapMultiplier; ring,pow_two]
    exact Nat.mul_le_mul_right _ hH
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
  simp only [sixthLegSize,Fin.snoc_castSucc,Fin.snoc_last]
  change 60*((M+2)+(m+2)+(n+2)+(q+2)+(r+2)) ≤ s
  omega

set_option maxRecDepth 4096 in
/-- Every retained sixth label has the actual strip widths and
literal interval geometry, with the partition and loss bound
unchanged. -/
theorem concrete_sixth_retained_geometry (σ : ℝ) (hσ : 0 < σ)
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
          ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
            let s := label j
            let J := fifthHigherCritical b (p τ) M m n q r
            SixthOverlapOrbitControl b (p τ) M m n q r s L ∧
            stripFiberWidthLE (criticalForwardStrip b (p τ) J s) ((b⁻¹)^(s/2)/2) ∧
            stripFiberWidthLE (criticalBackwardStrip b (p τ) J s) ((b⁻¹)^(s/2)/2) ∧
            ∀ i : InitialArcLabel,
              let S := fifthHigherArcLift b (p τ) M m n q r i
              ∃ l uR, l∈S ∧ uR∈S ∧ l < uR ∧
                sixthRawHigherArcLift b (p τ) M m n q r s i=Icc l uR ∧
                sixthHigherArcLift b (p τ) M m n q r s i=Ioo l uR ∧
                secondOrientedUpper b α a τ s i l=0 ∧ secondOrientedLower b α a τ s i uR=0 := by
  obtain ⟨B,hB,h⟩ := concrete_sixth_retained_orbits σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime,hU,hA,hOld,_,hrA,hRat,
    C,keep,label,left,right,hC,hpiece,hpair,hμ,hdata⟩ := h b hb α hα
  let A := fourthSelfHorizon b M
  have hrA' : 1024*r ≤ squareHorizon A 1 := hrA
  have hRatio := sixth_recovery_ratio_bound M m n q r L (by omega) hRat
  refine ⟨hb',m,n,q,r,v,C,keep,label,left,right,hC,hpiece,hpair,hμ,?_⟩
  intro j hj τ hτ
  dsimp only
  obtain ⟨hsTime,hs,hmix,hFifth,hSixth,_⟩ := hdata j hj τ hτ
  have hTail := sixth_bulk_tail_budget A M m n q r (label j) hA hOld hrA' hsTime
  obtain ⟨hF,hB⟩ := TerminalOverlapStage.strip_widths b α τ hb' hRatio hTail
    (by omega : 0 < label j) hSixth
  refine ⟨hSixth,hF,hB,?_⟩
  intro i
  exact sixthHigherArcLift_geometry b α τ hb' (hU ((hpiece j).1 hτ)) hM hm hn hq hr hs
    (by omega) (by omega) (by omega) (by omega) hRatio i hFifth hSixth

#print axioms sixthHigherArcLift_geometry
#print axioms concrete_sixth_retained_geometry

end
end AutonomousStrange.BaseProjective
