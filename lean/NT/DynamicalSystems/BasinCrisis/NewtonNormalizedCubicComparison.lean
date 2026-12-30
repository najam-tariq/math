import NT.DynamicalSystems.BasinCrisis.NewtonNormalizedPhysicalComparison
import NT.DynamicalSystems.BasinCrisis.CubicPhysicalChartJets
import NT.DynamicalSystems.BasinCrisis.NormalizedPostcriticalLift

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Filter Function Set
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

set_option maxHeartbeats 2300000 in
/-- The original physical map in the fully normalized phase-height
chart is close to the reference through order three. The graph map
error is read at the actual new input; the inverse chart budget is
read at its actual output, in the physical height band. -/
theorem normalized_physical_chart_cubic_jet_error (Y : x.AnalyticRead)
    (hs : 0 < s) (hD : D < 1) (hr : x.Real) (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (hsmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    {k : ℕ} {δ ε η : ℝ} {c : PhysicalSheetSlabCoordinates} (b : ContDiffBump c)
    (L : PhysicalSheetInput→LiftState)
    {w τ : ℝ} (S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ)
    (hF : ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L))
    {ref : PhysicalSheetInput→PhysicalSheetInput} {B e M N : ℝ}
    (hB : 1 ≤ B) (he : 0 ≤ e) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hRef : ContDiff ℝ 4 ref) (hRefJ : UniformChartPositiveJets ref 4 B)
    (p : PhysicalSheetInput) (hp : |p.1.1.2| ≤ M) :
    let φ := Y.phaseHomeomorph hs hD hRoom
    let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
    let T := sheetCoordinateMap (physicalSheetMap L) S.graph
    let d := newtonAxisJetFactor 3 s*D
    let Q : ℝ := 6*33^3
    let a := 17*d*(1+M)
    let v := (64+16*Q*(1+N)+Q+8*Q^2)*d
    a ≤ 1 →
    P p ∈ physicalLocalCylinder c b.rIn →
    |(T (P p)).1.1.2| ≤ N →
    (∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (T-ref) (P p)‖ ≤ e) →
    ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (Y.normalizedPhysicalChart hs hD hRoom L S.graph-ref) p‖ ≤
        32*cubicPartitionBudget*B*a+48*e+6*v*(48*(B+e))^3 := by
  dsimp only
  let φ := Y.phaseHomeomorph hs hD hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let G := phaseHeightUnpack φ Y.criticalHeight Y.criticalLogScale
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  let U := sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) S.graph
  let aF : PhysicalSheetInput→PhysicalSheetInput := P-id
  let aG : PhysicalSheetInput→PhysicalSheetInput := G-id
  let d := newtonAxisJetFactor 3 s*D
  let Q : ℝ := 6*33^3
  let a := 17*d*(1+M)
  let v := (64+16*Q*(1+N)+Q+8*Q^2)*d
  intro ha hpIn hOut hErr j hj
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (by
    have h := (newtonActive_dist_components hRoom).1
    simpa only [sub_zero] using h)
  have hd0 : 0 ≤ d := mul_nonneg ((zero_le_one : (0:ℝ)≤1).trans (newtonAxisJetFactor_one_le _ _)) hD0
  have hQ : 0 ≤ Q := by norm_num [Q]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hU := sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) (S.smooth)
  have hPp : sheetGraphCoords S.graph (P p) ∈ physicalLocalCylinder c b.rIn := hpIn
  have hLoc := physicalSlab_chart_germ b k δ ε η L S.graph S.smooth.continuous hPp
  rw [show sheetZeroCoords S.graph (sheetGraphCoords S.graph (P p))=P p from
    (sheetZeroHomeomorph S.graph S.smooth.continuous).right_inv _] at hLoc
  have hLoc' : U =ᶠ[𝓝 (P p)] T := hLoc
  have hRefErr : (U-ref) =ᶠ[𝓝 (P p)] (T-ref) := hLoc'.sub EventuallyEq.rfl
  have hOutU : |(U (P p)).1.1.2| ≤ N := by rw [hLoc'.eq_of_nhds]; exact hOut
  obtain ⟨hP,hG,_,hJets⟩ := Y.critical_phase_height_chart_bounds hs hD hr hRoom hsmall
  have haF : ContDiff ℝ 3 aF := hP.sub contDiff_id
  have haG : ContDiff ℝ 3 aG := hG.sub contDiff_id
  have ep : id+aF=P := by unfold aF; abel
  have eg : id+aG=G := by unfold aG; abel
  have hh₁ : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i aF p‖ ≤ a :=
    fun i hi => (hJets p M hM hp i (by omega)).1
  have hh₂ : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i (U-ref) (p+aF p)‖ ≤ e := by
    intro i hi
    rw [show p+aF p=P p by exact congrFun ep p,(hRefErr.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hErr i hi
  have hh₃ : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i aG (U (p+aF p))‖ ≤ v := by
    intro i hi
    rw [show p+aF p=P p by exact congrFun ep p]
    exact (hJets (U (P p)) N hN hOutU i (by omega)).2
  have hb := two_sided_chart_jet3_error_at hB ha0 ha he hv0 p hU hRef haF haG
    hRefJ hh₁ hh₂ hh₃ j hj
  rw [ep,eg] at hb
  have hOutG : (G∘U∘P) =ᶠ[𝓝 p] (G∘T∘P) := by
    have hp' : Tendsto P (𝓝 p) (𝓝 (P p)) := hP.continuous.continuousAt
    filter_upwards [hLoc'.comp_tendsto hp'] with q hq
    change G (U (P q))=G (T (P q))
    exact congrArg G hq
  have hOutE : ((G∘U∘P)-ref) =ᶠ[𝓝 p] ((G∘T∘P)-ref) :=
    hOutG.sub EventuallyEq.rfl
  rw [(hOutE.iteratedFDeriv ℝ j).eq_of_nhds] at hb
  exact hb

/-- Budget for the two successive coordinate comparisons on
the critical axis. The input has height zero; the actual output
in graph coordinates has absolute height at most D. -/
def normalizedAxisCubicBudget (s D A B σ w : ℝ) : ℝ :=
  let e := 16*A*σ
  let E := 32*cubicPartitionBudget*B*w+48*e+6*w*(48*(B+e))^3
  let d := newtonAxisJetFactor 3 s*D
  let Q : ℝ := 6*33^3
  let u := 17*d
  let v := (64+16*Q*(1+D)+Q+8*Q^2)*d
  32*cubicPartitionBudget*B*u+48*E+6*v*(48*(B+E))^3

/-- A single scalar smallness schedule for the cubic estimate.
The strip loss is included in d, and the constants depend on
the fixed chart/reference budgets, not on the orbit phase. -/
theorem normalizedAxisCubicBudget_small (A B : ℝ) (hA : 1≤A) (hB : 1≤B)
    (target : ℝ) (hTarget : 0<target) :
    ∃ t>0, t≤1/17 ∧ ∀ (s D σ w : ℝ), 0≤D → D≤1 →
      σ∈Icc 0 t → w∈Icc 0 t → newtonAxisJetFactor 3 s*D≤t →
      0≤normalizedAxisCubicBudget s D A B σ w ∧
        normalizedAxisCubicBudget s D A B σ w≤target := by
  let P := cubicPartitionBudget
  let Q : ℝ := 6*33^3
  let Cg := 32*P*B+48*(16*A)+6*(48*(B+16*A))^3
  let Cv := 64+32*Q+Q+8*Q^2
  let C := 32*P*B*17+48*Cg+6*Cv*(48*(B+Cg))^3
  have hP : 0≤P := zero_le_one.trans cubicPartitionBudget_one_le
  have hA₀ : 0≤A := zero_le_one.trans hA
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hQ₀ : 0≤Q := by dsimp [Q]; positivity
  have hCg₀ : 0≤Cg := by dsimp [Cg]; positivity
  have hCv₀ : 0≤Cv := by dsimp [Cv]; positivity
  have hC : 0<C := by
    have hP₁ : 1≤P := cubicPartitionBudget_one_le
    dsimp only [C]
    positivity
  let t := min (1/17:ℝ) (target/C)
  have ht₀ : 0<t := lt_min (by norm_num) (div_pos hTarget hC)
  have ht : t≤(1/17:ℝ) := min_le_left _ _
  have ht₁ : t≤1 := ht.trans (by norm_num)
  have hCt : C*t≤target := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨t,ht₀,ht,fun s D σ w hD hD₁ hσ hw hd => ?_⟩
  let d := newtonAxisJetFactor 3 s*D
  let e := 16*A*σ
  let Eg := 32*P*B*w+48*e+6*w*(48*(B+e))^3
  let u := 17*d
  let v := (64+16*Q*(1+D)+Q+8*Q^2)*d
  have hd₀ : 0≤d := mul_nonneg (zero_le_one.trans (newtonAxisJetFactor_one_le 3 s)) hD
  have he₀ : 0≤e := by dsimp [e]; exact mul_nonneg (by positivity) hσ.1
  have he : e≤16*A*t := mul_le_mul_of_nonneg_left hσ.2 (by positivity)
  have he₁ : e≤16*A := he.trans ((mul_le_mul_of_nonneg_left ht₁ (by positivity)).trans_eq (mul_one _))
  have hw₀ : 0≤w := hw.1
  have hw' : w≤t := hw.2
  have hEg₀ : 0≤Eg := by dsimp only [Eg]; positivity
  have hEg : Eg≤Cg*t := by
    calc
      Eg ≤ 32*P*B*t+48*(16*A*t)+6*t*(48*(B+16*A))^3 := by
        dsimp only [Eg]
        gcongr
      _ = _ := by dsimp only [Cg]; ring
  have hEg₁ : Eg≤Cg := hEg.trans ((mul_le_mul_of_nonneg_left ht₁ hCg₀).trans_eq (mul_one _))
  have hu₀ : 0≤u := mul_nonneg (by norm_num) hd₀
  have hu : u≤17*t := mul_le_mul_of_nonneg_left hd (by norm_num)
  have hv₀ : 0≤v := by dsimp only [v]; positivity
  have hv : v≤Cv*t := by
    calc
      v ≤ (64+16*Q*(1+1)+Q+8*Q^2)*t := by
        dsimp only [v]
        gcongr
      _ = _ := by dsimp [Cv]; ring
  change 0≤32*P*B*u+48*Eg+6*v*(48*(B+Eg))^3 ∧
    32*P*B*u+48*Eg+6*v*(48*(B+Eg))^3≤target
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 32*P*B*(17*t)+48*(Cg*t)+6*(Cv*t)*(48*(B+Cg))^3 := by gcongr
    _ = C*t := by dsimp only [C]; ring
    _ ≤ _ := hCt

set_option maxHeartbeats 2500000 in
/-- The original normalized real lift inherits a small third
derivative error on the exact continued axis from the existing
local four-jet budget and the displacement bounds. The same
calculation provides the uniform size bounds needed by the
moving slope theorem. -/
theorem actual_normalized_axis_cubic_from_local_jets (δ ε η : ℝ)
    (b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)) :
    ∃ A B : ℝ, 1≤A ∧ 1≤B ∧
      ∀ {s α D : ℝ} {x : NewtonLimitState s},
      ∀ (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates)),
        b.rIn=b0.rIn → b.rOut=b0.rOut →
      ∀ (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (_hReal : x.Real)
        (hRoom : dist x (newtonActiveSeed s α)≤D),
        newtonAxisJetFactor 3 s*D≤1/2 → 17*(newtonAxisJetFactor 3 s*D)≤1 →
        D<b.rIn →
      ∀ (k : ℕ) (R σ w τ : ℝ) (L : PhysicalSheetInput→LiftState),
        b.rOut<R → 0≤σ → 0≤w → w≤1 →
        ContDiffOn ℝ 4 L (physicalLocalCylinder (0,(0,α)) R) →
        (∀ p∈physicalLocalCylinder (0,(0,α)) R, ∀ j : ℕ, j≤4 →
          ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖≤σ) →
      ∀ S : PhysicalSmoothZeroSheet (physicalSlabLocalLift k δ ε η b L) w τ,
        (∀ θ, (Y.physicalCircleInput θ).2=S.graph (Y.physicalCircleInput θ).1) →
        (∀ θ, physicalSheetMap L (Y.physicalCircleInput θ)=Y.physicalCircleInput (θ+α)) →
        let Bk := max B (4*(k:ℝ)+1)
        let G := Y.normalizedBarrierMap hs hd hRoom L S.graph
        let G₀ := referenceRealLift k δ Y.criticalAngleParameter ε η Y.criticalHeightParameter
        let E := normalizedAxisCubicBudget s D A Bk σ w
        ContDiff ℝ 3 (physicalSlabLocalLift k δ ε η b L) ∧
        (∀ θ (j : ℕ), j≤3 → ‖iteratedFDeriv ℝ j (G-G₀) (barrierAxisPoint θ)‖≤E) ∧
        (∀ θ (j : ℕ), 2≤j → j≤3 → ‖iteratedFDeriv ℝ j G (barrierAxisPoint θ)‖≤Bk+E) := by
  obtain ⟨A,B,hA,hB,hRefBound,hGraph⟩ := physical_local_slab_cubic_jet_error δ ε η b0
  refine ⟨A,B,hA,hB,fun {s α D x} b hbi hbo Y hs hd hReal hRoom hSmall ha hdb k R σ w τ L hR hσ hw hw₁
    hLC hLoc S hS hK => ?_⟩
  dsimp only
  let Bk := max B (4*(k:ℝ)+1)
  let e := 16*A*σ
  let Eg := 32*cubicPartitionBudget*Bk*w+48*e+6*w*(48*(Bk+e))^3
  let E := normalizedAxisCubicBudget s D A Bk σ w
  let g := S.graph
  let ref := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let V := Y.normalizedPhysicalChart hs hd hRoom L g
  let U := Y.normalizedPhysicalChart hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g
  let P := phaseHeightPack (Y.phaseHomeomorph hs hd hRoom) Y.criticalHeight Y.criticalLogScale
  let T := sheetCoordinateMap (physicalSheetMap L) g
  let q := (Y.criticalHeightParameter,Y.criticalAngleParameter)
  let f := barrierFixedMap q U
  let G := Y.normalizedBarrierMap hs hd hRoom L g
  let G₀ := barrierFixedMap q ref
  have hBk : 1≤Bk := hB.trans (le_max_left _ _)
  have hR₄ : ContDiff ℝ 4 ref := physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 4)
  obtain ⟨hF,hE⟩ := hGraph _ b hbi hbo k R σ w τ L hR hσ hw hw₁ hLC hLoc S
  have hEG : 0≤Eg := by
    dsimp only [Eg,e]
    have hC : 0≤cubicPartitionBudget := zero_le_one.trans cubicPartitionBudget_one_le
    have he₀ : 0≤16*A*σ := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hA)) hσ
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
      (zero_le_one.trans hBk)) hw) (mul_nonneg (by norm_num) he₀))
      (mul_nonneg (mul_nonneg (by norm_num) hw) (pow_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans hBk) he₀)) _))
  obtain ⟨hP,hUnpack,_,_⟩ := Y.critical_phase_height_chart_bounds hs hd hReal hRoom hSmall
  have hUc : ContDiff ℝ 3 U := by
    unfold U normalizedPhysicalChart
    exact hUnpack.comp ((sheetCoordinateMap_contDiff (physicalSheetMap_contDiff hF) S.smooth).comp hP)
  have hfc : ContDiff ℝ 3 f := barrierFixedMap_contDiff q hUc
  have hG₀c : ContDiff ℝ 3 G₀ := barrierFixedMap_contDiff q (hR₄.of_le (by norm_num))
  obtain ⟨_,⟨_,hZ⟩,_⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  have hHt (θ : ℝ) : |Y.criticalHeight θ|≤D := by
    have hh := hZ θ 0 le_rfl
    simpa only [criticalHeight,norm_iteratedFDeriv_zero,Real.norm_eq_abs,newtonAxisJetFactor,one_mul] using hh
  have hD₀ : 0≤D := (abs_nonneg _).trans (hHt 0)
  have hPack (θ : ℝ) : P (Y.criticalAxisInput θ)=sheetZeroCoords g (Y.physicalCircleInput θ) :=
    Y.critical_phaseHeightPack_axis hs hd hRoom g hS θ
  have hPin (θ : ℝ) : P (Y.criticalAxisInput θ)∈physicalLocalCylinder (0,(0,α)) b.rIn := by
    rw [hPack θ]
    exact Y.physicalCircle_in_local_slab hs hReal hRoom hdb θ
  have hTP (θ : ℝ) : T (P (Y.criticalAxisInput θ)) = P (Y.criticalAxisInput (θ+α)) := by
    rw [hPack θ,hPack (θ+α)]
    change sheetZeroCoords g (physicalSheetMap L
      (sheetGraphCoords g (sheetZeroCoords g (Y.physicalCircleInput θ))))=_
    rw [show sheetGraphCoords g (sheetZeroCoords g (Y.physicalCircleInput θ))=Y.physicalCircleInput θ from
      (sheetZeroHomeomorph g S.smooth.continuous).left_inv _,hK]
  have hOut (θ : ℝ) : |(T (P (Y.criticalAxisInput θ))).1.1.2|≤D := by
    rw [hTP,hPack]
    exact hHt (θ+α)
  have hgerm (θ : ℝ) : U =ᶠ[𝓝 (Y.criticalAxisInput θ)] V :=
    Y.normalizedPhysicalChart_varyHeight_germ b hs hd hReal hRoom L g S.smooth.continuous _ rfl
      (by simpa only [criticalAxisInput,criticalHeightParameter,abs_zero,sub_self,
        mul_zero,max_self,add_zero] using hdb)
  have hV₃ (θ : ℝ) (j : ℕ) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j (V-ref) (Y.criticalAxisInput θ)‖≤E := by
    have h := Y.normalized_physical_chart_cubic_jet_error hs hd hReal hRoom hSmall b L S hF
      hBk hEG (show (0:ℝ)≤0 from le_rfl) hD₀ hR₄ (hRefBound k) (Y.criticalAxisInput θ)
      (by simp [criticalAxisInput]) (by simpa only [add_zero,mul_one] using ha)
      (hPin θ) (hOut θ) (hE _ (hPin θ)) j hj
    simpa only [add_zero,mul_one] using h
  have hF₃ (θ : ℝ) (j : ℕ) (hj : j≤3) :
      ‖iteratedFDeriv ℝ j (f-G₀) (barrierAxisPoint θ)‖≤E := by
    change ‖iteratedFDeriv ℝ j (barrierFixedMap q U-barrierFixedMap q ref) (barrierAxisPoint θ)‖≤E
    rw [barrierFixedMap_sub]
    refine (barrierFixedMap_jet_bound_at (hUc.sub (hR₄.of_le (by norm_num)))
      q (barrierAxisPoint θ) j hj).trans ?_
    change ‖iteratedFDeriv ℝ j (U-ref) (Y.criticalAxisInput θ)‖≤E
    rw [((hgerm θ).sub EventuallyEq.rfl).iteratedFDeriv ℝ j |>.eq_of_nhds]
    exact hV₃ θ j hj
  have hfG (θ : ℝ) : f =ᶠ[𝓝 (barrierAxisPoint θ)] G :=
    Y.normalizedBarrierMap_local_germ b hs hd hRoom hdb hReal L S.smooth.continuous hS θ
  refine ⟨hF,?_,?_⟩
  · intro θ j hj
    have h := hF₃ θ j hj
    rw [((hfG θ).sub EventuallyEq.rfl).iteratedFDeriv ℝ j |>.eq_of_nhds] at h
    exact h
  · intro θ j hj₀ hj
    have hRefj := (barrierFixedMap_jet_bound_at hR₄ q (barrierAxisPoint θ) j (by omega : j≤(4:ℕ))).trans
      (hRefBound k _ _ (by omega) (by omega))
    have hSum : f=(f-G₀)+G₀ := (sub_add_cancel _ _).symm
    have hjt : (j:WithTop ℕ∞)≤3 := by exact_mod_cast hj
    have hAdd : iteratedFDeriv ℝ j ((f-G₀)+G₀) (barrierAxisPoint θ) =
        iteratedFDeriv ℝ j (f-G₀) (barrierAxisPoint θ) +
          iteratedFDeriv ℝ j G₀ (barrierAxisPoint θ) := by
      exact congrFun (iteratedFDeriv_add ((hfc.sub hG₀c).of_le hjt) (hG₀c.of_le hjt)) _
    change ‖iteratedFDeriv ℝ j G (barrierAxisPoint θ)‖≤Bk+E
    rw [←((hfG θ).iteratedFDeriv ℝ j).eq_of_nhds,hSum,hAdd]
    exact (norm_add_le _ _).trans ((add_le_add (hF₃ θ j hj) hRefj).trans_eq (add_comm _ _))

#print axioms normalized_physical_chart_cubic_jet_error
#print axioms actual_normalized_axis_cubic_from_local_jets
#print axioms normalizedAxisCubicBudget_small

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
