import NT.DynamicalSystems.BasinCrisis.PhysicalSupportPlaques
import NT.DynamicalSystems.BasinCrisis.ContinuedZeroSheet
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1850000 in
/-- A complete chart in the physical support has a middle half
that expands across a near-zero center sheet. All points in
the crossing are actual iterates in the same support. -/
theorem RealizedBandCenterLaw.physical_support_meets_zero_sheet
    {L : LiftState→LiftState} {F : State→State} (hL : ContDiff ℝ 2 L) (hF : Continuous F)
    (hLift : Semiconj liftProjection L F)
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {Λ A B H : ℝ} (D : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H)
    (law : RealizedBandCenterLaw L F 0 highTop hIn)
    {g : UpperSheetCenter→ℝ} (hg : Continuous g) (hWidth : ∀ z, |g z|≤1/4) :
    ∃ z : UpperSheetCenter, centerSheetEmbedding g z∈
      ((law.law.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure State) : Measure State).support := by
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  let S := (m : Measure State).support
  have hInv : MeasurePreserving F (m : Measure State) (m : Measure State) :=
    (law.physical_law_ergodic hF.measurable).toMeasurePreserving
  have hS : MapsTo F S S := by
    have h := support_mapsTo_map hF (m : Measure State)
    rw [hInv.map_eq] at h
    exact h
  obtain ⟨Γ,hWrap,_,hFull⟩ := law.exists_complete_chart_in_physical_support
  obtain ⟨v,hV,hRep⟩ := complete_chart_middle_lift Γ hWrap
  let I := Icc (1/4:ℝ) (3/4)
  have hForward (x : ℝ) (hx : x∈I) (k : ℕ) : (L^[k]) (x,v x)∈liftHeightBand 0 highTop := by
    change liftProjection ((L^[k]) (x,v x))∈physicalWindow 0 highTop
    rw [hLift.iterate_right,hRep x hx]
    exact (hIn.iterate k) ((Γ 0).1 (unitize x)).property
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt D.expander).atTop_mul_const
    (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 2).exists
  let Q (x : ℝ) := (L^[n]) (x,v x)
  have hVwidth : ‖v (3/4)-v (1/4)‖≤(3/4:ℝ)-1/4 := by
    have h := hV.dist_le_mul (3/4) (by norm_num) (1/4) (by norm_num)
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ)≤3/4-1/4)] using h
  have hWide : 2≤(Q (3/4)).1-(Q (1/4)).1 := by
    have h := (lift_cone_iterate_expansion_and_slope hL (liftHeightBand_convex _ _) D
      (1/4,v (1/4)) (3/4,v (3/4)) (hForward (1/4) (by norm_num [I]))
      (hForward (3/4) (by norm_num [I])) (by norm_num) hVwidth n).1
    change Λ^n*((3/4:ℝ)-1/4)≤(Q (3/4)).1-(Q (1/4)).1 at h
    exact hn.trans ((by norm_num : (3/4:ℝ)-1/4=1/2) ▸ h)
  let z (x : ℝ) : UpperSheetCenter :=
    (((Q x).2.1:Circle),projIcc 0 highTop (by norm_num) (Q x).2.2)
  have hQ : ContinuousOn Q I := (hL.continuous.iterate n).comp_continuousOn
    (continuous_id.continuousOn.prodMk hV.continuousOn)
  have hz : ContinuousOn z I :=
    ((AddCircle.continuous_mk' (p:=1)).comp_continuousOn hQ.snd.fst).prodMk
      (continuous_projIcc.comp_continuousOn hQ.snd.snd)
  let f (x : ℝ) := (Q x).1-g (z x)
  have hf : ContinuousOn f I := hQ.fst.sub (hg.comp_continuousOn hz)
  let j : ℤ := ⌈(Q (1/4)).1+1/4⌉
  have hL' : f (1/4)≤(j:ℝ) := by
    have h := Int.le_ceil ((Q (1/4)).1+1/4)
    have h' := (abs_le.mp (hWidth (z (1/4)))).1
    dsimp only [f,j]
    linarith only [h,h']
  have hR' : (j:ℝ)≤f (3/4) := by
    have h := Int.ceil_lt_add_one ((Q (1/4)).1+1/4)
    have h' := (abs_le.mp (hWidth (z (3/4)))).2
    dsimp only [f,j]
    linarith only [h,h',hWide]
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ)≤3/4) hf ⟨hL',hR'⟩
  have hMem : liftProjection (Q x)∈S := by
    dsimp only [Q]
    rw [hLift.iterate_right,hRep x hx]
    exact (hS.iterate n) (hFull (unitize x))
  refine ⟨z x,?_⟩
  have he : liftProjection (Q x)=centerSheetEmbedding g (z x) := by
    have hh : (Q x).1=g (z x)+(j:ℝ) := by dsimp only [f] at hEq; linarith only [hEq]
    have hHt : (Q x).2.2∈Icc 0 highTop := hForward x hx n
    have hj : ((j:ℝ):Circle)=0 := (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
    apply Prod.ext
    · change ((Q x).1:Circle)=(g (z x):Circle)
      rw [hh,AddCircle.coe_add,hj,add_zero]
    · change (((Q x).2.1:Circle),(Q x).2.2)=((z x).1,(z x).2.val)
      simp only [z,projIcc_of_mem _ hHt]
  exact he ▸ hMem

theorem support_subset_trapCore_of_carried {F : State→State} (hF : Continuous F)
    {B : Set State} (hB : IsCompact B)
    (m : ProbabilityMeasure State) (hInv : MeasurePreserving F (m : Measure State) (m : Measure State))
    (hCarry : (m : Measure State) Bᶜ=0) : (m : Measure State).support⊆trapCore F B := by
  intro x hx
  apply mem_trapCore.mpr
  intro n
  have hK : IsCompact (forwardImage F B n) := forwardImage_compact hF hB n
  have hZero : (m : Measure State) (forwardImage F B n)ᶜ=0 := by
    rw [←(hInv.iterate n).map_eq,Measure.map_apply (hInv.iterate n).measurable hK.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (fun y hy hby => hy ⟨y,hby,rfl⟩) hCarry
  by_contra hNot
  rw [Measure.support_eq_forall_isOpen] at hx
  exact (hx _ hNot hK.isClosed.isOpen_compl).ne' hZero

set_option maxHeartbeats 1000000 in
/-- Every nonempty closed forward-invariant part of an irrational
circle rotation is the whole circle. Compactness supplies the
onto core before applying the dense integer orbit. -/
theorem irrational_rotation_closed_trap_eq_univ
    {α : ℝ} (hα : Irrational α) {S : Set Circle} (hS : IsClosed S) (hne : S.Nonempty)
    (hF : MapsTo (fun t : Circle => t+(α:Circle)) S S) : S=univ := by
  let T (x : Circle) := x+(α:Circle)
  have hT : Continuous T := continuous_id.add continuous_const
  let K := trapCore T S
  have hC : IsCompact K := trapCore_compact hT hS.isCompact
  have hOnto : T '' K=K := trapCore_image_eq hT hS.isCompact hF
  obtain ⟨x,hx⟩ := trapCore_nonempty hT hS.isCompact hne hF
  have hEach (n : ℤ) : x+n • (α:Circle)∈K := by
    induction n using Int.induction_on with
    | zero => simpa only [zero_zsmul,add_zero] using hx
    | succ n ih =>
      have he : T (x+n • (α:Circle))∈K := hOnto ▸ mem_image_of_mem T ih
      simpa only [T,add_zsmul,one_zsmul,add_assoc] using he
    | pred n ih =>
      obtain ⟨y,hy,he⟩ := hOnto.symm ▸ ih
      have he' : y = x+(-(n:ℤ)-1) • (α:Circle) := by
        change y+(α:Circle)=x+(-(n:ℤ)) • (α:Circle) at he
        calc
          y = (y+(α:Circle))-(α:Circle) := (add_sub_cancel_right _ _).symm
          _ = _ := by rw [he,sub_zsmul,one_zsmul]; abel
      exact he' ▸ hy
  have hd : DenseRange (fun n : ℤ => n • (α:Circle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa only [div_one] using hα)
  have hTrans : Surjective (fun y : Circle => x+y) := fun y =>
    ⟨y-x,by abel⟩
  have hd' : DenseRange (fun n : ℤ => x+n • (α:Circle)) :=
    hTrans.denseRange.comp hd (continuous_const.add continuous_id)
  have hAll : univ⊆K := by
    intro y _
    exact closure_minimal (range_subset_iff.mpr hEach) hC.isClosed (hd' y)
  exact univ_subset_iff.mp (hAll.trans (trapCore_subset T S))

def centerAtHeightZero (θ : Circle) : UpperSheetCenter := (θ,⟨0,by norm_num⟩)

set_option maxHeartbeats 1100000 in
/-- On an invariant center sheet, strictly downward height drift
at every positive height forces its intersection with the support
to meet the zero circle. Irrational rotation fills the circle. -/
theorem physical_support_contains_neutral_circle
    {F : State→State} (hF : Continuous F)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    {g : UpperSheetCenter→ℝ} (hg : Continuous g)
    (hSheet : Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F)
    (m : ProbabilityMeasure State) (hm : MeasurePreserving F (m : Measure State) (m : Measure State))
    (hMeet : ∃ z, centerSheetEmbedding g z∈(m : Measure State).support)
    (hDrift : ∀ z : UpperSheetCenter, 0<z.2.val → (centerSheetUpdate F hIn g z).2.val<z.2.val)
    {α : ℝ} (hα : Irrational α)
    (hRot : ∀ θ, centerSheetUpdate F hIn g (centerAtHeightZero θ)=centerAtHeightZero (θ+(α:Circle))) :
    ∀ θ, centerSheetEmbedding g (centerAtHeightZero θ)∈(m : Measure State).support := by
  let S := centerSheetEmbedding g ⁻¹' (m : Measure State).support
  have hC : IsClosed S := (m : Measure State).isClosed_support.preimage (centerSheetEmbedding_continuous hg)
  have hS : MapsTo F (m : Measure State).support (m : Measure State).support := by
    have h := support_mapsTo_map hF (m : Measure State)
    rwa [hm.map_eq] at h
  have hForward : MapsTo (centerSheetUpdate F hIn g) S S := by
    intro z hz
    change centerSheetEmbedding g (centerSheetUpdate F hIn g z) ∈(m : Measure State).support
    rw [hSheet.eq]
    exact hS hz
  have hK : IsCompact S := hC.isCompact
  obtain ⟨z,hz,hMin⟩ := hK.exists_isMinOn hMeet
    (continuous_subtype_val.comp continuous_snd : Continuous (fun z : UpperSheetCenter => z.2.val)).continuousOn
  have hz₀ : z.2.val=0 := by
    refine le_antisymm (le_of_not_gt fun hp => (hDrift z hp).not_ge ?_) z.2.property.1
    exact hMin (hForward hz)
  have hEq : centerAtHeightZero z.1=z := Prod.ext rfl (Subtype.ext hz₀.symm)
  let A : Set Circle := {θ | centerSheetEmbedding g (centerAtHeightZero θ)∈(m : Measure State).support}
  have hA : IsClosed A := (m : Measure State).isClosed_support.preimage
    ((centerSheetEmbedding_continuous hg).comp (continuous_id.prodMk continuous_const))
  have hAf : MapsTo (fun θ : Circle => θ+(α:Circle)) A A := by
    intro θ hθ
    change centerSheetEmbedding g (centerAtHeightZero (θ+(α:Circle)))∈(m : Measure State).support
    rw [←hRot,hSheet.eq]
    exact hS hθ
  have hAll := irrational_rotation_closed_trap_eq_univ hα hA ⟨z.1,by
    change centerSheetEmbedding g (centerAtHeightZero z.1)∈(m : Measure State).support
    rwa [hEq]⟩ hAf
  intro θ
  change θ∈A
  rw [hAll]
  exact mem_univ θ

#print axioms RealizedBandCenterLaw.physical_support_meets_zero_sheet
#print axioms support_subset_trapCore_of_carried
#print axioms irrational_rotation_closed_trap_eq_univ
#print axioms physical_support_contains_neutral_circle

end
end BasinCrisis
