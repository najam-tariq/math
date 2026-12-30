import NT.DynamicalSystems.BasinCrisis.ContinuedQuarterSheets

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

theorem small_sheet_crossing {Z : Type*} [MetricSpace Z] {g : Z→ℝ} {b w τ : ℝ}
    (hg : SmallSheet g b w τ) (hW : 0<w) (hW' : w ≤ 1/4) (hτ : 0 ≤ τ)
    (a : ℝ) (z : ℝ→Z) (hz : ContinuousOn z (Icc a (a+2))) :
    ∃ (j : ℤ) (u : ℝ),
      b+(j:ℝ)∈Ico (a+1/2) (a+3/2) ∧ u∈Ioo a (a+2) ∧
      u=g (z u)+(j:ℝ) ∧ |u-(b+(j:ℝ))| ≤ w := by
  let j := ⌈a+1/2-b⌉
  let x := b+(j:ℝ)
  have hx : x∈Ico (a+1/2) (a+3/2) := by
    constructor
    · dsimp [x,j]
      linarith only [Int.le_ceil (a+1/2-b)]
    · dsimp [x,j]
      linarith only [Int.ceil_lt_add_one (a+1/2-b)]
  let P := Icc (x-w) (x+w)
  have hSub : P⊆Ioo a (a+2) := by
    intro u hu
    exact ⟨by linarith only [hu.1,hx.1,hW'],by linarith only [hu.2,hx.2,hW']⟩
  have hG : LipschitzWith (Real.toNNReal τ) g :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [Real.dist_eq,Real.coe_toNNReal _ hτ] using hg.2 x y)
  let f (u : ℝ) := u-g (z u)-(j:ℝ)
  have hf : ContinuousOn f P :=
    (continuous_id.continuousOn.sub (hG.continuous.comp_continuousOn
      (hz.mono (hSub.trans Ioo_subset_Icc_self)))).sub continuous_const.continuousOn
  have hL : f (x-w) ≤ 0 := by
    have h := (abs_le.mp (hg.1 (z (x-w)))).1
    dsimp [f,x]
    linarith only [h]
  have hR : 0 ≤ f (x+w) := by
    have h := (abs_le.mp (hg.1 (z (x+w)))).2
    dsimp [f,x]
    linarith only [h]
  obtain ⟨u,hu,hEq⟩ := intermediate_value_Icc (by linarith only [hW]) hf ⟨hL,hR⟩
  refine ⟨j,u,hx,hSub hu,?_,?_⟩
  · dsimp [f] at hEq
    linarith only [hEq]
  · exact abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩

/-- Small slope makes the plaque-sheet intersection strict
in horizontal secant slope, even for merely Lipschitz graphs. -/
theorem small_sheet_residual_increases {Z : Type*} [MetricSpace Z] {g : Z→ℝ} {b w τ : ℝ}
    (hg : SmallSheet g b w τ) (hτ : 0 ≤ τ)
    {a : ℝ} {z : ℝ→Z} (hz : LipschitzOnWith 1 z (Icc a (a+2))) :
    ∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2), x ≤ y →
      (1-τ)*(y-x) ≤ (y-g (z y))-(x-g (z x)) := by
  intro x hx y hy hxy
  have hh : dist (z y) (z x) ≤ y-x := by
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] using
      hz.dist_le_mul y hy x hx
  have hg' := (le_abs_self _).trans ((hg.2 (z y) (z x)).trans (mul_le_mul_of_nonneg_left hh hτ))
  linarith only [hg']

set_option maxHeartbeats 1100000 in
/-- Every length-two plaque crosses the actual stable sheet
and the actual second inverse sheet in its interior. Their
horizontal positions are within the requested width of
central reference crossings. -/
theorem ContinuedQuarterSheets.long_plaque_crossings {L : LiftState→LiftState} {F : State→State}
    {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {k : ℕ} {w τ : ℝ} (S : ContinuedQuarterSheets L F hIn k w τ)
    (hLift : Semiconj liftProjection L F) (hw : 0<w) (hw' : w ≤ 1/4) (hτ : 0 ≤ τ)
    (a : ℝ) (z : ℝ→UpperSheetCenter) (hZ : ContinuousOn z (Icc a (a+2))) :
    ∃ j l : ℤ, ∃ u v : ℝ, u∈Ioo a (a+2) ∧ v∈Ioo a (a+2) ∧
      quarterSheetCenter+(j:ℝ)∈Ico (a+1/2) (a+3/2) ∧
      secondQuarterBranch k+(l:ℝ)∈Ico (a+1/2) (a+3/2) ∧
      u=S.stable (z u)+(j:ℝ) ∧ v=S.second (z v)+(l:ℝ) ∧
      |u-(quarterSheetCenter+(j:ℝ))| ≤ w ∧ |v-(secondQuarterBranch k+(l:ℝ))| ≤ w ∧
      upperSheetPoint (u:Circle) (z u)=upperSheetPoint (S.stable (z u):Circle) (z u) ∧
      F (upperSheetPoint (v:Circle) (z v))=
        upperSheetPoint (S.stable (sheetCenter F hIn (S.second (z v)) (z v)):Circle)
          (sheetCenter F hIn (S.second (z v)) (z v)) := by
  obtain ⟨j,u,hj,hu,hEq,hU⟩ := small_sheet_crossing S.stable_small hw hw' hτ a z hZ
  obtain ⟨l,v,hl,hv,hEq',hV⟩ := small_sheet_crossing S.second_small hw hw' hτ a z hZ
  have hj₀ : (((j:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
  have hl₀ : (((l:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨l,by simp [zsmul_eq_mul]⟩
  have hu' : (u:Circle)=(S.stable (z u):Circle) := by
    conv_lhs => rw [hEq,AddCircle.coe_add,hj₀,add_zero]
  have hv' : (v:Circle)=(S.second (z v):Circle) := by
    conv_lhs => rw [hEq',AddCircle.coe_add,hl₀,add_zero]
  refine ⟨j,l,u,v,hu,hv,hj,hl,hEq,hEq',hU,hV,?_ ,?_⟩
  · rw [hu']
  · rw [hv']
    exact S.second_maps hLift (z v)

#print axioms small_sheet_crossing
#print axioms small_sheet_residual_increases
#print axioms ContinuedQuarterSheets.long_plaque_crossings

end
end BasinCrisis
