import NT.DiscreteGeometry.MixedPackings.StackRebase
import NT.DiscreteGeometry.MixedPackings.EquilibriumCountLaw

open Set Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped ENNReal Pointwise

namespace TSStack
noncomputable section

/-- A measurable translation that depends on the first coordinate
preserves a product with translation-invariant measure in the second. -/
theorem measurePreserving_fiber_translation {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddGroup E] [MeasurableAdd₂ E] (μ : Measure Ω) (ν : Measure E)
    [SigmaFinite μ] [SigmaFinite ν] (f : Ω→E) (hf : Measurable f)
    (hν : ∀ a : E, MeasurePreserving (fun x => x+a) ν ν) :
    MeasurePreserving (fun z : Ω×E => (z.1,z.2+f z.1)) (μ.prod ν) (μ.prod ν) := by
  classical
  let T (z : Ω×E) : Ω×E := (z.1,z.2+f z.1)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  refine ⟨hT,Measure.prod_eq (fun A B hA hB => ?_) |>.symm⟩
  rw [Measure.map_apply hT (hA.prod hB),Measure.prod_apply (hT (hA.prod hB))]
  have he (x : Ω) : Prod.mk x ⁻¹' (T ⁻¹' (A ×ˢ B)) =
      if x∈A then (fun y => y+f x) ⁻¹' B else ∅ := by
    classical
    ext y
    by_cases h : x∈A <;> simp [T,h]
  simp_rw [he]
  have hm (x : Ω) : ν (if x∈A then (fun y => y+f x) ⁻¹' B else ∅) =
      A.indicator (fun _ => ν B) x := by
    by_cases hx : x∈A
    · rw [if_pos hx,indicator_of_mem hx,(hν (f x)).measure_preimage hB.nullMeasurableSet]
    · rw [if_neg hx,indicator_of_notMem hx,measure_empty]
  simp_rw [hm]
  have heq : (∫⁻ x, A.indicator (fun _ => ν B) x ∂μ) = ν B * μ A := by
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ]
  rw [heq,mul_comm]

abbrev Marks := ℤ→Bool

def markShift (k : ℤ) (ω : Marks) : Marks := fun j => ω (k+j)

theorem markShift_preserving (k : ℤ) :
    MeasurePreserving (markShift k) (fairLaw ℤ) (fairLaw ℤ) := by
  have hm (i : ℤ) : Measurable (fun ω : Marks => ω (k+i)) := measurable_pi_apply _
  refine ⟨measurable_pi_iff.mpr hm,?_⟩
  have hi : iIndepFun (fun (i : ℤ) (ω : Marks) => ω i) (fairLaw ℤ) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hinj : Function.Injective (fun i : ℤ => k+i) := fun _ _ h => add_left_cancel h
  have he := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp (hi.precomp hinj)
  change (fairLaw ℤ).map (markShift k) =
    infinitePi (fun i : ℤ => (fairLaw ℤ).map (fun ω : Marks => ω (k+i))) at he
  simpa only [fairLaw,infinitePi_map_eval] using he

def clockStack (ω : Marks) : Stacking := ⟨fun i => bitGap (ω i),0,0⟩

theorem clockVertical_zero (ω : Marks) : (clockStack ω).vertical 0=0 := by
  simp [clockStack,Stacking.vertical,twoSidedSum_zero]

theorem clockHorizontal_zero (ω : Marks) : (clockStack ω).horizontal 0=0 := by
  simp [clockStack,Stacking.horizontal,twoSidedSum_zero]

theorem clockVertical_add (ω : Marks) (k j : ℤ) :
    (clockStack ω).vertical (k+j) =
      (clockStack ω).vertical k+(clockStack (markShift k ω)).vertical j := by
  simpa only [clockStack,Stacking.vertical,zero_add] using
    twoSidedSum_rebase (fun i => (bitGap (ω i)).height) k j

theorem clockHorizontal_add (ω : Marks) (k j : ℤ) :
    (clockStack ω).horizontal (k+j) =
      (clockStack ω).horizontal k+(clockStack (markShift k ω)).horizontal j := by
  simpa only [clockStack,Stacking.horizontal,zero_add] using
    twoSidedSum_rebase (fun i => (bitGap (ω i)).shift) k j

abbrev SuspensionAmbient := Marks × (ℝ × R3)
abbrev SuspensionSymmetry := ℤ × fccSpan.toAddSubgroup

def ambientLaw : Measure SuspensionAmbient := (fairLaw ℤ).prod (volume : Measure (ℝ×R3))

/-- Re-index the gap sequence at a chosen layer, and change both
registry origins so the same physical centers are described. The
second symmetry coordinate is a horizontal lattice translation. -/
def suspensionRebase (g : SuspensionSymmetry) (x : SuspensionAmbient) : SuspensionAmbient :=
  (markShift g.1 x.1,(x.2.1-(clockStack x.1).vertical g.1,
    x.2.2+(clockStack x.1).horizontal g.1+g.2.1))

theorem suspensionRebase_zero (x : SuspensionAmbient) :
    suspensionRebase 0 x=x := by
  apply Prod.ext
  · funext j; simp [suspensionRebase,markShift]
  · change (x.2.1-(clockStack x.1).vertical 0,x.2.2+(clockStack x.1).horizontal 0+0)=x.2
    rw [clockVertical_zero,clockHorizontal_zero,sub_zero,add_zero,add_zero]

theorem suspensionRebase_add (g h : SuspensionSymmetry) (x : SuspensionAmbient) :
    suspensionRebase (g+h) x = suspensionRebase g (suspensionRebase h x) := by
  apply Prod.ext
  · funext k
    change x.1 (g.1+h.1+k)=x.1 (h.1+(g.1+k))
    congr 1
    abel
  · apply Prod.ext
    · change x.2.1-(clockStack x.1).vertical (g.1+h.1) =
        x.2.1-(clockStack x.1).vertical h.1-(clockStack (markShift h.1 x.1)).vertical g.1
      rw [add_comm g.1 h.1,clockVertical_add]
      ring
    · change x.2.2+(clockStack x.1).horizontal (g.1+h.1)+(g.2.1+h.2.1) =
        x.2.2+(clockStack x.1).horizontal h.1+h.2.1+
          (clockStack (markShift h.1 x.1)).horizontal g.1+g.2.1
      rw [add_comm g.1 h.1,clockHorizontal_add]
      abel

instance suspensionAction : AddAction SuspensionSymmetry SuspensionAmbient where
  vadd := suspensionRebase
  zero_vadd := suspensionRebase_zero
  add_vadd := suspensionRebase_add

theorem suspensionRebase_preserving (g : SuspensionSymmetry) :
    MeasurePreserving (suspensionRebase g) ambientLaw ambientLaw := by
  let f (ω : Marks) : ℝ×R3 :=
    (-(clockStack ω).vertical g.1,(clockStack ω).horizontal g.1+g.2.1)
  have hV : Measurable (fun ω : Marks => (clockStack ω).vertical g.1) := by
    apply Stacking.measurable_vertical_family (F := clockStack) measurable_const _ g.1
    intro j
    exact (Measurable.of_discrete : Measurable (fun b => (bitGap b).height)).comp
      (measurable_pi_apply j)
  have hH : Measurable (fun ω : Marks => (clockStack ω).horizontal g.1) := by
    apply Stacking.measurable_horizontal_family (F := clockStack) measurable_const _ g.1
    intro j
    exact (Measurable.of_discrete : Measurable (fun b => (bitGap b).shift)).comp
      (measurable_pi_apply j)
  have hf : Measurable f := hV.neg.prodMk (hH.add_const _)
  have hτ (a : ℝ×R3) : MeasurePreserving (fun x : ℝ×R3 => x+a)
      (volume : Measure (ℝ×R3)) volume := by
    change MeasurePreserving (Prod.map (fun t : ℝ => t+a.1) (fun u : R3 => u+a.2))
      ((volume : Measure ℝ).prod (volume : Measure R3))
      ((volume : Measure ℝ).prod (volume : Measure R3))
    exact (measurePreserving_add_right volume a.1).prod (measurePreserving_add_right volume a.2)
  have hS := measurePreserving_fiber_translation (fairLaw ℤ)
    (volume : Measure (ℝ×R3)) f hf hτ
  have hM := (markShift_preserving g.1).prod (MeasurePreserving.id (volume : Measure (ℝ×R3)))
  have H := hM.comp hS
  have he : (Prod.map (markShift g.1) id) ∘
      (fun z : SuspensionAmbient => (z.1,z.2+f z.1)) = suspensionRebase g := by
    funext x
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext
    · change x.2.1+ -(clockStack x.1).vertical g.1=_
      rfl
    · change x.2.2+((clockStack x.1).horizontal g.1+g.2.1)=_
      rw [← add_assoc]
      rfl
  rwa [he] at H

instance : MeasurableConstVAdd SuspensionSymmetry SuspensionAmbient :=
  ⟨fun g => (suspensionRebase_preserving g).measurable⟩

instance : VAddInvariantMeasure SuspensionSymmetry SuspensionAmbient ambientLaw :=
  ⟨fun g s hs => (suspensionRebase_preserving g).measure_preimage hs.nullMeasurableSet⟩

def roofCell : Set SuspensionAmbient :=
  {x | x.2.1∈Ico 0 (bitGap (x.1 0)).height ∧ x.2.2∈horizontalCell}

theorem roofCell_measurable : MeasurableSet roofCell := by
  have hm : Measurable (fun x : SuspensionAmbient => (bitGap (x.1 0)).height) :=
    (Measurable.of_discrete : Measurable (fun b => (bitGap b).height)).comp
      ((measurable_pi_apply 0).comp measurable_fst)
  exact ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt (measurable_fst.comp measurable_snd) hm)).inter
      ((measurable_snd.comp measurable_snd) horizontalCell_measurable)

/-- The interval to the next renewal and the horizontal FCC cell
select a unique representative of each ambient marked configuration. -/
theorem roofCell_unique (x : SuspensionAmbient) :
    ∃! g : SuspensionSymmetry, g +ᵥ x∈roofCell := by
  let S := clockStack x.1
  obtain ⟨n,hn₀,hn₁⟩ := S.height_bracket x.2.1
  obtain ⟨u,hu,hu_unique⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    fccBasis (x.2.2+S.horizontal n)
  refine ⟨(n,⟨u.1,u.2⟩),?_,?_⟩
  · refine ⟨⟨sub_nonneg.mpr hn₀,?_⟩,?_⟩
    · change x.2.1-S.vertical n < (bitGap (x.1 (n+0))).height
      rw [add_zero]
      change x.2.1-S.vertical n < (S.mark n).height
      rw [S.vertical_succ] at hn₁
      linarith only [hn₁]
    · change x.2.2+S.horizontal n+u.1∈horizontalCell
      simpa only [add_comm _ u.1] using hu
  · intro g hg
    obtain ⟨j,v⟩ := g
    have hj₀ : S.vertical j ≤ x.2.1 := sub_nonneg.mp hg.1.1
    have hj₁ : x.2.1<S.vertical (j+1) := by
      have h : x.2.1-S.vertical j < (bitGap (x.1 (j+0))).height := hg.1.2
      rw [add_zero] at h
      change x.2.1-S.vertical j < (S.mark j).height at h
      rw [S.vertical_succ]
      linarith only [h]
    have hj : j=n := by
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · exact (not_lt_of_ge ((S.vertical_strictMono.monotone (by omega : j+1 ≤ n)).trans hn₀)) hj₁
      · exact (not_lt_of_ge ((S.vertical_strictMono.monotone (by omega : n+1 ≤ j)).trans hj₀)) hn₁
    subst j
    have hV : (⟨v.1,v.2⟩ : fccSpan) +ᵥ (x.2.2+S.horizontal n) ∈ horizontalCell := by
      have h : x.2.2+S.horizontal n+v.1∈horizontalCell := hg.2
      change v.1+(x.2.2+S.horizontal n)∈horizontalCell
      rwa [add_comm]
    exact Prod.ext (show n=n from rfl)
      (Subtype.ext (congrArg Subtype.val (hu_unique _ hV)))

theorem roofCell_fundamental : IsAddFundamentalDomain SuspensionSymmetry roofCell ambientLaw :=
  IsAddFundamentalDomain.mk' roofCell_measurable.nullMeasurableSet roofCell_unique

#print axioms roofCell_fundamental
#print axioms suspensionRebase_preserving

end
end TSStack
