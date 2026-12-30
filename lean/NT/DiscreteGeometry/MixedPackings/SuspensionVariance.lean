import NT.DiscreteGeometry.MixedPackings.SuspensionConfigurations
import NT.DiscreteGeometry.MixedPackings.MarkSplitting

open Set Filter Function Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

/-- Exchange the middle coordinates of four independent variables. -/
theorem measurePreserving_middle_swap {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (σ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun x : (A×B)×(C×D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  let h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  let h₂ := (MeasurePreserving.id μ).prod
    (MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (B×C)×D ≃ᵐ B×(C×D))
      (measurePreserving_prodAssoc ν ρ σ))
  let h₃ := (MeasurePreserving.id μ).prod
    ((measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))
  let h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν σ)
  let h₅ := MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (A×C)×(B×D) ≃ᵐ A×(C×(B×D)))
    (measurePreserving_prodAssoc μ ρ (ν.prod σ))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

abbrev PastClock := (ℕ→Bool)×ℝ
abbrev FutureTranslation := (ℕ→Bool)×R3

def separateSuspension (x : SuspensionAmbient) : PastClock × FutureTranslation :=
  (((pastAndFuture x.1).1,x.2.1),((pastAndFuture x.1).2,x.2.2))

def pastClockLaw : Measure PastClock := (fairLaw ℕ).prod volume

instance : SigmaFinite pastClockLaw :=
  inferInstanceAs (SigmaFinite ((fairLaw ℕ).prod (volume : Measure ℝ)))

theorem separateSuspension_preserving :
    MeasurePreserving separateSuspension ambientLaw
      (pastClockLaw.prod ((fairLaw ℕ).prod volume)) := by
  have h₁ := pastAndFuture_preserving.prod (MeasurePreserving.id (volume : Measure (ℝ×R3)))
  have h₂ := measurePreserving_middle_swap (fairLaw ℕ) (fairLaw ℕ)
    (volume : Measure ℝ) (volume : Measure R3)
  exact h₂.comp h₁

def pastRoof : Set PastClock :=
  {x | x.2∈Ico (0:ℝ) (bitGap (x.1 0)).height}

theorem pastRoof_measurable : MeasurableSet pastRoof := by
  have hh : Measurable (fun x : PastClock => (bitGap (x.1 0)).height) :=
    (Measurable.of_discrete : Measurable (fun b => (bitGap b).height)).comp
      ((measurable_pi_apply 0).comp measurable_fst)
  exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd hh)

theorem separateSuspension_preimage :
    separateSuspension ⁻¹' (pastRoof ×ˢ ((univ : Set (ℕ→Bool)) ×ˢ horizontalCell))=roofCell := by
  ext x
  change (x.2.1∈Ico (0:ℝ) (bitGap (x.1 (-(0:ℤ)))).height ∧
    ((pastAndFuture x.1).2∈univ ∧ x.2.2∈horizontalCell)) ↔ x∈roofCell
  simp [roofCell]

theorem roofCell_mass_split : ambientLaw roofCell = pastClockLaw pastRoof * 2 := by
  have h := separateSuspension_preserving.measure_preimage
    (pastRoof_measurable.prod (MeasurableSet.univ.prod horizontalCell_measurable)).nullMeasurableSet
  rw [separateSuspension_preimage,prod_prod,prod_prod,measure_univ,one_mul,horizontalCell_volume] at h
  exact h

theorem pastRoof_mass_nonzero : pastClockLaw pastRoof ≠ 0 := by
  intro h
  exact roofCell_mass_nonzero (by rw [roofCell_mass_split,h,zero_mul])

theorem pastRoof_mass_finite : pastClockLaw pastRoof ≠ ∞ := by
  intro h
  exact roofCell_mass_finite (by rw [roofCell_mass_split,h,ENNReal.top_mul (by norm_num)])

def normalizedPast : Measure PastClock := ProbabilityTheory.cond pastClockLaw pastRoof

instance : IsProbabilityMeasure normalizedPast :=
  cond_isProbabilityMeasure_of_finite pastRoof_mass_nonzero pastRoof_mass_finite

/-- Inside the normalized roof cell, the weighted past and phase are
independent of the fair future and of the uniform horizontal cell. -/
theorem separateSuspension_cond_preserving :
    MeasurePreserving separateSuspension suspensionLaw
      (normalizedPast.prod ((fairLaw ℕ).prod horizontalLaw)) := by
  let ν := (fairLaw ℕ).prod (volume : Measure R3)
  let T := (univ : Set (ℕ→Bool)) ×ˢ horizontalCell
  have hT : MeasurableSet T := MeasurableSet.univ.prod horizontalCell_measurable
  have h := separateSuspension_preserving.restrict_preimage (pastRoof_measurable.prod hT)
  rw [separateSuspension_preimage] at h
  refine ⟨h.measurable,?_⟩
  rw [suspensionLaw,ProbabilityTheory.cond,Measure.map_smul,h.map_eq]
  -- Rewriting the restrictions and normalization uses the exact mass split.
  change (ambientLaw roofCell)⁻¹ • (pastClockLaw.prod ν).restrict (pastRoof ×ˢ T) = _
  rw [← Measure.prod_restrict,roofCell_mass_split,normalizedPast,ProbabilityTheory.cond,
    horizontalLaw,Measure.prod_smul_right,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have he : ν.restrict T = (fairLaw ℕ).prod (volume.restrict horizontalCell) := by
    unfold ν T
    rw [← Measure.prod_restrict,restrict_univ]
  rw [he,ENNReal.mul_inv (Or.inl pastRoof_mass_nonzero) (Or.inl pastRoof_mass_finite),
    one_div]

def baseFromPastClock (z : PastClock) : Stacking where
  mark := fun i => bitGap (z.1 (-(i+1)).toNat)
  horizontalOrigin := (bitGap (z.1 0)).shift
  verticalOrigin := max 0 (min Stacking.maxHeight ((bitGap (z.1 0)).height-z.2))

theorem baseFromPastClock_bounds (z : PastClock) :
    0 ≤ (baseFromPastClock z).verticalOrigin ∧ (baseFromPastClock z).verticalOrigin ≤ Stacking.maxHeight :=
  ⟨le_max_left _ _,max_le Stacking.maxHeight_pos.le (min_le_left _ _)⟩

theorem baseFromPastClock_roof {z : PastClock} (hz : z∈pastRoof) :
    (baseFromPastClock z).verticalOrigin=(bitGap (z.1 0)).height-z.2 := by
  change max 0 (min Stacking.maxHeight ((bitGap (z.1 0)).height-z.2))=_
  have h0 : 0 ≤ (bitGap (z.1 0)).height-z.2 := sub_nonneg.mpr hz.2.le
  have h1 : (bitGap (z.1 0)).height-z.2 ≤ Stacking.maxHeight := by
    have h : 0 ≤ z.2 := hz.1
    linarith only [h,(bitGap_height_bounds (z.1 0)).2]
  rw [min_eq_right h1,max_eq_right h0]

theorem baseFromPastClock_forward_eq_rebase {x : SuspensionAmbient} (hx : x∈roofCell) :
    (((baseFromPastClock (separateSuspension x).1).forwardStack
      (separateSuspension x).2.1).translated (separateSuspension x).2.2) =
      (ambientStack x).rebase 1 := by
  let z := separateSuspension x
  have hz : z.1∈pastRoof := hx.1
  have hV := baseFromPastClock_roof hz
  have hH : (clockStack x.1).horizontal 1=(bitGap (x.1 0)).shift := by
    simp [clockStack,Stacking.horizontal,twoSidedSum,Finset.sum_range_succ]
  have hT : (clockStack x.1).vertical 1=(bitGap (x.1 0)).height := by
    simp [clockStack,Stacking.vertical,twoSidedSum,Finset.sum_range_succ]
  have hmark (i : ℤ) :
      ((baseFromPastClock z.1).forwardStack z.2.1).mark i = bitGap (x.1 (1+i)) := by
    by_cases hi : 0 ≤ i
    · have h := Int.toNat_of_nonneg hi
      change (if 0 ≤ i then bitGap (x.1 ((i.toNat:ℤ)+1))
        else bitGap (x.1 (-((-(i+1)).toNat:ℤ)))) = bitGap (x.1 (1+i))
      rw [if_pos hi,h,add_comm]
    · have hnon : 0 ≤ -(i+1) := by omega
      have h := Int.toNat_of_nonneg hnon
      change (if 0 ≤ i then bitGap (x.1 ((i.toNat:ℤ)+1))
        else bitGap (x.1 (-((-(i+1)).toNat:ℤ)))) = bitGap (x.1 (1+i))
      rw [if_neg hi,h,neg_neg,add_comm]
  have h0 : ((baseFromPastClock z.1).forwardStack z.2.1).horizontalOrigin+z.2.2 =
      (ambientStack x).horizontal 1 := by
    rw [ambientStack_horizontal,hH]
    change (bitGap (x.1 0)).shift+x.2.2=x.2.2+(bitGap (x.1 0)).shift
    abel
  have h1 : ((baseFromPastClock z.1).forwardStack z.2.1).verticalOrigin =
      (ambientStack x).vertical 1 := by
    change (baseFromPastClock z.1).verticalOrigin=_
    rw [hV,ambientStack_vertical,hT]
    change (bitGap (x.1 0)).height-x.2.1= -x.2.1+(bitGap (x.1 0)).height
    ring
  change Stacking.mk (fun i => ((baseFromPastClock z.1).forwardStack z.2.1).mark i)
    (((baseFromPastClock z.1).forwardStack z.2.1).horizontalOrigin+z.2.2)
    ((baseFromPastClock z.1).forwardStack z.2.1).verticalOrigin =
    Stacking.mk (fun i => bitGap (x.1 (1+i))) ((ambientStack x).horizontal 1)
      ((ambientStack x).vertical 1)
  rw [funext hmark,h0,h1]

theorem Stacking.ballCountRaw_eq_center_encard (S : Stacking) (R : ℝ) (u : R3) :
    S.ballCountRaw R u = ((S.translated u).euclideanCenters ∩ Metric.ball 0 R).encard := by
  have he : (toEuclidean ∘ (S.translated u).center) '' S.ballSites R u =
      (S.translated u).euclideanCenters ∩ Metric.ball 0 R := by
    ext v
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
  rw [S.ballCountRaw_eq_encard,
    ← ((S.translated u).centers_injective.encard_image (S.ballSites R u)),he]


def suspendedBallCount (R : ℝ) (x : SuspensionAmbient) : ℝ :=
  (ambientStack x).ballCount R 0

def separatedBallCount (R : ℝ) (z : PastClock × FutureTranslation) : ℝ :=
  (baseFromPastClock z.1).forwardBallCount R z.2

theorem suspendedBallCount_eq_on_roof (R : ℝ) {x : SuspensionAmbient} (hx : x∈roofCell) :
    suspendedBallCount R x=separatedBallCount R (separateSuspension x) := by
  unfold suspendedBallCount separatedBallCount Stacking.forwardBallCount Stacking.ballCount
  rw [Stacking.ballCountRaw_eq_center_encard,Stacking.ballCountRaw_eq_center_encard,
    baseFromPastClock_forward_eq_rebase hx,Stacking.rebase_same_centers]
  have h : (ambientStack x).translated 0=ambientStack x := by
    cases ambientStack x
    simp [Stacking.translated]
  rw [h]

theorem baseFromPastClock_mark_test {E : Type*} [MeasurableSpace E] (f : Gap→E) (j : ℤ) :
    Measurable (fun z => f ((baseFromPastClock z).mark j)) :=
  (Measurable.of_discrete : Measurable (fun b => f (bitGap b))).comp
    ((measurable_pi_apply _).comp measurable_fst)

theorem baseFromPastClock_horizontal_measurable :
    Measurable (fun z => (baseFromPastClock z).horizontalOrigin) :=
  (Measurable.of_discrete : Measurable (fun b => (bitGap b).shift)).comp
    ((measurable_pi_apply 0).comp measurable_fst)

theorem baseFromPastClock_vertical_measurable :
    Measurable (fun z => (baseFromPastClock z).verticalOrigin) := by
  have h : Measurable (fun z : PastClock => (bitGap (z.1 0)).height) :=
    (Measurable.of_discrete : Measurable (fun b => (bitGap b).height)).comp
      ((measurable_pi_apply 0).comp measurable_fst)
  exact measurable_const.max (measurable_const.min (h.sub measurable_snd))

theorem baseClockForward_mark_test {E : Type*} [MeasurableSpace E] (f : Gap→E) (j : ℤ) :
    Measurable (fun z : PastClock×(ℕ→Bool) => f (((baseFromPastClock z.1).forwardStack z.2).mark j)) := by
  unfold Stacking.forwardStack
  simp only
  by_cases hj : 0 ≤ j
  · simp only [if_pos hj]
    exact (Measurable.of_discrete : Measurable (fun b => f (bitGap b))).comp
      ((measurable_pi_apply _).comp measurable_snd)
  · simp only [if_neg hj]
    exact (baseFromPastClock_mark_test f j).comp measurable_fst

set_option maxHeartbeats 1800000 in
theorem separatedBallCount_measurable {R : ℝ} (hR : 0 ≤ R) : Measurable (separatedBallCount R) := by
  let P := PastClock×(ℕ→Bool)
  let F (z : P) : Stacking := (baseFromPastClock z.1).forwardStack z.2
  have hH : Measurable (fun z : P => (F z).horizontalOrigin) :=
    baseFromPastClock_horizontal_measurable.comp measurable_fst
  have hV : Measurable (fun z : P => (F z).verticalOrigin) :=
    baseFromPastClock_vertical_measurable.comp measurable_fst
  have hh (i : ℤ) : Measurable (fun z : P => (F z).horizontal i) :=
    Stacking.measurable_horizontal_family (F := F) hH (baseClockForward_mark_test Gap.shift) i
  have hv (i : ℤ) : Measurable (fun z : P => (F z).vertical i) :=
    Stacking.measurable_vertical_family (F := F) hV (baseClockForward_mark_test Gap.height) i
  let G (z : P×R3) : ℝ := (F z.1).ballCount R z.2
  have hB : Measurable G := Stacking.ballCount_measurable_family F hh hv hR
  let rearrange (z : PastClock×FutureTranslation) : P×R3 := ((z.1,z.2.1),z.2.2)
  have hm : Measurable rearrange := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    |>.prodMk (measurable_snd.comp measurable_snd)
  change Measurable (G ∘ rearrange)
  exact hB.comp hm

theorem suspensionLaw_ae_roof : ∀ᵐ x ∂suspensionLaw, x∈roofCell := by
  unfold suspensionLaw ProbabilityTheory.cond
  apply ae_smul_measure
  exact ae_restrict_mem roofCell_measurable

/-- The Ω(R⁷) variance is for the same normalized suspension law whose
geometric packing is invariant under every physical translation. -/
theorem suspended_ball_count_variance {R : ℝ} (hR : 16*Stacking.maxHeight ≤ R) :
    Stacking.ballVarianceCoeff*R^7 ≤ Var[suspendedBallCount R;suspensionLaw] := by
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num) Stacking.maxHeight_pos.le).trans hR
  obtain ⟨M,hM,hBound⟩ := Stacking.ballCount_uniform_real R
  have hV := product_variance_ge_uniform_section (μ := normalizedPast)
    (ν := (fairLaw ℕ).prod horizontalLaw) (separatedBallCount R)
    (separatedBallCount_measurable hR₀) hM
    (fun z => hBound ((baseFromPastClock z.1).forwardStack z.2.1) z.2.2)
    (fun z => (baseFromPastClock z).forward_ballCount_variance
      (baseFromPastClock_bounds z).1 (baseFromPastClock_bounds z).2 hR)
  have hEq : suspendedBallCount R =ᵐ[suspensionLaw] separatedBallCount R ∘ separateSuspension :=
    suspensionLaw_ae_roof.mono (fun _ hx => suspendedBallCount_eq_on_roof R hx)
  have hMap := variance_map
    (μ := suspensionLaw) (Y := separateSuspension)
    (show AEMeasurable (separatedBallCount R) (suspensionLaw.map separateSuspension) from
      (separatedBallCount_measurable hR₀).aemeasurable)
    separateSuspension_cond_preserving.measurable.aemeasurable
  rw [variance_congr hEq,← hMap,separateSuspension_cond_preserving.map_eq]
  exact hV

#print axioms separateSuspension_cond_preserving
#print axioms suspendedBallCount_eq_on_roof
#print axioms suspended_ball_count_variance

end
end TSStack
