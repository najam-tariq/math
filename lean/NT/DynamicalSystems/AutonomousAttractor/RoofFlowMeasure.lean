import NT.DynamicalSystems.AutonomousAttractor.MeasurableRoofFlow

namespace AutonomousStrange

open MeasureTheory Equiv Set Filter Function
open scoped Topology ENNReal
noncomputable section

namespace RoofClock
variable {X : Type*} [MeasurableSpace X]

theorem iterate_measurePreserving (C : RoofClock X) (μ : Measure X)
    (h : MeasurePreserving C.base μ μ) (n : ℤ) :
    MeasurePreserving (C.iterate n) μ μ := by
  let e : X ≃ᵐ X := ⟨C.base,C.base_measurable,C.base_inv_measurable⟩
  have hi : MeasurePreserving (C.base.symm : X→X) μ μ := h.symm e
  induction n using Int.induction_on with
  | zero =>
    simpa only [iterate_zero] using MeasurePreserving.id μ
  | succ k ih =>
    have he : C.iterate ((k:ℤ)+1) = (C.base : X→X) ∘ C.iterate (k:ℤ) := by
      funext x
      rw [iterate_add]
      simp [iterate]
    rw [he]
    exact h.comp ih
  | pred k ih =>
    have he : C.iterate (-(k:ℤ)-1) = (C.base.symm : X→X) ∘ C.iterate (-(k:ℤ)) := by
      funext x
      rw [sub_eq_add_neg,iterate_add]
      simp [iterate,Perm.inv_def]
    rw [he]
    exact hi.comp ih

/-- On the whole ambient product a branch preserves product measure:
the base iterate preserves its measure and the fiber map is a translation. -/
theorem branch_measurePreserving (C : RoofClock X) (μ : Measure X) [SFinite μ]
    (h : MeasurePreserving C.base μ μ) (r : ℝ) (n : ℤ) :
    MeasurePreserving (C.branch r n) (μ.prod volume) (μ.prod volume) := by
  refine (C.iterate_measurePreserving μ h n).skew_product
    (g := fun x s => s+r-C.height x n) ?_ ?_
  · exact (measurable_snd.add measurable_const).sub ((C.height_measurable n).comp measurable_fst)
  · apply Eventually.of_forall
    intro x
    have he : (fun s : ℝ => s+r-C.height x n) = fun s => s+(r-C.height x n) := by
      funext s
      ring
    change Measure.map (fun s : ℝ => s+r-C.height x n) volume=volume
    rw [he]
    exact (measurePreserving_add_right volume (r-C.height x n)).map_eq

def timeCell (C : RoofClock X) (r : ℝ) (n : ℤ) : Set (X×ℝ) :=
  {p | InRoof C.roof p ∧ C.indexAt p.1 (p.2+r)=n}

theorem measurableSet_timeCell (C : RoofClock X) (r : ℝ) (n : ℤ) :
    MeasurableSet (C.timeCell r n) := by
  have hi : Measurable (fun p : X×ℝ => C.indexAt p.1 (p.2+r)) :=
    C.indexAt_measurable.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
  exact (measurableSet_roofStrip C.roof_measurable).inter (hi (measurableSet_singleton n))

theorem branch_eq_move (C : RoofClock X) {r : ℝ} {n : ℤ} {p : X×ℝ}
    (h : p ∈ C.timeCell r n) : C.branch r n p=C.move r p := by
  rw [move,h.2]

theorem branch_inverse (C : RoofClock X) (r : ℝ) (n : ℤ) (p : X×ℝ) :
    C.branch (-r) (-n) (C.branch r n p)=p := by
  have hi := C.iterate_add n (-n) p.1
  rw [add_neg_cancel,iterate_zero] at hi
  have hh := C.height_add p.1 n (-n)
  rw [add_neg_cancel,height_zero] at hh
  refine Prod.ext hi.symm ?_
  change p.2+r-C.height p.1 n+ -r-C.height (C.iterate n p.1) (-n)=p.2
  linarith only [hh]

/-- Reversing time negates the branch index. The half-open boundaries
are retained exactly, so the cells form a genuine partition. -/
theorem branch_inverse_cell (C : RoofClock X) {r : ℝ} {n : ℤ} {p : X×ℝ}
    (h : p ∈ C.timeCell r n) :
    C.branch r n p ∈ C.timeCell (-r) (-n) := by
  have hRoof : InRoof C.roof (C.branch r n p) := C.branch_eq_move h ▸ C.move_inRoof r p
  have hh := C.height_add p.1 n (-n)
  rw [add_neg_cancel,height_zero] at hh
  have hi := C.iterate_add n (-n) p.1
  rw [add_neg_cancel,iterate_zero] at hi
  refine ⟨hRoof,C.indexAt_eq _ _ _ ?_ ?_⟩
  · change C.height (C.iterate n p.1) (-n) ≤ p.2+r-C.height p.1 n+ -r
    linarith only [hh,h.1.1]
  · change p.2+r-C.height p.1 n+ -r < C.height (C.iterate n p.1) (-n+1)
    rw [height_succ,← hi]
    linarith only [hh,h.1.2]

theorem timeCell_preimage (C : RoofClock X) (r : ℝ) (n : ℤ) (A : Set (X×ℝ)) :
    C.timeCell r n ∩ (C.move r) ⁻¹' A =
      (C.branch r n) ⁻¹' (C.timeCell (-r) (-n) ∩ A) := by
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨C.branch_inverse_cell hp,C.branch_eq_move hp ▸ hq⟩
  · intro hp
    obtain ⟨hb,ha⟩ := hp
    have hc := C.branch_inverse_cell hb
    have hCell : p ∈ C.timeCell r n := by
      simpa only [neg_neg,branch_inverse] using hc
    refine ⟨hCell,?_⟩
    change C.move r p ∈ A
    rw [← C.branch_eq_move hCell]
    exact ha

theorem timeCell_measure_sum (C : RoofClock X) (ν : Measure (X×ℝ)) (r : ℝ)
    {A : Set (X×ℝ)} (hA : MeasurableSet A) :
    ν (A ∩ roofStrip C.roof) = ∑' n : ℤ, ν (C.timeCell r n ∩ A) := by
  have hU : (⋃ n : ℤ, C.timeCell r n ∩ A) = A ∩ roofStrip C.roof := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      exact ⟨hn.2,hn.1.1⟩
    · intro hp
      exact mem_iUnion.mpr ⟨C.indexAt p.1 (p.2+r),⟨hp.2,rfl⟩,hp.1⟩
  rw [← hU]
  apply measure_iUnion _ (fun n => (C.measurableSet_timeCell r n).inter hA)
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact hij (hp.1.2.symm.trans hq.1.2)

/-- The canonical suspension action preserves the restricted product
measure on the roof strip. This proof checks the exact branch partition at
both time r and its inverse, rather than appealing to a formal suspension
measure which has not yet been connected to the action. -/
theorem move_preserves_strip (C : RoofClock X) (μ : Measure X) [SFinite μ]
    (h : MeasurePreserving C.base μ μ) (r : ℝ) :
    MeasurePreserving (C.move r) ((μ.prod volume).restrict (roofStrip C.roof))
      ((μ.prod volume).restrict (roofStrip C.roof)) := by
  refine ⟨C.move_measurable r,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (C.move_measurable r) hA,Measure.restrict_apply (hA.preimage
    (C.move_measurable r)),Measure.restrict_apply hA,
    C.timeCell_measure_sum _ r (hA.preimage (C.move_measurable r)),
    C.timeCell_measure_sum _ (-r) hA]
  calc
    _ = ∑' n : ℤ, (μ.prod volume) (C.timeCell (-r) (-n) ∩ A) := by
      apply tsum_congr
      intro n
      rw [C.timeCell_preimage]
      exact (C.branch_measurePreserving μ h r n).measure_preimage
        (((C.measurableSet_timeCell (-r) (-n)).inter hA).nullMeasurableSet)
    _ = _ := Equiv.tsum_eq (Equiv.neg ℤ) (fun n => (μ.prod volume) (C.timeCell (-r) n ∩ A))

theorem measure_roofStrip (C : RoofClock X) (μ : Measure X) [SFinite μ] :
    (μ.prod volume) (roofStrip C.roof) = ∫⁻ x, ENNReal.ofReal (C.roof x) ∂μ := by
  rw [Measure.prod_apply (measurableSet_roofStrip C.roof_measurable)]
  apply lintegral_congr
  intro x
  change (volume : Measure ℝ) (Set.Ico 0 (C.roof x)) = _
  rw [Real.volume_Ico,sub_zero]

theorem roofStrip_restrict_finite (C : RoofClock X) (μ : Measure X) [IsFiniteMeasure μ]
    (M : ℝ) (hM : ∀ x, C.roof x ≤ M) :
    IsFiniteMeasure ((μ.prod volume).restrict (roofStrip C.roof)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ,C.measure_roofStrip]
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal M ∂μ := lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hM x))
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end RoofClock

#print axioms RoofClock.branch_measurePreserving
#print axioms RoofClock.branch_inverse_cell
#print axioms RoofClock.move_preserves_strip
#print axioms RoofClock.measure_roofStrip
#print axioms RoofClock.roofStrip_restrict_finite

end
end AutonomousStrange
