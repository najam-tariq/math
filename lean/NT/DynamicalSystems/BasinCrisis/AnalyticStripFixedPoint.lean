import NT.DynamicalSystems.BasinCrisis.FourierStrip

namespace BasinCrisis

open Set Function Filter
open scoped Topology NNReal

noncomputable section

/-- Bounded continuous functions on the open strip, with the complete
supremum metric. Holomorphy is a property of members of this space. -/
abbrev StripFunction (s : ℝ) := BoundedContinuousFunction (fourierStrip s) ℂ

theorem strip_real_add_mem {s : ℝ} {z : ℂ} (hz : z ∈ fourierStrip s) (α : ℝ) :
    z + (α : ℂ) ∈ fourierStrip s := by
  simpa [fourierStrip] using hz

def stripTranslation (s α : ℝ) : C(fourierStrip s, fourierStrip s) :=
  ⟨fun z => ⟨(z : ℂ) + (α : ℂ), strip_real_add_mem z.property α⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩

theorem stripTranslation_comm (s α β : ℝ) (z : fourierStrip s) :
    stripTranslation s α (stripTranslation s β z) =
      stripTranslation s β (stripTranslation s α z) :=
  Subtype.ext (by change ((z : ℂ) + (β : ℂ)) + (α : ℂ) = ((z : ℂ) + (α : ℂ)) + (β : ℂ); ring)

def stripExtend {s : ℝ} (f : StripFunction s) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ fourierStrip s then f ⟨z, h⟩ else 0

theorem stripExtend_apply {s : ℝ} (f : StripFunction s) {z : ℂ} (hz : z ∈ fourierStrip s) :
    stripExtend f z = f ⟨z, hz⟩ := by
  classical
  exact dif_pos hz

def StripHolomorphic {s : ℝ} (f : StripFunction s) : Prop :=
  DifferentiableOn ℂ (stripExtend f) (fourierStrip s)

theorem stripHolomorphic_zero (s : ℝ) : StripHolomorphic (0 : StripFunction s) := by
  apply (differentiableOn_const (c := (0 : ℂ))).congr
  intro z hz
  rw [stripExtend_apply _ hz]
  rfl

theorem stripHolomorphic_of_tendsto {s : ℝ} {f : StripFunction s} {fs : ℕ → StripFunction s}
    (h : Tendsto fs atTop (𝓝 f)) (hh : ∀ n, StripHolomorphic (fs n)) : StripHolomorphic f := by
  have huni : TendstoUniformlyOn (fun n => stripExtend (fs n)) (stripExtend f) atTop (fourierStrip s) := by
    apply tendstoUniformlyOn_iff_restrict.2
    have h' := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 h
    convert h' using 1 <;> funext <;> simp only [Set.restrict, stripExtend_apply _ (Subtype.property _)]
  exact huni.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hh) (isOpen_fourierStrip s)

theorem stripHolomorphic_comp_shift {s α : ℝ} {f : StripFunction s} (hf : StripHolomorphic f) :
    StripHolomorphic (f.compContinuous (stripTranslation s α)) := by
  have hmaps : MapsTo (fun z : ℂ => z + (α : ℂ)) (fourierStrip s) (fourierStrip s) :=
    fun _ hz => strip_real_add_mem hz α
  apply (hf.comp (by fun_prop) hmaps).congr
  intro z hz
  rw [stripExtend_apply _ hz, Function.comp_apply, stripExtend_apply _ (hmaps hz)]
  rfl

/-- A supremum contraction on a closed norm ball has a holomorphic fixed
point if its updates preserve holomorphy. The result concerns the actual
uniform limit on the open strip. -/
theorem strip_ball_holomorphic_fixed_point {s ρ : ℝ} (hρ : 0 ≤ ρ)
    (F : {u : StripFunction s // ‖u‖ ≤ ρ} → {u : StripFunction s // ‖u‖ ≤ ρ})
    {q : ℝ≥0} (hF : ContractingWith q F)
    (hh : ∀ u, StripHolomorphic u.val → StripHolomorphic (F u).val) :
    ∃! u : {u : StripFunction s // ‖u‖ ≤ ρ}, IsFixedPt F u ∧ StripHolomorphic u.val := by
  let B : Set (StripFunction s) := {u | ‖u‖ ≤ ρ}
  have hclosed : IsClosed B := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace {u : StripFunction s // ‖u‖ ≤ ρ} := hclosed.completeSpace_coe
  let u₀ : {u : StripFunction s // ‖u‖ ≤ ρ} := ⟨0, by simpa using hρ⟩
  letI : Nonempty {u : StripFunction s // ‖u‖ ≤ ρ} := ⟨u₀⟩
  let u := hF.fixedPoint F
  have hconv := continuous_subtype_val.continuousAt.tendsto.comp (hF.tendsto_iterate_fixedPoint u₀)
  have hol (n : ℕ) : StripHolomorphic ((F^[n]) u₀).val := by
    induction n with
    | zero => exact stripHolomorphic_zero s
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hh _ ih
  exact ⟨u, ⟨hF.fixedPoint_isFixedPt, stripHolomorphic_of_tendsto hconv hol⟩,
    fun _ hv => hF.fixedPoint_unique hv.1⟩

/-- Unconstrained version for the fast linear solve and subsequent
linearized equations. -/
theorem strip_holomorphic_fixed_point {s : ℝ} (F : StripFunction s → StripFunction s)
    {q : ℝ≥0} (hF : ContractingWith q F) (hh : ∀ u, StripHolomorphic u → StripHolomorphic (F u)) :
    ∃! u : StripFunction s, IsFixedPt F u ∧ StripHolomorphic u := by
  let u := hF.fixedPoint F
  have hol (n : ℕ) : StripHolomorphic ((F^[n]) 0) := by
    induction n with
    | zero => exact stripHolomorphic_zero s
    | succ n ih => rw [iterate_succ_apply']; exact hh _ ih
  exact ⟨u, ⟨hF.fixedPoint_isFixedPt, stripHolomorphic_of_tendsto (hF.tendsto_iterate_fixedPoint 0) hol⟩,
    fun _ hv => hF.fixedPoint_unique hv.1⟩

#print axioms stripHolomorphic_of_tendsto
#print axioms strip_ball_holomorphic_fixed_point
#print axioms strip_holomorphic_fixed_point

end
end BasinCrisis
