import NT.DynamicalSystems.BasinCrisis.CriticalLawContact
import NT.DynamicalSystems.BasinCrisis.CoupledEscapeCone
import Mathlib.Dynamics.Ergodic.Conservative

namespace BasinCrisis

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ENNReal
noncomputable section

private theorem ae_ergodic_visits_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X→X} (m : ProbabilityMeasure X)
    (hE : Ergodic f (m : Measure X)) {B : Set X} (hB : IsOpen B)
    (hPos : (m : Measure X) B≠0) :
    ∀ᵐ x ∂(m : Measure X), ∃ n : ℕ, (f^[n]) x∈B := by
  let U := ⋃ n : ℕ, (f^[n]) ⁻¹' B
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion (fun n => hB.measurableSet.preimage (hE.measurable.iterate n))
  have hPre : f ⁻¹' U ⊆ U := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change (f^[n+1]) x∈B
    rw [iterate_succ_apply]
    exact hn
  have hFin : (m : Measure X) U≠∞ := measure_ne_top _ _
  have hu := hE.ae_empty_or_univ_of_preimage_ae_le' hU.nullMeasurableSet
    (Eventually.of_forall hPre) hFin
  have hBsub : B⊆U := fun x hx => mem_iUnion.mpr ⟨0,by simpa only [iterate_zero_apply] using hx⟩
  rcases hu with hz|hfull
  · have h0 : (m : Measure X) U=0 := (measure_congr hz).trans measure_empty
    exact False.elim (hPos (measure_mono_null hBsub h0))
  · filter_upwards [hfull] with x hx
    exact mem_iUnion.mp (hx.mpr (mem_univ x))

/-- Almost every point for an ergodic invariant probability is
recurrent and has a forward orbit dense in that measure's support.
This is a theorem for the invariant probability, independently of
whether physical volume gives the support itself positive measure. -/
theorem ae_ergodic_recurrent_dense_support {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {f : X→X} (hf : Continuous f) (m : ProbabilityMeasure X)
    (hE : Ergodic f (m : Measure X)) :
    ∀ᵐ x ∂(m : Measure X), x∈(m : Measure X).support ∧
      closure (range (fun n : ℕ => (f^[n]) x))=(m : Measure X).support ∧
      ∀ s∈𝓝 x, ∃ᶠ n in atTop, (f^[n]) x∈s := by
  have hAll : ∀ B∈countableBasis X,
      ∀ᵐ x ∂(m : Measure X), (m : Measure X) B≠0 → ∃ n : ℕ, (f^[n]) x∈B := by
    intro B hB
    by_cases h : (m : Measure X) B=0
    · exact Eventually.of_forall (fun x hn => False.elim (hn h))
    · exact (ae_ergodic_visits_open m hE (isOpen_of_mem_countableBasis hB) h).mono
        (fun x hx _ => hx)
  have hRec := hE.toMeasurePreserving.conservative.ae_frequently_mem_of_mem_nhds
  have hall := (ae_ball_iff (countable_countableBasis X)).2 hAll
  filter_upwards [hall,hRec,(m : Measure X).support_mem_ae] with x hx hrec hs
  refine ⟨hs,?_ ,hrec⟩
  apply Subset.antisymm
  · have hin := invariant_probability_support_forward hf m hE.toMeasurePreserving
    exact closure_minimal (by rintro p ⟨n,rfl⟩; exact hin.iterate n hs) (m : Measure X).isClosed_support
  · intro q hq
    apply mem_closure_iff.mpr
    intro U hU hqU
    obtain ⟨B,hB,hqB,hBU⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (hU.mem_nhds hqU)
    rw [Measure.support_eq_forall_isOpen] at hq
    obtain ⟨n,hn⟩ := hx B hB (hq B hqB (isOpen_of_mem_countableBasis hB)).ne'
    exact ⟨(f^[n]) x,hBU hn,mem_range_self n⟩

/-- Cone expansion gives an actual exponentially growing tangent
direction of the iterated shifted lift, at every trapped point. -/
theorem HorizontalConeJetBounds.iterated_horizontal_expansion
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ℝ×Z→ℝ×Z} {K : Set (ℝ×Z)} {Λ A B H : ℝ}
    (J : HorizontalConeJetBounds F K Λ A B H) (hF : Differentiable ℝ F)
    (hIn : MapsTo F K K) {p : ℝ×Z} (hp : p∈K) (n : ℕ) :
    Λ^n≤‖fderiv ℝ (F^[n]) p ((1,0):ℝ×Z)‖ := by
  let v (i : ℕ) := fderiv ℝ (F^[i]) p ((1,0):ℝ×Z)
  have hΛ : 0<Λ := zero_lt_one.trans J.expander
  have h (i : ℕ) : Λ^i≤(v i).1 ∧ ‖(v i).2‖≤(v i).1 := by
    induction i with
    | zero =>
      simp only [v,iterate_zero,fderiv_id,ContinuousLinearMap.id_apply,pow_zero,norm_zero]
      exact ⟨le_rfl,zero_le_one⟩
    | succ i ih =>
      have hpos : 0<(v i).1 := (pow_pos hΛ _).trans_le ih.1
      let b := ((v i).1)⁻¹ • (v i).2
      have hb : ‖b‖≤1 := by
        rw [show b=((v i).1)⁻¹ • (v i).2 from rfl, norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos)]
        exact (mul_le_mul_of_nonneg_left ih.2 (inv_nonneg.mpr hpos.le)).trans_eq
          (inv_mul_cancel₀ hpos.ne')
      have he : v i=(v i).1 • ((1,b):ℝ×Z) := by
        apply Prod.ext
        · change (v i).1=(v i).1*1
          rw [mul_one]
        · change (v i).2=(v i).1 • ((v i).1⁻¹ • (v i).2)
          rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
      let D := fderiv ℝ F ((F^[i]) p)
      have hStep : v (i+1)=(v i).1 • D (1,b) := by
        unfold v
        rw [iterate_succ',fderiv_comp p (hF _) ((hF.iterate i) _),ContinuousLinearMap.comp_apply]
        change D (v i)=(v i).1 • D (1,b)
        rw [←map_smul,←he]
      have hBase := hIn.iterate i hp
      rw [hStep]
      change Λ^(i+1)≤(v i).1*(D (1,b)).1 ∧ ‖(v i).1 • (D (1,b)).2‖≤(v i).1*(D (1,b)).1
      refine ⟨?_,?_⟩
      · rw [pow_succ]
        exact mul_le_mul ih.1 (J.expansion _ hBase b hb) hΛ.le hpos.le
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left (J.cone _ hBase b hb) hpos.le
  exact (h n).1.trans ((le_abs_self _).trans (norm_fst_le (v n)))

#print axioms ae_ergodic_recurrent_dense_support
#print axioms HorizontalConeJetBounds.iterated_horizontal_expansion

end
end BasinCrisis
