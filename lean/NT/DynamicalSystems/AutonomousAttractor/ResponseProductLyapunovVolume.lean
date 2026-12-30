import NT.DynamicalSystems.AutonomousAttractor.ResponseProductLyapunov
import Mathlib.MeasureTheory.Function.Jacobian

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

open ResponseTriangular

/-- Pull a circle almost-everywhere statement back to the whole real cover
using the countable partition into fundamental intervals. -/
theorem ae_real_of_ae_unitCircle {f : UnitAddCircle → Prop}
    (hf : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), f θ) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), f (θ:UnitAddCircle) := by
  have hI (k : ℤ) : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), θ∈Ioc (k:ℝ) ((k:ℝ)+1) →
      f (θ:UnitAddCircle) := by
    apply (ae_restrict_iff' measurableSet_Ioc).1
    let h := UnitAddCircle.measurePreserving_mk (k:ℝ)
    have he := Measure.tendsto_ae_map (μ := (volume : Measure ℝ).restrict (Ioc (k:ℝ) ((k:ℝ)+1))) h.measurable.aemeasurable
    rw [h.map_eq] at he
    exact he.eventually hf
  have hall := ae_all_iff.2 hI
  filter_upwards [hall] with θ hθ
  have hs : θ∈⋃ k : ℤ, Ioc (k:ℝ) ((k:ℝ)+1) := by
    have he := iUnion_Ioc_add_intCast (0:ℝ)
    simpa only [zero_add] using he.ge (mem_univ θ)
  obtain ⟨k,hk⟩ := mem_iUnion.1 hs
  exact hθ k hk

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

def SectionRate (p : Parameter) (a : ℝ) (q : V) : Prop :=
  Tendsto (fun n : ℕ => Real.log (fiberJacobian p (q.1.1:UnitAddCircle) n q.2.1)/(n:ℝ))
    atTop (𝓝 a)

theorem unitCircle_real_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun θ : ℝ => (θ:UnitAddCircle))
      (volume : Measure ℝ) (volume : Measure UnitAddCircle) := by
  have hc : Continuous (fun θ : ℝ => (θ : UnitAddCircle)) := AddCircle.continuous_mk' (1:ℝ)
  refine ⟨hc.measurable,Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
  rw [Measure.map_apply hc.measurable hs]
  apply compl_mem_ae_iff.1
  exact ae_real_of_ae_unitCircle (f := fun θ => θ∉s) (compl_mem_ae_iff.2 hz)

theorem sectionRate_ae_real_of_split {L : ℝ} (hL : 0<L)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
      wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u L ∧ growthLimit p θ s Ls) :
    ∀ᵐ q ∂(volume : Measure V), SectionRate p (-2*L) q := by
  let μ : Measure ℝ := volume
  let ν : Measure UnitAddCircle := volume
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : ℝ×ℝ→ℝ) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_fst
  have hphase : Measure.QuasiMeasurePreserving (fun a : ℝ×ℝ => (a.1:UnitAddCircle))
      (μ.prod μ) ν := unitCircle_real_quasiMeasurePreserving.comp hfst
  have hProj : Measure.QuasiMeasurePreserving (fun q : V => ((q.1.1:UnitAddCircle),q.2.1))
      (volume : Measure V) (ν.prod μ) := MeasureTheory.QuasiMeasurePreserving.prodMap hphase hfst
  exact hProj.ae (fiber_exponent_ae_prod p hL hSplit)

/-- Smooth passage maps on the countably many lifted phase bands carry
section null sets to null sets of the full real product coordinates. -/
theorem ae_desuspend_section {good : V→Prop}
    (hgood : ∀ᵐ q ∂(volume : Measure V), good q) :
    ∀ᵐ z ∂(volume : Measure (ℝ×V)),
      good (isoLiftBackward p β i (Int.fract z.1) z.2) := by
  let bad := {z : ℝ×V | ¬good z.2}
  have hb : volume bad=0 := ae_iff.1 <| Measure.quasiMeasurePreserving_snd.ae hgood
  let advance (k : ℤ) (z : ℝ×V) : ℝ×V := (z.1,isoLiftForward p β i (z.1-(k:ℝ)) z.2)
  have hs (k : ℤ) : Differentiable ℝ (advance k) :=
    (contDiff_fst.prodMk ((isoLiftForward_contDiff p β i).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))).differentiable (by simp)
  letI : (volume : Measure (ℝ×V)).IsAddHaarMeasure := by
    let μ : Measure ℝ := volume
    change (μ.prod ((μ.prod μ).prod (μ.prod μ))).IsAddHaarMeasure
    letI : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℝ).IsAddHaarMeasure)
    letI : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ μ
    letI : ((μ.prod μ).prod (μ.prod μ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (μ.prod μ) (μ.prod μ)
    exact Measure.prod.instIsAddHaarMeasure μ ((μ.prod μ).prod (μ.prod μ))
  have hz : volume (⋃ k : ℤ, advance k '' bad)=0 :=
    measure_iUnion_null_iff.2 fun k =>
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hs k).differentiableOn hb
  have hGood : ∀ᵐ z ∂(volume : Measure (ℝ×V)), z∉⋃ k : ℤ, advance k '' bad :=
    compl_mem_ae_iff.2 hz
  filter_upwards [hGood] with z hnot
  by_contra hn
  apply hnot
  refine mem_iUnion.2 ⟨⌊z.1⌋,((z.1,isoLiftBackward p β i (Int.fract z.1) z.2) : ℝ×V),hn,?_⟩
  exact Prod.ext rfl (isoLiftForward_backward p β i _ _)

/-- The zero exponent holds for Lebesgue almost every point of the
five-dimensional flat product cover, conditional on the stated cocycle split.
The proof transports null sets through smooth passage maps on all phase bands. -/
theorem productFlow_flat_lyapunov_ae_volume_of_split {L : ℝ} (hL : 0<L)
    (hSplit : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ∃ u s Ls, u≠0 ∧ s≠0 ∧
      wedge u s≠0 ∧ Ls<0 ∧ growthLimit p θ u L ∧ growthLimit p θ s Ls) :
    ∀ᵐ z ∂(volume : Measure (ℝ×V)), Tendsto (fun t : ℝ =>
      Real.log ‖fderiv ℝ (productFlatTimeMap p β i hQ c hB hPulse hR z t) z‖/t)
      atTop (𝓝 0) := by
  filter_upwards [ae_desuspend_section p β i (sectionRate_ae_real_of_split p hL hSplit)]
    with z hz
  apply productFlow_flat_lyapunov_zero p β i hQ c hB hPulse hR z
    (show -2*L≤0 by linarith only [hL])
  exact hz

#print axioms ae_real_of_ae_unitCircle
#print axioms sectionRate_ae_real_of_split
#print axioms ae_desuspend_section
#print axioms productFlow_flat_lyapunov_ae_volume_of_split

end
end AutonomousStrange.BaseProjective
