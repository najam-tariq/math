import NT.QuantumInformation.LocalRanks.SimplexMarginal
import NT.QuantumInformation.LocalRanks.SpectrumHaarBound

open Finset MeasureTheory
open scoped BigOperators
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem tailDeviation_reindex (e : I≃J) (a : J→ℝ) :
    tailDeviation (a ∘ e)=tailDeviation a := by
  have hc := Fintype.card_congr e
  have hs (f : ℝ→ℝ) : (∑ i∈tailSet (a∘e),f ((a∘e) i))=∑ j∈tailSet a,f (a j) := by
    simp only [tailSet,Finset.sum_filter,Function.comp_apply,hc]
    exact e.sum_comp (fun j => if a j≤4/(Fintype.card J:ℝ) then f (a j) else 0)
  have hn : (tailSet (a∘e)).card=(tailSet a).card := by
    have h := hs (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  have hm : tailMean (a∘e)=tailMean a := by
    unfold tailMean
    rw [hn]
    exact congrArg (fun z : ℝ => z/((tailSet a).card:ℝ)) (hs (fun x=>x))
  unfold tailDeviation
  rw [hm]
  exact hs (fun x => |x-tailMean a|)

theorem simplex_reindex (e : I≃J) {a : J→ℝ} (h : a∈stdSimplex ℝ J) :
    a ∘ e ∈ stdSimplex ℝ I :=
  ⟨fun i => h.1 (e i),(e.sum_comp a).trans h.2⟩

lemma measurable_tail_sums {f : (I→ℝ)→I→ℝ}
    (hf : ∀ i,Measurable (fun a => f a i)) :
    Measurable (fun a : I→ℝ => ∑ i∈tailSet a,f a i) := by
  classical
  simp only [tailSet,Finset.sum_filter]
  exact Finset.measurable_sum _ fun i _ =>
    (hf i).ite (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const

theorem measurable_tailMean : Measurable (tailMean (I:=I)) := by
  have hn : Measurable fun a : I→ℝ => ((tailSet a).card:ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (measurable_tail_sums (I:=I) (f:=fun _ _ => 1) (fun _ => measurable_const))
  exact (measurable_tail_sums (fun i => measurable_pi_apply i)).div hn

theorem measurable_tailDeviation : Measurable (tailDeviation (I:=I)) :=
  measurable_tail_sums fun i => continuous_abs.measurable.comp ((measurable_pi_apply i).sub measurable_tailMean)

theorem continuous_completedSpectrum (m : ℕ) :
    Continuous (completedSpectrum (m:=m)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const.sub (continuous_finset_sum _ fun j _ => continuous_apply j)
  · exact continuous_apply j

end
end SeparableVolume
