import NT.NetworkScience.DeletionOrdering.FixedCountPhaseReversal
import NT.NetworkScience.DeletionOrdering.SampledLiteralCoupling

open Finset Filter
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match Retention SubsetSample

def FixedDesign.prescribedTest {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (M : Counts) (f : SimpleGraph (Vertex n)→ℝ) : ℝ :=
  FiniteAverage.mean (fun p : Full (stubColor (n := n)) M =>
    fixedSizeMean D.kept (fun T => f (retainedGraph p (fixedFlags D.equiv D.outside T))))

lemma FixedDesign.prescribedTest_nonneg {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (M : Counts) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G) :
    0 ≤ D.prescribedTest M f := by
  unfold FixedDesign.prescribedTest FiniteAverage.mean
  exact div_nonneg (Finset.sum_nonneg fun p _ => fixedSizeMean_nonneg (fun T => hf _)) (Nat.cast_nonneg _)

lemma FixedDesign.prescribedTest_le {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s)
    (M : Counts) (f : SimpleGraph (Vertex n)→ℝ) (hf : ∀ G,0 ≤ f G)
    (hmono : Monotone f ∨ Antitone f) : D.prescribedTest M f ≤ 512*tableSiteTest n M s f := by
  unfold FixedDesign.prescribedTest tableSiteTest
  rw [← FiniteAverage.mean_const_mul]
  apply FiniteAverage.mean_le
  intro p
  let g (T : Finset D.Eligible) := f (retainedGraph p (fixedFlags D.equiv D.outside T))
  change fixedSizeMean D.kept g ≤ 512*_
  rw [average_fixed_outside D.equiv _ D.rate D.outside D.rate_inl D.rate_inr]
  have he (χ : D.Eligible→Bool) :
      f (retainedGraph p (liftFlags D.equiv D.outside χ))=g (selected χ) := by
    unfold g fixedFlags
    rw [show masksEquivSets.symm (selected χ)=χ from masksEquivSets.symm_apply_apply χ]
  simp_rw [he]
  have hle {S T : Finset D.Eligible} (h : S⊆T) :
      retainedGraph p (fixedFlags D.equiv D.outside S) ≤ retainedGraph p (fixedFlags D.equiv D.outside T) :=
    fun u v hu => ⟨hu.1,fixedFlags_mono D.equiv D.outside h u hu.2.1,
      fixedFlags_mono D.equiv D.outside h v hu.2.2⟩
  rcases hmono with hm | hm
  · exact fixedSize_increasing_bound D.rate D.rate.2.1 D.rate.2.2 D.kept D.atMean D.variance
      g (fun _ => hf _) (fun _ _ h => hm (hle h))
  · exact fixedSize_decreasing_bound D.rate D.rate.2.1 D.rate.2.2 D.kept D.atMean D.variance
      g (fun _ => hf _) (fun _ _ h => hm (hle h))

lemma prescribed_negative_table_test (plus : Bool) (n : ℕ) (ε : ℝ) :
    tableSiteTest n (poolCounts plus n) (subcriticalRetention plus) (giantIndicator ε)=
      linearProbability (cutGraph plus n) (cutWeight plus n) ε := by
  let f (p : Full (stubColor (n := n)) (poolCounts plus n)) :=
    Retention.average (fun v : Vertex n => (subcriticalRetention plus v.1:ℝ)) ∅
      (fun χ => giantIndicator ε (retainedGraph p χ))
  change FiniteAverage.mean f=_
  rw [← FiniteAverage.mean_equiv (blankEquiv plus n) f]
  unfold linearProbability FiniteAverage.mean f Retention.average
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  unfold giantIndicator cutWeight cutGraph
  change (Retention.weight (fun v : Vertex n => (subcriticalRetention plus v.1:ℝ)) ∅ χ*
      (if FiniteGraph.hasLinearComponent (retainedGraph p.1 χ) ε then (1:ℝ) else 0))/
      Fintype.card (blank plus n).Completion =
    if FiniteGraph.hasLinearComponent (retainedGraph p.1 χ) ε then
      Retention.weight (fun v : Vertex n => (subcriticalRetention plus v.1:ℝ)) ∅ χ/
        Fintype.card (blank plus n).Completion else 0
  split_ifs <;> simp

/-- The four exact-count phase limits also hold when the mixing
table is prescribed exactly rather than sampled under Eq. (29). -/
theorem prescribed_literal_phase_reversal :
    (∀ plus ε,0<ε → Tendsto (fun n => (negativeDesign plus n).prescribedTest (poolCounts plus (n+1))
      (giantIndicator ε)) atTop (𝓝 0)) ∧
    (∀ plus,∃ ε>0,Tendsto (fun n => (positiveDesign plus n).prescribedTest (poolCounts plus (n+1))
      (noGiantIndicator ε)) atTop (𝓝 0)) := by
  constructor
  · intro plus ε hε
    have h := (exact_subcritical_no_giant plus ε hε).const_mul (512:ℝ)
    rw [mul_zero] at h
    simp_rw [← prescribed_negative_table_test plus] at h
    exact squeeze_zero (fun n => (negativeDesign plus n).prescribedTest_nonneg _ _ (giantIndicator_nonneg ε))
      (fun n => (negativeDesign plus n).prescribedTest_le _ _ (giantIndicator_nonneg ε)
        (Or.inl (giantIndicator_mono ε))) h
  · intro plus
    obtain ⟨ε,hε,h⟩ := exact_supercritical_giant plus
    have hh := h.const_mul (512:ℝ)
    rw [mul_zero] at hh
    refine ⟨ε,hε,squeeze_zero (fun n => (positiveDesign plus n).prescribedTest_nonneg _ _
      (noGiantIndicator_nonneg ε)) (fun n => (positiveDesign plus n).prescribedTest_le _ _
        (noGiantIndicator_nonneg ε) (Or.inr (noGiantIndicator_antitone ε))) ?_⟩
    exact hh

#print axioms prescribed_literal_phase_reversal

end Pairing
end
end Newman
