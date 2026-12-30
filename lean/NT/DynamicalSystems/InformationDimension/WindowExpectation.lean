import NT.DynamicalSystems.InformationDimension.PrefixReadout
import NT.DynamicalSystems.InformationDimension.StoppedPartition
import NT.DynamicalSystems.InformationDimension.OrbitWindows

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section

def wordPairs (m : ℕ) : Finset (List Bool × List Bool) :=
  (wordsAtLength m) ×ˢ (wordsAtLength m)

theorem wordPairs_lengths {m : ℕ} {uv : List Bool × List Bool}
    (huv : uv ∈ wordPairs m) : uv.1.length=m ∧ uv.2.length=m := by
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  exact ⟨mem_wordsAtLength.mp hu,mem_wordsAtLength.mp hv⟩

def wordPairConcat (uv : List Bool × List Bool) : List Bool := uv.1.reverse++uv.2

theorem wordPairConcat_inj {m : ℕ} :
    Set.InjOn wordPairConcat (↑(wordPairs m) : Set (List Bool × List Bool)) := by
  intro u hu v hv h
  have hU : u.1.reverse.length=m := by simpa using (wordPairs_lengths hu).1
  have hV : v.1.reverse.length=m := by simpa using (wordPairs_lengths hv).1
  have hfst := congrArg (List.take m) h
  have hsnd := congrArg (List.drop m) h
  change (u.1.reverse++u.2).take m=(v.1.reverse++v.2).take m at hfst
  rw [List.take_left' hU,List.take_left' hV] at hfst
  change (u.1.reverse++u.2).drop m=(v.1.reverse++v.2).drop m at hsnd
  rw [List.drop_left' hU,List.drop_left' hV] at hsnd
  exact Prod.ext (List.reverse_inj.mp hfst) hsnd

theorem split_word {w : List Bool} {m : ℕ} (hw : w.length=m+m) :
    ∃ uv ∈ wordPairs m, wordPairConcat uv=w := by
  refine ⟨((w.take m).reverse,w.drop m),?_,?_⟩
  · apply Finset.mem_product.mpr
    constructor <;> apply mem_wordsAtLength.mpr
    · simp [hw,min_eq_left (Nat.le_add_right m m)]
    · simp [hw]
  · simp [wordPairConcat,List.take_append_drop]

namespace Strips

variable (B : Strips)

def pairRepresentative (uv : List Bool × List Bool) : ℝ × ℝ :=
  (B.mapWord uv.1 0,B.param.phaseWordMap uv.2 0)

def addressPhasePoint (z : Address × ℝ) : ℝ × ℝ := (B.stableCode z.1,z.2)

def truncatedPoint (m : ℕ) (z : Address × ℝ) : ℝ × ℝ :=
  B.pairRepresentative (prefixWord m z.1,prefixWord m (B.param.phaseAddress z.2))

abbrev pairCylinder (uv : List Bool × List Bool) : Set (Address × ℝ) :=
  addressCylinder uv.1 ×ˢ (B.param.phaseAddress ⁻¹' addressCylinder uv.2)

theorem pairCylinder_measurable (uv : List Bool × List Bool) : MeasurableSet (B.pairCylinder uv) :=
  (addressCylinder_measurable _).prod (B.param.phaseAddress_measurable (addressCylinder_measurable _))

theorem pairCylinder_mass (uv : List Bool × List Bool) :
    B.chartLaw.real (B.pairCylinder uv) =
      B.param.addressLaw.real (addressCylinder (wordPairConcat uv)) := by
  rw [chartLaw,measureReal_prod_prod,measureReal_def (μ := phaseLaw),
    B.param.phaseCylinder_mass_matches_addressLaw]
  change B.param.addressLaw.real (addressCylinder uv.1) *
    B.param.addressLaw.real (addressCylinder uv.2) = _
  rw [wordPairConcat,B.param.cylinderMass_append,B.param.cylinderMass_reverse]

theorem truncated_readout_sum (m : ℕ) (F : ℝ × ℝ → ℝ) (z : Address × ℝ) :
    F (B.truncatedPoint m z) =
      ∑ uv ∈ wordPairs m, (B.pairCylinder uv).indicator (fun _ => F (B.pairRepresentative uv)) z := by
  classical
  let uv := (prefixWord m z.1,prefixWord m (B.param.phaseAddress z.2))
  have huv : uv ∈ wordPairs m :=
    Finset.mem_product.mpr ⟨mem_wordsAtLength.mpr (prefixWord_length _ _),
      mem_wordsAtLength.mpr (prefixWord_length _ _)⟩
  have hz : z ∈ B.pairCylinder uv :=
    ⟨prefix_mem_cylinder _ _,prefix_mem_cylinder _ _⟩
  symm
  rw [Finset.sum_eq_single_of_mem uv huv]
  · exact Set.indicator_of_mem hz _
  · intro v hv hne
    apply indicator_of_notMem (f := fun _ => F (B.pairRepresentative v))
    intro hvz
    have hlen := wordPairs_lengths hv
    apply hne
    exact Prod.ext
      (prefix_eq_of_cylinder_at (mem_wordsAtLength.mpr hlen.1) hvz.1).symm
      (prefix_eq_of_cylinder_at (mem_wordsAtLength.mpr hlen.2) hvz.2).symm

theorem pairRepresentative_concat {m : ℕ} {uv : List Bool × List Bool}
    (huv : uv ∈ wordPairs m) :
    B.windowRepresentative m (wordPairConcat uv) = B.pairRepresentative uv := by
  have hU : uv.1.reverse.length=m := by simpa using (wordPairs_lengths huv).1
  simp only [wordPairConcat,windowRepresentative,List.take_left' hU,List.drop_left' hU,
    List.reverse_reverse,pairRepresentative]

theorem window_readout_sum (m : ℕ) (F : ℝ × ℝ → ℝ) (x : Address) :
    F (B.windowRepresentative m (prefixWord (m+m) x)) =
      ∑ uv ∈ wordPairs m, (addressCylinder (wordPairConcat uv)).indicator
        (fun _ => F (B.pairRepresentative uv)) x := by
  classical
  obtain ⟨uv,huv,hx⟩ := split_word (prefixWord_length (m+m) x)
  symm
  rw [Finset.sum_eq_single_of_mem uv huv]
  · have hm : x ∈ addressCylinder (wordPairConcat uv) := hx.symm ▸ prefix_mem_cylinder _ _
    rw [indicator_of_mem hm,← hx,B.pairRepresentative_concat huv]
  · intro v hv hne
    apply indicator_of_notMem (f := fun _ => F (B.pairRepresentative v))
    intro hm
    have hl := wordPairs_lengths hv
    have hw : (wordPairConcat v).length = m+m := by simp [wordPairConcat,hl.1,hl.2]
    have hv' := prefix_eq_of_cylinder_at (mem_wordsAtLength.mpr hw) hm
    exact hne (wordPairConcat_inj hv huv (hv'.symm.trans hx.symm))

/-- The expected finite orbit approximant is exactly the truncated stable
and phase readout under the coded chart law. Reversal of the past does
not change its Bernoulli weight. -/
theorem window_expectation (m : ℕ) (F : ℝ × ℝ → ℝ) :
    (∫ x, F (B.windowRepresentative m (prefixWord (m+m) x)) ∂B.param.addressLaw) =
      ∫ z, F (B.truncatedPoint m z) ∂B.chartLaw := by
  simp_rw [B.window_readout_sum m F,B.truncated_readout_sum m F]
  have h₁ (uv : List Bool × List Bool) : Integrable
      ((addressCylinder (wordPairConcat uv)).indicator (fun _ => F (B.pairRepresentative uv)))
      B.param.addressLaw := (integrable_const _).indicator (addressCylinder_measurable _)
  have h₂ (uv : List Bool × List Bool) : Integrable
      ((B.pairCylinder uv).indicator (fun _ => F (B.pairRepresentative uv))) B.chartLaw :=
    (integrable_const _).indicator (B.pairCylinder_measurable uv)
  rw [integral_finset_sum (wordPairs m) (fun uv _ => h₁ uv),
    integral_finset_sum (wordPairs m) (fun uv _ => h₂ uv)]
  apply Finset.sum_congr rfl
  intro uv _
  rw [integral_indicator (addressCylinder_measurable _),integral_indicator (B.pairCylinder_measurable _),
    setIntegral_const,setIntegral_const,B.pairCylinder_mass]

#print axioms window_expectation

end Strips
end
end FOY
