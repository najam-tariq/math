import NT.DiscreteGeometry.MixedPackings.MarkErgodicity
import NT.DiscreteGeometry.MixedPackings.SuspensionConfigurations
import NT.DiscreteGeometry.MixedPackings.VerticalPeriod
import Mathlib.Probability.BorelCantelli

open Set Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory MeasurableSpace
open scoped Topology ENNReal

namespace TSStack
noncomputable section

private def bitCylinder (i : ℤ) (b : Bool) : Set Marks :=
  (fun ω : Marks => ω i) ⁻¹' {b}

private theorem bitCylinder_measure (i : ℤ) (b : Bool) :
    fairLaw ℤ (bitCylinder i b) = (1/2:ℝ≥0∞) := by
  have hp := measurePreserving_eval_infinitePi (fun _ : ℤ => fairBit.toMeasure) i
  exact (hp.measure_preimage (measurableSet_singleton b).nullMeasurableSet).trans
    (fairBit_singleton b)

private theorem bitCylinder_depends (i : ℤ) (b : Bool) : DependsOn {i} (bitCylinder i b) := by
  intro x y h
  change x i ∈ ({b}:Set Bool) ↔ y i ∈ ({b}:Set Bool)
  rw [h i (Finset.mem_singleton_self i)]

/-- In the fair mark law, the set of words with any specified nonzero
integer period has measure zero. The periodicity event is invariant;
two independent coordinates with unequal values exclude measure one. -/
theorem mark_period_measure_zero {k : ℤ} (hk : k ≠ 0) :
    fairLaw ℤ {ω : Marks | Function.Periodic ω k} = 0 := by
  let E : Set Marks := {ω : Marks | Function.Periodic ω k}
  let A : ℤ → Set Marks := fun i => {ω | ω (i+k)=ω i}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i : ℤ, A i := by
      ext ω
      simp [E,A,Function.Periodic]
    rw [he]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_pi_apply (i+k)) (measurable_pi_apply i))
  have hinv (i : ℤ) : markShift i ⁻¹' E = E := by
    ext ω
    change (∀ j : ℤ, ω (i+(j+k))=ω (i+j)) ↔ ∀ j : ℤ, ω (j+k)=ω j
    constructor
    · intro h j
      have he₁ : i+(j-i+k) = j+k := by omega
      have he₂ : i+(j-i) = j := by omega
      simpa only [he₁,he₂] using h (j-i)
    · intro h j
      simpa only [add_assoc] using h (i+j)
  let D := bitCylinder 0 false ∩ bitCylinder k true
  have hdis : Disjoint ({0}:Finset ℤ) {k} := by simpa using (Ne.symm hk)
  have hD : fairLaw ℤ D = (1/4:ℝ≥0∞) := by
    rw [show D=bitCylinder 0 false ∩ bitCylinder k true from rfl,
      dependsOn_inter_measure (bitCylinder_depends 0 false) (bitCylinder_depends k true) hdis,
      bitCylinder_measure,bitCylinder_measure]
    have hh : ((2:ℝ≥0∞)*2)⁻¹ = (2:ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹ :=
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))
    simpa only [one_div,show (2:ℝ≥0∞)*2=4 by norm_num] using hh.symm
  have hsub : D ⊆ Eᶜ := by
    rintro ω ⟨h₀,hk'⟩ hP
    have he := (show Function.Periodic ω k from hP) 0
    change ω 0 = false at h₀
    change ω k = true at hk'
    rw [zero_add,hk',h₀] at he
    contradiction
  rcases invariant_mark_zero_one hE hinv with hz | ho
  · exact hz
  · have h := measure_mono (μ:=fairLaw ℤ) hsub
    rw [measure_compl hE (measure_ne_top _ _),ho,measure_univ,tsub_self,hD] at h
    norm_num at h

theorem fair_ae_mark_aperiodic :
    ∀ᵐ ω ∂fairLaw ℤ, ∀ k : ℤ, k ≠ 0 → ¬ Function.Periodic ω k := by
  apply ae_all_iff.mpr
  intro k
  by_cases hk : k=0
  · filter_upwards with ω hn
    exact False.elim (hn hk)
  · apply ae_iff.mpr
    simpa only [hk, Ne, not_false_eq_true, true_implies, not_not] using
      (mark_period_measure_zero hk)

private theorem fair_frequently_false_along (ι : ℕ → ℤ) (hι : Function.Injective ι) :
    ∀ᵐ ω ∂fairLaw ℤ, ∃ᶠ n in atTop, ω (ι n) = false := by
  let A (n : ℕ) := bitCylinder (ι n) false
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurable_pi_apply (ι n)) (measurableSet_singleton false)
  have hi : iIndepFun (fun (i : ℤ) (ω : Marks) => ω i) (fairLaw ℤ) :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have hj := iIndepFun.precomp hι hi
  have hInd : iIndepSet A (fairLaw ℤ) := by
    apply (iIndepSet_iff_meas_biInter hA).mpr
    intro s
    exact hj.meas_biInter (fun i _ => ⟨{false},measurableSet_singleton false,rfl⟩)
  have hSum : (∑' n : ℕ, fairLaw ℤ (A n)) = ∞ := by
    simp only [A,bitCylinder_measure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have hOne := ProbabilityTheory.measure_limsup_eq_one hA hInd hSum
  have hae : limsup A atTop ∈ ae (fairLaw ℤ) := by
    apply mem_ae_iff.mpr
    rw [measure_compl (MeasurableSet.measurableSet_limsup hA) (measure_ne_top _ _),hOne,
      measure_univ,tsub_self]
  have hae' : ∀ᵐ ω ∂fairLaw ℤ, ω ∈ limsup A atTop := hae
  exact hae'.mono (fun ω hω => by
    have hFreq : ∃ᶠ n in (atTop : Filter ℕ), ω ∈ A n := mem_limsup_iff_frequently_mem.mp hω
    exact hFreq)

theorem fair_ae_false_unbounded_both :
    ∀ᵐ ω ∂fairLaw ℤ, (∀ i : ℤ, ∃ j > i, ω j=false) ∧ (∀ i : ℤ, ∃ j < i, ω j=false) := by
  have hpos : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
  have hneg : Function.Injective (fun n : ℕ => -(n:ℤ)) := neg_injective.comp hpos
  filter_upwards [fair_frequently_false_along _ hpos,fair_frequently_false_along _ hneg] with ω hr hl
  constructor
  · intro i
    obtain ⟨n,hn,hi⟩ := (hr.and_eventually (eventually_ge_atTop (i.toNat+1))).exists
    exact ⟨(n:ℤ),by omega,hn⟩
  · intro i
    obtain ⟨n,hn,hi⟩ := (hl.and_eventually (eventually_ge_atTop ((-i).toNat+1))).exists
    exact ⟨-(n:ℤ),by omega,hn⟩

/-- Null mark events remain null under the very same normalized suspended
law used by the stationary ball-count result. -/
private theorem suspension_ae_of_mark_ae {P : Marks → Prop}
    (h : ∀ᵐ ω ∂fairLaw ℤ, P ω) : ∀ᵐ x ∂suspensionLaw, P x.1 := by
  let E : Set Marks := {ω | ¬ P ω}
  have h0 : fairLaw ℤ E=0 := ae_iff.mp h
  have he : {x : SuspensionAmbient | ¬ P x.1} = E ×ˢ (univ : Set (ℝ×R3)) := by
    ext x
    simp [E]
  have hn : ambientLaw (E ×ˢ (univ : Set (ℝ×R3)))=0 := by
    rw [ambientLaw,prod_prod,h0,zero_mul]
  rw [ae_iff,he,suspensionLaw,cond_apply roofCell_measurable]
  have hi : ambientLaw (roofCell ∩ (E ×ˢ (univ : Set (ℝ×R3))))=0 :=
    measure_mono_null inter_subset_right hn
  rw [hi,mul_zero]

private theorem bitGap_injective : Function.Injective bitGap := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitGap]

/-- Almost every actual suspended packing has no vertical translation period
and has O interlocks arbitrarily far in both index directions. -/
theorem suspension_ae_vertical_aperiodicity :
    ∀ᵐ x ∂suspensionLaw,
      (∀ (a : R3) (v : ℝ),
        (fun z => z+toEuclidean (a,v)) '' (ambientStack x).euclideanCenters =
          (ambientStack x).euclideanCenters → v=0) ∧
      (∀ i : ℤ, ∃ j > i, (ambientStack x).mark j=Gap.ortho) ∧
      (∀ i : ℤ, ∃ j < i, (ambientStack x).mark j=Gap.ortho) := by
  filter_upwards [suspension_ae_of_mark_ae fair_ae_mark_aperiodic,
    suspension_ae_of_mark_ae fair_ae_false_unbounded_both] with x hp ho
  refine ⟨?_,?_,?_⟩
  · intro a v he
    by_contra hv
    obtain ⟨k,hk,hp'⟩ := (ambientStack x).mark_period_of_vertical_translation a hv he
    exact hp k hk (fun i => bitGap_injective (hp' i))
  · intro i
    obtain ⟨j,hj,h⟩ := ho.1 i
    exact ⟨j,hj,by simp [ambientStack,bitGap,h]⟩
  · intro i
    obtain ⟨j,hj,h⟩ := ho.2 i
    exact ⟨j,hj,by simp [ambientStack,bitGap,h]⟩

#print axioms mark_period_measure_zero
#print axioms fair_ae_false_unbounded_both
#print axioms suspension_ae_vertical_aperiodicity

end
end TSStack
