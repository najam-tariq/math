import NT.MetricGeometry.SparseBranches.SpliceLaws

open Set MeasureTheory
open scoped BigOperators ENNReal
namespace SparseBranching
noncomputable section

/-- A cylinder specifying the first k sheet bits. -/
def prefixCylinder (k : ℕ) (b : BitStream) : Set BitStream :=
  Set.pi (↑(Finset.range k) : Set ℕ) (fun j => {b j})

lemma mem_prefixCylinder (k : ℕ) (b c : BitStream) :
    c∈prefixCylinder k b ↔ ∀ j<k, c j=b j := by
  simp [prefixCylinder,Set.mem_pi]

theorem prefixCylinder_measurable (k : ℕ) (b : BitStream) :
    MeasurableSet (prefixCylinder k b) :=
  .pi (Finset.range k).countable_toSet fun j _ => measurableSet_singleton (b j)

def prefixMarginal (k : ℕ) (b : BitStream) (j : ℕ) : Measure Bool :=
  if j<k then Measure.dirac (b j) else fairBit

instance prefixMarginal_probability (k : ℕ) (b : BitStream) (j : ℕ) :
    IsProbabilityMeasure (prefixMarginal k b j) := by
  unfold prefixMarginal
  split_ifs <;> infer_instance

def prefixLaw (k : ℕ) (b : BitStream) : Measure BitStream :=
  Measure.infinitePi (prefixMarginal k b)

instance prefixLaw_probability (k : ℕ) (b : BitStream) : IsProbabilityMeasure (prefixLaw k b) := by
  unfold prefixLaw
  infer_instance

def prefixWeight (k : ℕ) : ℝ≥0∞ := (1/2)^k

lemma prefixWeight_ne_zero (k : ℕ) : prefixWeight k≠0 :=
  pow_ne_zero _ (by simp)

lemma prefixWeight_ne_top (k : ℕ) : prefixWeight k≠∞ := by
  unfold prefixWeight
  simp

lemma fairBit_singleton_inter (b : Bool) {s : Set Bool} (hs : MeasurableSet s) :
    fairBit ({b} ∩ s)=(1/2)*(Measure.dirac b) s := by
  by_cases h : b∈s
  · rw [show {b} ∩ s={b} by simp [h],fairBit_singleton]
    simp [Measure.dirac_apply' _ hs,h]
  · rw [show {b} ∩ s=∅ by simp [h]]
    simp [Measure.dirac_apply' _ hs,h]

/-- Restricting the fair bit stream to an exact finite prefix gives
the product of the fixed prefix atoms and the unchanged fair tail,
times the mass of that prefix. -/
theorem streamLaw_restrict_prefix (k : ℕ) (b : BitStream) :
    streamLaw.restrict (prefixCylinder k b)=prefixWeight k • prefixLaw k b := by
  classical
  let w := prefixWeight k
  have hw0 : w≠0 := prefixWeight_ne_zero k
  have hwT : w≠∞ := prefixWeight_ne_top k
  have he : w⁻¹ • streamLaw.restrict (prefixCylinder k b)=prefixLaw k b := by
    apply Measure.eq_infinitePi
    intro I t ht
    let P := Finset.range k
    let Q := I.filter fun j => ¬j<k
    let u (j : ℕ) : Set Bool :=
      if j<k then {b j} ∩ (if j∈I then t j else univ) else t j
    have hbox : Set.pi (↑I : Set ℕ) t ∩ prefixCylinder k b =
        Set.pi (↑(P ∪ Q) : Set ℕ) u := by
      ext x
      simp only [P,Q,mem_inter_iff,mem_pi,mem_prefixCylinder,Finset.coe_union,Finset.mem_coe,
        Finset.mem_range,mem_union,Finset.mem_filter]
      change ((∀ j∈I, x j∈t j) ∧ ∀ j<k, x j=b j) ↔
        (∀ j, j<k ∨ (j∈I ∧ ¬j<k) → x j∈u j)
      constructor
      · rintro ⟨hI,hP⟩ j (hj|hj)
        · simp only [u,if_pos hj,mem_inter_iff,mem_singleton_iff]
          refine ⟨hP j hj,?_⟩
          by_cases hh : j∈I <;> simp [hh,hI]
        · simpa [u,hj.2] using hI j hj.1
      · intro h
        constructor
        · intro j hj
          by_cases hjk : j<k
          · have hh : x j∈{b j} ∩ t j := by simpa [u,hjk,hj] using h j (Or.inl hjk)
            exact hh.2
          · simpa [u,hjk] using h j (Or.inr ⟨hj,hjk⟩)
        · intro j hj
          have hh : x j∈{b j} ∩ (if j∈I then t j else univ) := by
            simpa only [u,if_pos hj] using h j (Or.inl hj)
          exact hh.1
    have hu : ∀ j, MeasurableSet (u j) := by
      intro j
      unfold u
      split_ifs <;> exact ((Set.toFinite _).measurableSet)
    have hd : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro j hp hq
      exact (Finset.mem_filter.mp hq).2 (Finset.mem_range.mp hp)
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (.pi I.countable_toSet fun j _ => ht j),
      hbox,streamLaw,Measure.infinitePi_pi _ (fun j _ => hu j),Finset.prod_union hd]
    have hP : (∏ j ∈ P, fairBit (u j))=
        w*(∏ j ∈ I.filter (fun j => j<k), (Measure.dirac (b j)) (t j)) := by
      have h1 : (∏ j ∈ P, fairBit (u j))=
        ∏ j ∈ P, (1/2:ℝ≥0∞)*(Measure.dirac (b j)) (if j∈I then t j else univ) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : j<k := Finset.mem_range.mp hj
        rw [show u j={b j} ∩ (if j∈I then t j else univ) by simp [u,hj']]
        exact fairBit_singleton_inter _ (by split_ifs <;> simp)
      rw [h1,Finset.prod_mul_distrib]
      have h2 : (∏ j ∈ P, (1/2:ℝ≥0∞))=w := by simp [P,w,prefixWeight]
      rw [h2]
      congr 1
      have h3 : P.filter (fun j => j∈I)=I.filter (fun j => j<k) := by
        ext j
        simp [P,and_comm]
      rw [← h3,Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j∈I <;> simp [hj]
    have hQ : (∏ j∈Q, fairBit (u j))=∏ j∈Q, fairBit (t j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      simp [u,h]
    rw [hP,hQ,mul_assoc w,ENNReal.inv_mul_cancel_left hw0 hwT]
    have hR : (∏ j∈I, (prefixMarginal k b j) (t j))=
        ∏ j∈I, if j<k then (Measure.dirac (b j)) (t j) else fairBit (t j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j<k <;> simp [prefixMarginal,hj]
    rw [hR,Finset.prod_ite]
  have hg := congrArg (fun μ : Measure BitStream => w • μ) he
  change w • (w⁻¹ • streamLaw.restrict (prefixCylinder k b))=w • prefixLaw k b at hg
  rwa [smul_smul,ENNReal.mul_inv_cancel hw0 hwT,one_smul] at hg

theorem prefixCylinder_mass (k : ℕ) (b : BitStream) :
    streamLaw (prefixCylinder k b)=prefixWeight k := by
  have he := congrArg (fun μ : Measure BitStream => μ univ) (streamLaw_restrict_prefix k b)
  change streamLaw.restrict (prefixCylinder k b) univ=(prefixWeight k • prefixLaw k b) univ at he
  simpa only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using he

/-- Splicing two fixed-prefix laws gives the corresponding mixed
prefix law with an unchanged independent fair tail. -/
theorem splicePair_map_prefixLaw (k j : ℕ) (b c : BitStream) :
    ((prefixLaw k b).prod (prefixLaw k c)).map (splicePair j)=prefixLaw k (spliceBits b c j) := by
  unfold prefixLaw
  rw [splicePair_map_infinitePi]
  congr 1
  funext i
  by_cases hi : i<k <;> by_cases hj : i<j <;> simp [prefixMarginal,spliceBits,hi,hj]

#print axioms streamLaw_restrict_prefix
#print axioms prefixCylinder_mass
#print axioms splicePair_map_prefixLaw

end
end SparseBranching
