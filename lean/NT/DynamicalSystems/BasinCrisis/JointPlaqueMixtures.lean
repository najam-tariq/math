import NT.DynamicalSystems.BasinCrisis.PlaqueAverages

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

/-- Product of the graph marginal of a joint law with fixed
horizontal length. It is linear in the joint law. -/
def plaqueProduct {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) (μ : Measure (P×I)) : Measure (P×I) :=
  (μ.map Prod.fst).prod dx

theorem plaqueProduct_sum {P I J : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (μ : J→Measure (P×I)) :
    plaqueProduct dx (Measure.sum μ) = Measure.sum (fun j => plaqueProduct dx (μ j)) := by
  unfold plaqueProduct
  rw [Measure.map_sum measurable_fst.aemeasurable,Measure.prod_sum_left]

theorem plaqueProduct_smul {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (d : ℝ≥0∞) (μ : Measure (P×I)) :
    plaqueProduct dx (d • μ)=d • plaqueProduct dx μ := by
  unfold plaqueProduct
  rw [Measure.map_smul,Measure.prod_smul_left]

theorem plaqueProduct_finset_sum {P I J : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (S : Finset J) (μ : J→Measure (P×I)) :
    plaqueProduct dx (∑ j ∈ S, μ j)=∑ j ∈ S, plaqueProduct dx (μ j) := by
  rw [←Measure.sum_coe_finset S μ,plaqueProduct_sum]
  exact Measure.sum_coe_finset S (fun j => plaqueProduct dx (μ j))

private theorem measure_smul_le_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞)
    {μ ν : Measure X} (h : μ≤ν) : c • μ≤c • ν :=
  Measure.le_iff.mpr fun U hU => by
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (Measure.le_iff.mp h U hU) c

theorem plaqueProduct_sum_comparison {P I J : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (c C : ℝ≥0∞) (μ : J→Measure (P×I)) (w : J→ℝ≥0∞)
    (h : ∀ j, c • plaqueProduct dx (μ j)≤μ j ∧ μ j≤C • plaqueProduct dx (μ j)) :
    let ν := Measure.sum (fun j => w j • μ j)
    c • plaqueProduct dx ν≤ν ∧ ν≤C • plaqueProduct dx ν := by
  dsimp only
  have hEq (d : ℝ≥0∞) :
      d • plaqueProduct dx (Measure.sum (fun j => w j • μ j)) =
        Measure.sum (fun j => w j • d • plaqueProduct dx (μ j)) := by
    ext S hS
    simp only [plaqueProduct_sum,plaqueProduct_smul,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hS]
    rw [←ENNReal.tsum_mul_left]
    exact tsum_congr fun j => mul_left_comm d (w j) _
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact Measure.le_iff.mpr fun S hS => by
      simp only [Measure.sum_apply _ hS]
      exact ENNReal.tsum_le_tsum fun j => Measure.le_iff.mp
        (measure_smul_le_smul (w j) (h j).1) S hS
  · rw [hEq]
    exact Measure.le_iff.mpr fun S hS => by
      simp only [Measure.sum_apply _ hS]
      exact ENNReal.tsum_le_tsum fun j => Measure.le_iff.mp
        (measure_smul_le_smul (w j) (h j).2) S hS

theorem plaqueAverage_density_comparison {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : Measure I) [SFinite dx] (c C : ℝ≥0∞) (μ : ℕ→ProbabilityMeasure (P×I))
    (h : ∀ j, c • plaqueProduct dx (μ j)≤(μ j : Measure (P×I)) ∧ (μ j : Measure (P×I))≤C • plaqueProduct dx (μ j))
    (n : ℕ) :
    c • plaqueProduct dx (plaqueAverage μ n)≤(plaqueAverage μ n : Measure (P×I)) ∧
    (plaqueAverage μ n : Measure (P×I))≤C • plaqueProduct dx (plaqueAverage μ n) := by
  let d : ℝ≥0∞ := (↑(n+1):ℝ≥0∞)⁻¹
  have H (b : ℝ≥0∞) : b • plaqueProduct dx (plaqueAverage μ n) =
      d • ∑ j ∈ Finset.range (n+1), b • plaqueProduct dx (μ j : Measure (P×I)) := by
    change b • plaqueProduct dx (d • ∑ j ∈ Finset.range (n+1), (μ j : Measure (P×I)))=_
    rw [plaqueProduct_smul,plaqueProduct_finset_sum,smul_smul,mul_comm b d,←smul_smul,Finset.smul_sum]
  constructor
  · rw [H]
    exact measure_smul_le_smul d (Finset.sum_le_sum fun j _ => (h j).1)
  · rw [H]
    exact measure_smul_le_smul d (Finset.sum_le_sum fun j _ => (h j).2)

/-- A single graph with its normalized horizontal probability as
a probability on the joint space of graphs and parameters. -/
def graphWithLaw {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (p : P) (ν : ProbabilityMeasure I) : ProbabilityMeasure (P×I) :=
  ν.map (f:=Prod.mk p) (measurable_const.prodMk measurable_id).aemeasurable

theorem graphWithLaw_product {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx : ProbabilityMeasure I) (p : P) (ν : ProbabilityMeasure I) :
    plaqueProduct (dx : Measure I) (graphWithLaw p ν : Measure (P×I))=(graphWithLaw p dx : Measure (P×I)) := by
  change (((ν : Measure I).map (Prod.mk p)).map Prod.fst).prod (dx : Measure I)=
    (dx : Measure I).map (Prod.mk p)
  rw [←Measure.dirac_prod,Measure.map_fst_prod,measure_univ,one_smul,Measure.dirac_prod]

theorem graphWithLaw_comparison {P I : Type*} [MeasurableSpace P] [MeasurableSpace I]
    (dx ν : ProbabilityMeasure I) (p : P) (c C : ℝ≥0∞)
    (h₁ : c • (dx : Measure I)≤(ν : Measure I)) (h₂ : (ν : Measure I)≤C • (dx : Measure I)) :
    c • plaqueProduct (dx : Measure I) (graphWithLaw p ν)≤(graphWithLaw p ν : Measure (P×I)) ∧
    (graphWithLaw p ν : Measure (P×I))≤C • plaqueProduct (dx : Measure I) (graphWithLaw p ν) := by
  rw [graphWithLaw_product dx]
  change c • (dx : Measure I).map (Prod.mk p)≤(ν : Measure I).map (Prod.mk p) ∧
    (ν : Measure I).map (Prod.mk p)≤C • (dx : Measure I).map (Prod.mk p)
  rw [←Measure.map_smul,←Measure.map_smul]
  exact ⟨Measure.map_mono h₁ (measurable_const.prodMk measurable_id),
    Measure.map_mono h₂ (measurable_const.prodMk measurable_id)⟩

/-- Bounded continuous tests see a discarded end piece only
through its total mass. This lemma transfers the exact
disjoint cut identity to a filled joint probability. -/
theorem fill_joint_mixture {P I J X : Type*} [MeasurableSpace P] [MeasurableSpace I]
    [MeasurableSpace X] [Countable J]
    (eval : P×I→X) (hEval : Measurable eval) (dx : ProbabilityMeasure I)
    (Γ : J→P) (μ : J→ProbabilityMeasure I) (w : J→ℝ≥0∞)
    (backup : P) (σ : ProbabilityMeasure X) (r : Measure X)
    (c C : ℝ≥0∞) (hc : c≤1) (hC : 1≤C)
    (hDens : ∀ j, c • (dx : Measure I)≤(μ j : Measure I) ∧ (μ j : Measure I)≤C • (dx : Measure I))
    (hσ : (σ : Measure X)=Measure.sum (fun j =>
      w j • ((graphWithLaw (Γ j) (μ j) : Measure (P×I)).map eval))+r) :
    ∃ ζ : ProbabilityMeasure (P×I),
      (ζ : Measure (P×I))=Measure.sum (fun j => w j • (graphWithLaw (Γ j) (μ j) : Measure (P×I)))+
        r univ • (graphWithLaw backup dx : Measure (P×I)) ∧
      c • plaqueProduct (dx : Measure I) ζ≤(ζ : Measure (P×I)) ∧
      (ζ : Measure (P×I))≤C • plaqueProduct (dx : Measure I) ζ ∧
      (ζ : Measure (P×I)).map eval=Measure.sum (fun j =>
        w j • ((graphWithLaw (Γ j) (μ j) : Measure (P×I)).map eval))+
        r univ • ((graphWithLaw backup dx : Measure (P×I)).map eval) := by
  let ρ : J→Measure (P×I) := fun j => graphWithLaw (Γ j) (μ j)
  let b : Measure (P×I) := graphWithLaw backup dx
  let v := Measure.sum (fun j => w j • ρ j)
  let τ := v+r univ • b
  have hv : v.map eval = Measure.sum (fun j => w j • (ρ j).map eval) := by
    unfold v
    rw [Measure.map_sum hEval.aemeasurable]
    simp only [Measure.map_smul]
  have ht : τ.map eval=v.map eval + r univ • b.map eval := by
    unfold τ
    rw [Measure.map_add _ _ hEval,Measure.map_smul]
  have hvMass : v univ+r univ=1 := by
    have H := congrArg (fun (q : Measure X) => q univ) hσ
    change (σ : Measure X) univ=(Measure.sum (fun j => w j • (ρ j).map eval)+r) univ at H
    rw [←hv,Measure.add_apply,Measure.map_apply hEval MeasurableSet.univ,preimage_univ,measure_univ] at H
    exact H.symm
  haveI : IsFiniteMeasure v := ⟨(lt_of_le_of_lt (by
    simpa only [hvMass] using (le_self_add (a:=v univ) (b:=r univ))) (by simp : (1:ℝ≥0∞)<∞))⟩
  haveI : IsFiniteMeasure (r univ • b) := ⟨by
    rw [Measure.smul_apply,show b univ=1 by exact measure_univ,smul_eq_mul,mul_one]
    exact lt_of_le_of_lt (by simpa only [hvMass,add_comm (r univ)] using
      (le_self_add (a:=r univ) (b:=v univ))) (by simp)⟩
  let ζ : ProbabilityMeasure (P×I) := ⟨τ,⟨by
    unfold τ
    rw [Measure.add_apply,Measure.smul_apply,show b univ=1 by exact measure_univ,smul_eq_mul,mul_one,hvMass]⟩⟩
  have h₂ : c • plaqueProduct (dx : Measure I) v≤v ∧ v≤C • plaqueProduct (dx : Measure I) v :=
    plaqueProduct_sum_comparison (dx : Measure I) c C ρ w (fun j =>
      graphWithLaw_comparison dx (μ j) (Γ j) c C (hDens j).1 (hDens j).2)
  have hb : plaqueProduct (dx : Measure I) b=b := graphWithLaw_product dx backup dx
  have h₃ : c • plaqueProduct (dx : Measure I) (r univ • b)≤r univ • b ∧
      r univ • b≤C • plaqueProduct (dx : Measure I) (r univ • b) := by
    rw [plaqueProduct_smul,hb]
    constructor
    · rw [smul_smul,mul_comm c,←smul_smul]
      exact measure_smul_le_smul _
        (Measure.le_iff.mpr fun S hS => by rw [Measure.smul_apply,smul_eq_mul]; exact mul_le_of_le_one_left' hc)
    · rw [smul_smul,mul_comm C,←smul_smul]
      exact measure_smul_le_smul _
        (Measure.le_iff.mpr fun S hS => by rw [Measure.smul_apply,smul_eq_mul]; exact le_mul_of_one_le_left' hC)
  have h₄ : plaqueProduct (dx : Measure I) τ =
      plaqueProduct (dx : Measure I) v+plaqueProduct (dx : Measure I) (r univ • b) := by
    unfold plaqueProduct τ
    rw [Measure.map_add _ _ measurable_fst,Measure.add_prod]
  refine ⟨ζ,rfl,?_,?_,?_⟩
  · change c • plaqueProduct (dx : Measure I) τ≤v+r univ • b
    rw [h₄,smul_add]
    exact add_le_add h₂.1 h₃.1
  · change v+r univ • b≤C • plaqueProduct (dx : Measure I) τ
    rw [h₄,smul_add]
    exact add_le_add h₂.2 h₃.2
  · change τ.map eval=_
    rw [ht,hv]

#print axioms graphWithLaw_comparison
#print axioms plaqueAverage_density_comparison
#print axioms fill_joint_mixture

end
end BasinCrisis
