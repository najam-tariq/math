import NT.NetworkScience.DeletionOrdering.RetentionConcentration
import NT.NetworkScience.DeletionOrdering.Tables
import NT.NetworkScience.DeletionOrdering.IncidenceCardinality

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

variable {A : Type*} [Fintype A]

def degreeSampleWeight (τ : A→Type3) : ℝ := ∏ a, vertex (τ a)

def degreeSampleMean (f : (A→Type3)→ℝ) : ℝ :=
  ∑ τ, degreeSampleWeight τ*f τ

def classFlags (i : Type3) (τ : A→Type3) (a : A) : Bool := decide (τ a=i)

lemma degreeSampleWeight_nonneg (τ : A→Type3) : 0≤degreeSampleWeight τ :=
  Finset.prod_nonneg fun _ _ => (vertex_pos _).le

lemma degreeSampleWeight_sum : ∑ τ : A→Type3, degreeSampleWeight τ=1 := by
  simp_rw [degreeSampleWeight,← Fintype.prod_sum,vertex_sum,Finset.prod_const_one]

lemma degreeSampleMean_nonneg (f : (A→Type3)→ℝ) (hf : ∀ τ,0≤f τ) :
    0≤degreeSampleMean f :=
  Finset.sum_nonneg fun τ _ => mul_nonneg (degreeSampleWeight_nonneg τ) (hf τ)

lemma degreeSampleMean_mono {f g : (A→Type3)→ℝ} (h : ∀ τ,f τ≤g τ) :
    degreeSampleMean f≤degreeSampleMean g :=
  Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ) (degreeSampleWeight_nonneg τ)

lemma degreeSampleMean_const (c : ℝ) :
    degreeSampleMean (fun _ : A→Type3 => c)=c := by
  unfold degreeSampleMean
  rw [← Finset.sum_mul,degreeSampleWeight_sum,one_mul]

lemma degreeSampleMean_add (f g : (A→Type3)→ℝ) :
    degreeSampleMean (fun τ => f τ+g τ)=degreeSampleMean f+degreeSampleMean g := by
  simp only [degreeSampleMean,mul_add,Finset.sum_add_distrib]

lemma degreeClass_flag_factor (i : Type3) (b : Bool) :
    (∑ j : Type3, vertex j*(if decide (j=i)=b then 1 else 0)) =
      (if b then vertex i else 1-vertex i) := by
  have ht : (∑ j : Type3, vertex j*(if decide (j=i)=true then 1 else 0))=vertex i := by
    simp [mul_ite]
  have hs : (∑ j : Type3, vertex j*(if decide (j=i)=false then 1 else 0))+
      (∑ j : Type3, vertex j*(if decide (j=i)=true then 1 else 0))=1 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := vertex) ?_).trans vertex_sum
    intro j _
    by_cases h : j=i <;> simp [h]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    linarith
  · exact ht

lemma classFlags_fiber_weight (i : Type3) (χ : A→Bool) :
    (∑ τ ∈ Finset.univ.filter (fun τ : A→Type3 => classFlags i τ=χ),
      degreeSampleWeight τ)=Retention.weight (fun _ => vertex i) ∅ χ := by
  rw [Finset.sum_filter]
  have h (τ : A→Type3) :
      (if classFlags i τ=χ then degreeSampleWeight τ else 0) =
        ∏ a, vertex (τ a)*(if decide (τ a=i)=χ a then 1 else 0) := by
    by_cases he : classFlags i τ=χ
    · rw [if_pos he]
      have hh (a : A) : decide (τ a=i)=χ a := congrFun he a
      simp only [degreeSampleWeight, hh, if_true,mul_one]
    · rw [if_neg he]
      obtain ⟨a,ha⟩ : ∃ a, decide (τ a=i)≠χ a := by
        by_contra! hall
        exact he (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])).symm
  simp_rw [h]
  let g (a : A) (j : Type3) := vertex j*(if decide (j=i)=χ a then 1 else 0)
  change (∑ τ : A→Type3, ∏ a,g a (τ a))=_
  rw [← Fintype.prod_sum g]
  unfold Retention.weight
  apply Finset.prod_congr rfl
  intro a _
  simpa only [Retention.factor,Finset.notMem_empty,if_false] using degreeClass_flag_factor i (χ a)

/-- Under independent three-valued degree sampling, the indicator of
any one degree class is exactly the Bernoulli product law. -/
theorem degreeSampleMean_classFlags (i : Type3) (f : (A→Bool)→ℝ) :
    degreeSampleMean (fun τ => f (classFlags i τ))=Retention.average (fun _ => vertex i) ∅ f := by
  have h := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset (A→Type3))
    (Finset.univ : Finset (A→Bool)) (classFlags i) (fun τ => degreeSampleWeight τ*f (classFlags i τ))
  simp only [Finset.mem_univ,Finset.filter_true] at h
  unfold degreeSampleMean Retention.average
  rw [← h]
  apply Finset.sum_congr rfl
  intro χ _
  have he (τ : A→Type3) (hτ : τ∈Finset.univ.filter (fun τ : A→Type3 => classFlags i τ=χ)) :
      degreeSampleWeight τ*f (classFlags i τ)=degreeSampleWeight τ*f χ :=
    congrArg (fun ζ => degreeSampleWeight τ*f ζ) (Finset.mem_filter.mp hτ).2
  rw [Finset.sum_congr rfl he,← Finset.sum_mul,classFlags_fiber_weight]

def sampledClassCount (τ : A→Type3) (i : Type3) : ℕ :=
  (Finset.univ.filter fun a => τ a=i).card

def sampledClassFraction (τ : A→Type3) (i : Type3) : ℝ :=
  (sampledClassCount τ i:ℝ)/(Fintype.card A:ℝ)

lemma sampledClassCount_eq_bits (τ : A→Type3) (i : Type3) :
    (sampledClassCount τ i:ℝ)=∑ a, Retention.bit (classFlags i τ) a := by
  simp [sampledClassCount,Retention.bit,classFlags]

lemma vertex_le_one (i : Type3) : vertex i≤1 := by fin_cases i <;> norm_num [vertex]

/-- Quantitative concentration for any empirical initial degree class
under the actual product law of independent vertex degrees. -/
theorem sampledClassFraction_deviation (hA : 0<Fintype.card A) (i : Type3) {ε : ℝ} (hε : 0<ε) :
    degreeSampleMean (fun τ : A→Type3 => if ε≤|sampledClassFraction τ i-vertex i| then 1 else 0) ≤
      vertex i*(1-vertex i)/((Fintype.card A:ℝ)*ε^2) := by
  let n : ℝ := Fintype.card A
  have hn : 0<n := Nat.cast_pos.mpr hA
  have he (τ : A→Type3) :
      ε≤|sampledClassFraction τ i-vertex i| ↔
      ε*n≤|∑ a : A,(1:ℝ)*(Retention.bit (classFlags i τ) a-vertex i)| := by
    have hh : (∑ a : A, (1:ℝ)*(Retention.bit (classFlags i τ) a-vertex i)) =
        (sampledClassCount τ i:ℝ)-n*vertex i := by
      simp only [one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        sampledClassCount_eq_bits,n]
    unfold sampledClassFraction
    change ε≤|(sampledClassCount τ i:ℝ)/n-vertex i| ↔ _
    rw [hh,div_sub' hn.ne',abs_div,abs_of_nonneg hn.le,le_div_iff₀ hn]
  let f (χ : A→Bool) : ℝ := if ε*n≤|∑ a : A,(1:ℝ)*(Retention.bit χ a-vertex i)| then 1 else 0
  simp_rw [he]
  change degreeSampleMean (fun τ => f (classFlags i τ))≤_
  rw [degreeSampleMean_classFlags i f]
  have h := Retention.weighted_deviation_bound (fun _ : A => vertex i) (fun _ => (1:ℝ))
    (fun _ => (vertex_pos i).le) (fun _ => vertex_le_one i) (mul_pos hε hn)
  refine h.trans_eq ?_
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change n*(vertex i*(1-vertex i))/(ε*n)^2=vertex i*(1-vertex i)/(n*ε^2)
  field_simp

abbrev SampledStubs (τ : A→Type3) := Σ a : A, Fin (degree (τ a))

def sampledStubColor (τ : A→Type3) (a : SampledStubs τ) : Type3 := τ a.1

lemma sampledStub_card (τ : A→Type3) :
    Fintype.card (SampledStubs τ)=∑ a,degree (τ a) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

lemma degree_odd (i : Type3) : degree i%2=1 := by
  fin_cases i <;> decide

/-- Since the three degrees are odd, taking an even number of sampled
vertices ensures even total stub count for every sample, with no
conditioning or modification of the product measure. -/
theorem sampledStub_even (τ : A→Type3) (hA : Fintype.card A%2=0) :
    Fintype.card (SampledStubs τ)%2=0 := by
  rw [sampledStub_card,← Finset.card_univ (α := A)] at *
  suffices ∀ S : Finset A, (∑ a ∈ S,degree (τ a))%2=S.card%2 by rw [this,hA]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.add_mod,degree_odd,ih,Nat.add_comm (1:ℕ)]
    omega

#print axioms degreeSampleMean_classFlags
#print axioms sampledClassFraction_deviation
#print axioms sampledStub_even

end Pairing
end
end Newman
