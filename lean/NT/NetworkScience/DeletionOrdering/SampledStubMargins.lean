import NT.NetworkScience.DeletionOrdering.SampledDegreeLaw
import NT.NetworkScience.DeletionOrdering.MovingReferenceLimit

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

open Match

variable {A : Type*} [Fintype A]

def sampledRowEquiv (τ : A→Type3) (i : Type3) :
    Row (sampledStubColor τ) i ≃ {a : A // τ a=i} × Fin (degree i) where
  toFun x := ⟨⟨x.1.1,x.2⟩,Fin.cast (congrArg degree x.2) x.1.2⟩
  invFun y := ⟨⟨y.1.1,Fin.cast (congrArg degree y.1.2).symm y.2⟩,y.1.2⟩
  left_inv := by
    rintro ⟨⟨a,j⟩,ha⟩
    apply Subtype.ext
    change (⟨a,Fin.cast (congrArg degree ha).symm (Fin.cast (congrArg degree ha) j)⟩ :
      SampledStubs τ)=⟨a,j⟩
    rw [Fin.cast_cast]
    rfl
  right_inv := by
    rintro ⟨a,j⟩
    change (a,Fin.cast (congrArg degree a.2) (Fin.cast (congrArg degree a.2).symm j))=(a,j)
    rw [Fin.cast_cast]
    rfl

theorem sampledRow_card (τ : A→Type3) (i : Type3) :
    Fintype.card (Row (sampledStubColor τ) i)=sampledClassCount τ i*degree i := by
  rw [Fintype.card_congr (sampledRowEquiv τ i),Fintype.card_prod,Fintype.card_fin,
    sampledClassCount,← Fintype.card_subtype]

lemma sampledStub_card_by_rows (τ : A→Type3) :
    Fintype.card (SampledStubs τ)=∑ i,sampledClassCount τ i*degree i := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (sampledStubColor τ))
  simpa only [Fintype.card_sigma,sampledRow_card] using h.symm

lemma sampledStub_card_ge (τ : A→Type3) :
    Fintype.card A≤Fintype.card (SampledStubs τ) := by
  rw [sampledStub_card,← Finset.card_univ (α := A)]
  calc
    _ = ∑ _a : A,(1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a _ => Nat.succ_le_succ (Nat.zero_le (excess (τ a)))

def sampledStubFraction (τ : A→Type3) (i : Type3) : ℝ :=
  (Fintype.card (Row (sampledStubColor τ) i):ℝ)/(Fintype.card (SampledStubs τ):ℝ)

def stubMeanDegree (τ : A→Type3) : ℝ := ∑ i,(degree i:ℝ)*sampledClassFraction τ i

def limitingMeanDegree : ℝ := ∑ i,(degree i:ℝ)*vertex i

lemma degree_sum : ∑ i : Type3,degree i=9 := by decide

lemma limitingMeanDegree_exact : limitingMeanDegree=150/89 := by
  norm_num [limitingMeanDegree,Fin.sum_univ_three,degree,excess,vertex,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma limiting_margin_identity (i : Type3) :
    limitingMeanDegree*marginal i=(degree i:ℝ)*vertex i := by
  rw [limitingMeanDegree_exact]
  fin_cases i <;> norm_num [marginal,degree,excess,vertex]

lemma marginal_le_one (i : Type3) : marginal i≤1 := by fin_cases i <;> norm_num [marginal]

lemma stubMeanDegree_ratio (τ : A→Type3) :
    stubMeanDegree τ=(Fintype.card (SampledStubs τ):ℝ)/(Fintype.card A:ℝ) := by
  unfold stubMeanDegree sampledClassFraction
  rw [sampledStub_card_by_rows,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  ring

lemma sampledStubFraction_eq (τ : A→Type3) (hA : 0<Fintype.card A) (i : Type3) :
    sampledStubFraction τ i=(degree i:ℝ)*sampledClassFraction τ i/stubMeanDegree τ := by
  have hA' : (Fintype.card A:ℝ)≠0 := Nat.cast_ne_zero.mpr hA.ne'
  unfold sampledStubFraction sampledClassFraction
  rw [sampledRow_card,stubMeanDegree_ratio,Nat.cast_mul,← mul_div_assoc,mul_comm (degree i:ℝ),
    div_div_div_cancel_right₀ hA']

/-- Small errors in all three vertex fractions imply small errors of
the true stub fractions, including the random denominator. -/
theorem sampledStubFraction_near (τ : A→Type3) (hA : 0<Fintype.card A)
    {δ : ℝ} (hδ : 0<δ) (hNear : ∀ i,|sampledClassFraction τ i-vertex i|<δ) (i : Type3) :
    |sampledStubFraction τ i-marginal i|<14*δ := by
  let S := stubMeanDegree τ
  have hS : 1≤S := by
    change 1≤ stubMeanDegree τ
    rw [stubMeanDegree_ratio,le_div_iff₀ (Nat.cast_pos.mpr hA),one_mul]
    exact_mod_cast sampledStub_card_ge τ
  have hS' : 0<S := zero_lt_one.trans_le hS
  have hSerr : |S-limitingMeanDegree|≤9*δ := by
    unfold S stubMeanDegree limitingMeanDegree
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset Type3))
      (fun j _ => mul_le_mul_of_nonneg_left (hNear j).le (Nat.cast_nonneg (degree j)))
    rw [← Finset.sum_mul,← Nat.cast_sum,degree_sum,Nat.cast_ofNat] at h
    exact h
  have hExplain :
      (degree i:ℝ)*sampledClassFraction τ i-S*marginal i =
        (degree i:ℝ)*(sampledClassFraction τ i-vertex i)-marginal i*(S-limitingMeanDegree) := by
    rw [mul_sub,mul_sub,← limiting_margin_identity]
    ring
  have hOne : |(degree i:ℝ)*(sampledClassFraction τ i-vertex i)|<5*δ := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hdeg : (degree i:ℝ)≤5 := by
      exact_mod_cast (show degree i≤5 by fin_cases i <;> decide)
    have hpos : 0<(degree i:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
    nlinarith only [mul_lt_mul_of_pos_left (hNear i) hpos,
      mul_le_mul_of_nonneg_right hdeg hδ.le]
  have hTwo : |marginal i*(S-limitingMeanDegree)|≤9*δ := by
    rw [abs_mul,abs_of_nonneg (marginal_pos i).le]
    exact (mul_le_mul_of_nonneg_right (marginal_le_one i) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hSerr)
  rw [sampledStubFraction_eq τ hA,div_sub' hS'.ne',hExplain,abs_div,abs_of_nonneg hS'.le,div_lt_iff₀ hS']
  have hsum := abs_sub_le ((degree i:ℝ)*(sampledClassFraction τ i-vertex i)) 0
    (marginal i*(S-limitingMeanDegree))
  simp only [sub_zero,zero_sub,abs_neg] at hsum
  nlinarith only [hsum,hOne,hTwo,mul_le_mul_of_nonneg_left hS (show 0≤14*δ by positivity)]

/-- A bad sampled row entails a bad sampled vertex class. The estimate
is for the original independent random degree assignments. -/
theorem sampledStubMargins_deviation (hA : 0<Fintype.card A) {ε : ℝ} (hε : 0<ε) :
    degreeSampleMean (fun τ : A→Type3 => if ε≤‖sampledStubFraction τ-marginal‖ then 1 else 0) ≤
      (∑ i,vertex i*(1-vertex i))/((Fintype.card A:ℝ)*(ε/14)^2) := by
  let δ := ε/14
  have hδ : 0<δ := by dsimp [δ]; positivity
  let g (i : Type3) (τ : A→Type3) : ℝ := if δ≤|sampledClassFraction τ i-vertex i| then 1 else 0
  have h (τ : A→Type3) :
      (if ε≤‖sampledStubFraction τ-marginal‖ then (1:ℝ) else 0)≤∑ i,g i τ := by
    have hnon (i : Type3) : 0≤g i τ := by dsimp [g]; split_ifs <;> norm_num
    by_cases hh : ε≤‖sampledStubFraction τ-marginal‖
    · have hw : ∃ i,δ≤|sampledClassFraction τ i-vertex i| := by
        by_contra! hNear
        apply (not_lt_of_ge hh)
        apply (pi_norm_lt_iff hε).mpr
        intro i
        simpa only [Real.norm_eq_abs,Pi.sub_apply,δ,show (14:ℝ)*(ε/14)=ε by ring] using
          sampledStubFraction_near τ hA hδ hNear i
      obtain ⟨i,hi⟩ := hw
      simpa only [if_pos hh,g,if_pos hi] using
        (Finset.single_le_sum (f := fun i => g i τ) (fun j _ => hnon j) (Finset.mem_univ i))
    · simpa only [if_neg hh] using Finset.sum_nonneg (fun i _ => hnon i)
  have hcomp : degreeSampleMean (fun τ : A→Type3 =>
      if ε≤‖sampledStubFraction τ-marginal‖ then 1 else 0)≤∑ i,degreeSampleMean (g i) := by
    unfold degreeSampleMean
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro τ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h τ) (degreeSampleWeight_nonneg τ)
  calc
    _ ≤ _ := hcomp
    _ ≤ ∑ i,vertex i*(1-vertex i)/((Fintype.card A:ℝ)*δ^2) := Finset.sum_le_sum fun i _ =>
      sampledClassFraction_deviation hA i hδ
    _ = _ := Finset.sum_div _ _ _ |>.symm

#print axioms sampledStubFraction_near
#print axioms sampledStubMargins_deviation

end Pairing
end
end Newman
