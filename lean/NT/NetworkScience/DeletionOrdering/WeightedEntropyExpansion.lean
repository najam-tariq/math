import NT.NetworkScience.DeletionOrdering.WeightedLogMass

open Finset
open scoped BigOperators Classical Nat Topology

namespace Newman
noncomputable section
namespace Match

open TableEntropy

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

lemma sum_directed_split (f : I×I→ℝ) (hs : ∀ i j,f (i,j)=f (j,i)) :
    (∑ z,f z)=(∑ i,f (i,i))+2*(∑ z : Upper I,f z.1) := by
  let U := (Finset.univ : Finset (I×I)).filter (fun z => z.1<z.2)
  let L := (Finset.univ : Finset (I×I)).filter (fun z => z.2<z.1)
  let D := (Finset.univ : Finset (I×I)).filter (fun z => z.1=z.2)
  have hDL : Disjoint D L := Finset.disjoint_left.mpr fun _ hd hl =>
    (Finset.mem_filter.mp hl).2.ne (Finset.mem_filter.mp hd).2.symm
  have hDU : Disjoint D U := Finset.disjoint_left.mpr fun _ hd hu =>
    (Finset.mem_filter.mp hu).2.ne (Finset.mem_filter.mp hd).2
  have hUL : Disjoint U L := Finset.disjoint_left.mpr fun _ hu hl =>
    lt_asymm (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hl).2
  have huni : D∪U∪L=Finset.univ := by
    ext z
    simp only [D,U,L,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    rcases lt_trichotomy z.1 z.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hd : (∑ z ∈ D, f z)=∑ i,f (i,i) := by
    let e : {z : I×I // z.1=z.2} ≃ I :=
      ⟨fun z => z.1.1,fun i => ⟨(i,i),rfl⟩,fun z =>
        Subtype.ext (Prod.ext rfl z.2),fun _ => rfl⟩
    rw [Finset.sum_subtype (p := fun z : I×I => z.1=z.2) D (fun _ => by simp [D]) f]
    exact Fintype.sum_equiv e _ _ (fun z => by change f (z.1.1,z.1.2)=f (z.1.1,z.1.1); rw [z.2])
  have hu : (∑ z ∈ U,f z)=∑ z : Upper I,f z.1 :=
    Finset.sum_subtype (p := fun z : I×I => z.1<z.2) U (by simp [U]) f
  have hl : (∑ z ∈ L,f z)=∑ z : Upper I,f z.1 := by
    rw [Finset.sum_subtype (p := fun z : I×I => z.2<z.1) L (by simp [L]) f]
    exact (Fintype.sum_equiv (upperLowerEquiv (I := I)) (fun z => f z.1)
      (fun z => f z.1) (fun z => hs z.1.1 z.1.2)).symm
  rw [← huni,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hDL,hUL⟩),
    Finset.sum_union hDU,hd,hu,hl]
  ring

lemma factorialMain_double (m : ℕ) :
    factorialMain (2*m)=2*((m:ℝ)*Real.log 2+factorialMain m) := by
  by_cases hm : m=0
  · simp [hm,factorialMain]
  · unfold factorialMain
    push_cast
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hm)]
    ring

def tableRemainder (M : I→I→ℕ) : ℝ :=
  2*(∑ i, factorialError (M i i/2)) + 2*(∑ z : Upper I, factorialError (M z.1.1 z.1.2))

lemma twice_log_denominator (M : I→I→ℕ) (hs : ∀ i j,M i j=M j i) (he : ∀ i,M i i%2=0) :
    2*Real.log ((diagNorm M*offFactor M:ℕ):ℝ) =
      (∑ z : I×I, factorialMain (M z.1 z.2))+tableRemainder M := by
  unfold diagNorm offFactor
  push_cast
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun i _ =>
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    Real.log_prod (fun i _ => mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [sum_directed_split (fun z => factorialMain (M z.1 z.2)) (fun i j => congrArg factorialMain (hs i j))]
  have hd (i : I) :
      Real.log ((2:ℝ)^(M i i/2)*((M i i/2)!:ℝ)) =
        factorialMain (M i i)/2+factorialError (M i i/2) := by
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),Real.log_pow]
    have hh : M i i=2*(M i i/2) := by have h := he i; omega
    have hmain := (congrArg factorialMain hh).trans (factorialMain_double (M i i/2))
    unfold factorialError
    linarith only [hmain]
  simp only [hd,tableRemainder,factorialError,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_sub_distrib]
  ring

lemma sum_table_card (color : A→I) (M : I→I→ℕ) (p : Full color M) :
    (∑ z : I×I, M z.1 z.2)=Fintype.card A := by
  obtain ⟨hr,_,_⟩ := feasible_table_constraints color M p
  rw [Fintype.sum_prod_type']
  simp only [← hr]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
  rw [Fintype.card_sigma] at h
  exact h

def normalizedIncidence (M : I→I→ℕ) (N : ℕ) (z : I×I) : ℝ :=
  (M z.1 z.2:ℝ)/(N:ℝ)

def rowLog (color : A→I) : ℝ := ∑ i, Real.log ((Fintype.card (Row color i))!:ℝ)

/-- The exact logarithmic mass is a table-independent term minus half
the system size times relative entropy, with a finite factorial
remainder. No asymptotic approximation is used in the identity. -/
theorem weighted_entropy_expansion (color : A→I) (E : I→I→ℝ) (M : I→I→ℕ)
    (he : ∀ i j, 0<E i j) (p : Full color M) (hN : 0<Fintype.card A) :
    2*Real.log (unnormalizedTableMass color E M) =
      2*rowLog color-factorialMain (Fintype.card A) -
        (Fintype.card A:ℝ)*relativeEntropy (normalizedIncidence M (Fintype.card A)) (fun z => E z.1 z.2) -
        tableRemainder M := by
  have hl := log_unnormalizedTableMass color E M he p
  obtain ⟨hrow,hs,hd⟩ := feasible_table_constraints color M p
  have hden := twice_log_denominator M hs hd
  have hsum := sum_table_card color M p
  have hKL := rescale_entropy (fun z : I×I => M z.1 z.2) (fun z => E z.1 z.2) _ hN
    (fun z => he _ _) hsum
  have hsumR : (∑ z : I×I,(M z.1 z.2:ℝ)) = (Fintype.card A:ℝ) := by exact_mod_cast hsum
  unfold factorialMain at hden ⊢
  rw [Finset.sum_sub_distrib,hsumR] at hden
  change _ = (∑ z : I×I,(M z.1 z.2:ℝ)*Real.log (M z.1 z.2:ℝ)) - _ + _ at hden
  unfold rowLog normalizedIncidence
  linarith only [hl,hden,hKL]

/-- The same logarithmic error control applies uniformly to every
feasible table at fixed population size, even if some counts vanish. -/
theorem tableRemainder_uniform (color : A→I) :
    ∃ C ≥ 0, ∀ M : I→I→ℕ, Full color M →
      |tableRemainder M| ≤ 2*((Fintype.card I:ℝ)+(Fintype.card (Upper I):ℝ))*
        (C+Real.log (2*((Fintype.card A:ℝ)+1))/2) := by
  obtain ⟨C,hC,hCbound⟩ := factorialError_uniform
  refine ⟨C,hC,fun M p =>?_⟩
  let B := C+Real.log (2*((Fintype.card A:ℝ)+1))/2
  have hN (i j : I) : M i j ≤ Fintype.card A := by
    rw [← p.2.counts i j]
    exact Finset.card_le_univ _
  have hdiag : |∑ i,factorialError (M i i/2)| ≤ (Fintype.card I:ℝ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he : ∀ i: I, |factorialError (M i i/2)| ≤ B :=
      fun i => hCbound _ _ ((Nat.div_le_self _ _).trans (hN i i))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => he i))
  have hoff : |∑ z : Upper I,factorialError (M z.1.1 z.1.2)| ≤ (Fintype.card (Upper I):ℝ)*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he : ∀ z : Upper I, |factorialError (M z.1.1 z.1.2)| ≤ B :=
      fun z => hCbound _ _ (hN _ _)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Upper I))) (fun z _ => he z))
  unfold tableRemainder
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  change _ ≤ 2*((Fintype.card I:ℝ)+(Fintype.card (Upper I):ℝ))*B
  linarith only [hdiag,hoff]

#print axioms weighted_entropy_expansion
#print axioms tableRemainder_uniform

end Match
end
end Newman
