import NT.QuantumInformation.BellInjection.HaarMonomials

open MeasureTheory Finset Matrix
open scoped Classical BigOperators Matrix
namespace FastScramblers
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

lemma mixCoefficient_star : star mixCoefficient=mixCoefficient := by
  simp [mixCoefficient,Complex.star_def]

lemma mixCoefficient_fourth : mixCoefficient^4=(1/4:ℂ) := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,mixCoefficient_square]
  norm_num

lemma fourth_pairMix_sum (i j : X) (h : i≠j) (ξ : ComplexUnitSphere X) :
    fourthMonomial i i i i (sphereEquiv (asRealIsometry X (pairMix i j h)) ξ) =
      (1/4:ℂ) * ∑ a ∈ ({i,j}:Finset X),∑ b ∈ ({i,j}:Finset X),
        ∑ c ∈ ({i,j}:Finset X),∑ e ∈ ({i,j}:Finset X),fourthMonomial a b c e ξ := by
  have he : sphereCoordinates X (sphereEquiv (asRealIsometry X (pairMix i j h)) ξ) i =
        mixCoefficient*(sphereCoordinates X ξ i+sphereCoordinates X ξ j) := by
    change pairMix i j h ξ.1 i=_
    rw [pairMix_coord,mixCoordinates_i]
    rfl
  let a := sphereCoordinates X ξ i
  let b := sphereCoordinates X ξ j
  simp only [fourthMonomial,he,StarMul.star_mul,star_add,mixCoefficient_star]
  have hm :
      mixCoefficient*(a+b)*((star a+star b)*mixCoefficient)*
          (mixCoefficient*(a+b)*((star a+star b)*mixCoefficient)) =
        mixCoefficient^4*((a+b)*(star a+star b)*((a+b)*(star a+star b))) := by ring
  change _=_
  rw [show (sphereCoordinates X ξ i)=a from rfl,show (sphereCoordinates X ξ j)=b from rfl,
    hm,mixCoefficient_fourth]
  simp [Finset.sum_insert,h] <;> ring

lemma haarFourth_integral_four_sums (S : Finset X) :
    (∫ ξ,∑ a ∈ S,∑ b ∈ S,∑ c ∈ S,∑ e ∈ S,fourthMonomial a b c e ξ
      ∂complexHaarInput X) =
      ∑ a ∈ S,∑ b ∈ S,∑ c ∈ S,∑ e ∈ S,haarFourth a b c e := by
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ =>
    integrable_finset_sum _ (fun c _ => integrable_finset_sum _ (fun e _ =>
      fourthMonomial_integrable a b c e))))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun c _ =>
    integrable_finset_sum _ (fun e _ => fourthMonomial_integrable a b c e)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finset_sum _ (fun c _ => integrable_finset_sum _ (fun e _ =>
    fourthMonomial_integrable a b c e))]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_finset_sum _ (fun e _ => fourthMonomial_integrable a b c e)]
  rfl

/-- Rotation by 45 degrees makes the fourth moment of a coordinate
twice the mixed moment of two distinct coordinates. -/
theorem haarPair_of_ne {i j : X} (h : i≠j) :
    haarPair i j=haarPair i i/2 := by
  have he := haar_integral_invariant (pairMix i j h) (fourthMonomial i i i i)
  simp_rw [fourth_pairMix_sum i j h] at he
  have hv : (1/4:ℂ)*(∑ a ∈ ({i,j}:Finset X),∑ b ∈ ({i,j}:Finset X),
      ∑ c ∈ ({i,j}:Finset X),∑ e ∈ ({i,j}:Finset X),haarFourth a b c e)=haarPair i i := by
    rw [← haarFourth_integral_four_sums]
    exact (integral_const_mul (1/4:ℂ) (fun ξ =>
      ∑ a ∈ ({i,j}:Finset X),∑ b ∈ ({i,j}:Finset X),∑ c ∈ ({i,j}:Finset X),
        ∑ e ∈ ({i,j}:Finset X),fourthMonomial a b c e ξ)).symm.trans he
  have hd := haarPair_diagonal_eq j i
  have hs := haarPair_comm j i
  simp only [Finset.sum_insert,Finset.mem_singleton,h,not_false_eq_true,Finset.sum_singleton,
    haarFourth_classify,Ne.symm h,and_true,true_and,and_self,if_true,if_false,hd,hs] at hv
  linear_combination hv

lemma sphereCoordinates_mass (ξ : ComplexUnitSphere X) :
    (∑ i : X, sphereCoordinates X ξ i*star (sphereCoordinates X ξ i))=1 := by
  let a := sphereCoordinates X ξ
  have h := coordinate_inner_eq a a
  rw [inner_self_eq_norm_sq_to_K] at h
  change (euclideanSize a:ℂ)^2=∑ i,star (a i)*a i at h
  rw [show euclideanSize a=1 from sphereCoordinates_size X ξ,Complex.ofReal_one,one_pow] at h
  calc
    _ = ∑ i,star (a i)*a i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = _ := h.symm

lemma haarPair_sum_all : (∑ i : X,∑ j : X,haarPair i j)=1 := by
  unfold haarPair haarFourth
  calc
    _ = ∫ ξ,∑ i : X,∑ j : X,fourthMonomial i i j j ξ ∂complexHaarInput X := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
        (fun j _ => fourthMonomial_integrable i i j j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => fourthMonomial_integrable i i j j)]
    _ = ∫ _ : ComplexUnitSphere X,(1:ℂ) ∂complexHaarInput X := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        let f : X → ℂ := fun i => sphereCoordinates X ξ i * star (sphereCoordinates X ξ i)
        change (∑ i : X,∑ j : X,f i*f j)=1
        rw [← Finset.sum_mul_sum,show (∑ i : X,f i)=1 from sphereCoordinates_mass ξ,one_mul]
    _ = _ := by simp

def haarDenominator (X : Type*) [Fintype X] : ℂ :=
  (Fintype.card X:ℂ)*((Fintype.card X+1:ℕ):ℂ)

lemma haarDenominator_ne_zero : haarDenominator X≠0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- The diagonal fourth moment is 2/(D(D+1)), including D=1. -/
theorem haarPair_diagonal (i : X) : haarPair i i=2/haarDenominator X := by
  let D := Fintype.card X
  let a := haarPair i i
  have hD : 1≤D := Fintype.card_pos
  have hrow (k : X) : (∑ j : X,haarPair k j)=a+((D-1:ℕ):ℂ)*(a/2) := by
    rw [← Finset.add_sum_erase Finset.univ (haarPair k) (Finset.mem_univ k),haarPair_diagonal_eq k i]
    have he : (∑ j∈Finset.univ.erase k,haarPair k j)=∑ _j∈Finset.univ.erase k,a/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [haarPair_of_ne (Ne.symm (Finset.mem_erase.mp hj).1),haarPair_diagonal_eq k i]
    rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ]
  have h := (haarPair_sum_all (X := X))
  simp_rw [hrow] at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  change (D:ℂ)*(a+((D-1:ℕ):ℂ)*(a/2))=1 at h
  rw [Nat.cast_sub hD,Nat.cast_one] at h
  apply (eq_div_iff (haarDenominator_ne_zero (X := X))).mpr
  change a*((D:ℂ)*((D+1:ℕ):ℂ))=2
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination 2*h

theorem haarPair_off_diagonal {i j : X} (h : i≠j) :
    haarPair i j=1/haarDenominator X := by
  rw [haarPair_of_ne h,haarPair_diagonal]
  field_simp [haarDenominator_ne_zero (X := X)]

/-- Exact Lebesgue-induced complex Haar fourth moment, in the same
matrix convention as the physical isometry and partial swap. -/
theorem complexHaar_twoCopyMoment :
    matrixMean (complexHaarInput X) (fun ξ =>
      tensorSquare (outer (sphereCoordinates X ξ) (sphereCoordinates X ξ))) =
        inputTwoCopyMoment X := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change haarFourth i j k l =
    (haarDenominator X)⁻¹*
      ((1 : Matrix (X×X) (X×X) ℂ) (i,k) (j,l)+copySwap X (i,k) (j,l))
  rw [haarFourth_classify]
  have h₁ : ((i,k):X×X)=(j,l) ↔ i=j ∧ k=l := by simp
  have h₂ : ((j,l):X×X)=((i,k):X×X).swap ↔ i=l ∧ k=j := by simp [Prod.swap,eq_comm,and_comm]
  simp only [Matrix.one_apply,copySwap,h₁,h₂]
  by_cases ha : i=j ∧ k=l
  · obtain ⟨rfl,rfl⟩ := ha
    by_cases hi : i=k
    · subst k
      norm_num [haarPair_diagonal,div_eq_mul_inv,mul_comm]
    · simp [hi,haarPair_off_diagonal hi,div_eq_mul_inv]
  · by_cases hb : i=l ∧ k=j
    · obtain ⟨rfl,rfl⟩ := hb
      have hi : i≠k := fun hh => ha ⟨hh,hh.symm⟩
      simp [hi,Ne.symm hi,haarPair_off_diagonal hi,div_eq_mul_inv]
    · simp [ha,hb]

/-- Unconditional expected-purity identity on the actual Haar
probability for any finite-dimensional injection map. -/
theorem complexHaar_expected_cut_purity {A B : Type*} [Fintype A] [Fintype B]
    (W : Matrix (A×B) X ℂ) :
    (∫ ξ,squareTrace (traceOutRight (outer (W *ᵥ sphereCoordinates X ξ)
      (W *ᵥ sphereCoordinates X ξ))) ∂complexHaarInput X) =
      ((Fintype.card X:ℂ)/(Fintype.card X+1:ℕ))*
        (squareTrace (traceOutRight (averageIsometryOutput W))+
          squareTrace (traceOutLeft (averageIsometryOutput W))) :=
  complexHaar_expected_cut_purity_of_moment X W complexHaar_twoCopyMoment

#print axioms haarPair_of_ne
#print axioms complexHaar_twoCopyMoment
#print axioms complexHaar_expected_cut_purity

end
end FastScramblers
