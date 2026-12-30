import Witness.LanfordIntervalPolynomials

namespace FeigenbaumTangency

open Polynomial
open scoped Polynomial BigOperators

namespace LanfordPolyBox

private theorem singleton_sound (a : ℚ) : (ofRationals [a]).Encloses (C a) := by
  simpa [lanfordListPolynomial] using ofRationals_sound [a]

/-- Descending division by the linear input. Starting from
the known zero coefficient at index i+count, recursively
enclose the quotient at indices i through i+count-1. -/
def quotientFrom (p : LanfordPolyBox) : ℕ → ℕ → LanfordPolyBox
  | _, 0 => []
  | i, k+1 =>
    let tail := quotientFrom p (i+1) k
    (LanfordInterval.embed (2/5)).mul (p.getD (i+1) 0+(tail.getD 0 0).neg) :: tail

private theorem linear_quotient_coeff {P Q : ℚ[X]}
    (hPQ : lanfordCenteredInput*Q=P) (n : ℕ) :
    Q.coeff n=(2/5)*(P.coeff (n+1)-Q.coeff (n+1)) := by
  rw [←hPQ,lanfordCenteredInput,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
  ring

theorem quotientFrom_sound {p : LanfordPolyBox} {P Q : ℚ[X]} (hp : p.Encloses P)
    (hPQ : lanfordCenteredInput*Q=P) (i count : ℕ)
    (hTail : ∀ n ≥ i+count, Q.coeff n=0) :
    ∀ j, ((quotientFrom p i count).getD j 0).Encloses (Q.coeff (i+j)) := by
  induction count generalizing i with
  | zero =>
    intro j
    rw [quotientFrom,List.getD_nil,hTail _ (by omega)]
    exact LanfordInterval.zero_sound
  | succ k ih =>
    have hT : ∀ n ≥ i+1+k, Q.coeff n=0 := fun n hn => hTail n (by omega)
    intro j
    cases j with
    | zero =>
      change ((LanfordInterval.embed (2/5)).mul
        (p.getD (i+1) 0+((quotientFrom p (i+1) k).getD 0 0).neg)).Encloses (Q.coeff (i+0))
      rw [Nat.add_zero,linear_quotient_coeff hPQ]
      have hSub := LanfordInterval.add_sound (hp (i+1))
        (LanfordInterval.neg_sound (ih (i+1) hT 0))
      simpa only [Nat.add_zero,sub_eq_add_neg] using
        LanfordInterval.mul_sound (LanfordInterval.embed_sound (2/5)) hSub
    | succ j =>
      change ((quotientFrom p (i+1) k).getD j 0).Encloses (Q.coeff (i+(j+1)))
      rw [show i+(j+1)=i+1+j by omega]
      exact ih (i+1) hT j

def quotient (p : LanfordPolyBox) : LanfordPolyBox :=
  quotientFrom p 0 (p.length-1)

theorem quotient_sound {p : LanfordPolyBox} {P Q : ℚ[X]} (hp : p.Encloses P)
    (hPQ : lanfordCenteredInput*Q=P) :
    p.quotient.Encloses Q := by
  have hTail (n : ℕ) (hn : n ≥ 0+(p.length-1)) : Q.coeff n=0 := by
    by_cases hQ : Q=0
    · simp [hQ]
    · have hA : lanfordCenteredInput.natDegree=1 := by
        unfold lanfordCenteredInput
        rw [add_comm,←C_1,natDegree_linear (by norm_num : (5:ℚ)/2≠0)]
      have hA₀ : lanfordCenteredInput≠0 := by
        intro h
        rw [h,natDegree_zero] at hA
        contradiction
      have hP : P.natDegree=1+Q.natDegree := by
        rw [←hPQ,natDegree_mul hA₀ hQ,hA]
      have hP₀ : P≠0 := by rw [←hPQ]; exact mul_ne_zero hA₀ hQ
      have hlen : P.natDegree < p.length := by
        by_contra! hl
        exact (leadingCoeff_ne_zero.mpr hP₀) ((coeff_natDegree).symm.trans
          (coeff_zero_beyond hp hl))
      apply coeff_eq_zero_of_natDegree_lt
      omega
  intro n
  simpa only [quotient,zero_add] using quotientFrom_sound hp hPQ 0 (p.length-1) hTail n

def squaredCenterAt (x : LanfordPolyBox) : LanfordPolyBox :=
  let z := (x.add (ofRationals [-1])).scale (LanfordInterval.embed (2/5))
  (ofRationals [1]).add ((x.mul (comp lanfordCenterFactoredRat z)).neg)

theorem squaredCenterAt_sound {x : LanfordPolyBox} {X₀ : ℚ[X]} (hx : x.Encloses X₀) :
    (squaredCenterAt x).Encloses (lanfordCenterSquaredPolynomial.comp X₀) := by
  have hZ := scale_sound (LanfordInterval.embed_sound (2/5)) (add_sound hx (singleton_sound (-1)))
  have hH := comp_sound lanfordCenterFactoredRat hZ
  have h := add_sound (singleton_sound 1) (neg_sound (mul_sound hx hH))
  rw [lanfordCenterSquaredPolynomial,sub_comp,one_comp,mul_comp,X_comp,comp_assoc,
    mul_comp,C_comp,sub_comp,one_comp]
  simpa only [squaredCenterAt,X_comp,sub_eq_add_neg,C_1,C_neg] using h

def centerNumerator : LanfordPolyBox :=
  let a := lanfordCenterRatScale
  let x := ofRationals [1,5/2]
  let inner := squaredCenterAt (x.scale (LanfordInterval.embed (a*a)))
  let outer := squaredCenterAt (inner.mul inner)
  (ofRationals [1]).add (outer.scale (LanfordInterval.embed a⁻¹))

theorem centerNumerator_sound : centerNumerator.Encloses lanfordCenterReturnNumerator := by
  have hX : (ofRationals [1,5/2]).Encloses lanfordCenteredInput := by
    have h : lanfordListPolynomial [1,5/2] = lanfordCenteredInput := by
      simp only [lanfordListPolynomial,C_1,mul_zero,add_zero,lanfordCenteredInput]
      ring
    rw [←h]
    exact ofRationals_sound _
  let a := lanfordCenterRatScale
  have hI := squaredCenterAt_sound (scale_sound (LanfordInterval.embed_sound (a*a)) hX)
  have hC := squaredCenterAt_sound (mul_sound hI hI)
  have h := add_sound (singleton_sound 1) (scale_sound (LanfordInterval.embed_sound a⁻¹) hC)
  simpa only [centerNumerator,lanfordCenterReturnNumerator,C_1,a] using h

def centerDisplacement : LanfordPolyBox :=
  (centerNumerator.quotient).add (ofRationals lanfordCenterFactoredRat).neg

/-- First weighted coordinate and all nonconstant
coefficients, with rounding only outward. -/
def normUpper (d : LanfordPolyBox) : ℤ :=
  ((LanfordInterval.embed ((10000:ℚ)/3669)).mul (d.getD 0 0)).absUpper +
    (d.tail.map LanfordInterval.absUpper).sum

theorem centerDisplacement_sound (Q : ℚ[X]) (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    centerDisplacement.Encloses (Q-lanfordListPolynomial lanfordCenterFactoredRat) :=
  (sub_eq_add_neg Q (lanfordListPolynomial lanfordCenterFactoredRat)).symm ▸
    add_sound (quotient_sound centerNumerator_sound hQ) (neg_sound (ofRationals_sound _))

theorem tail_sum_eq (d : LanfordPolyBox) :
    (d.tail.map LanfordInterval.absUpper).sum =
      ∑ j∈Finset.range (d.length-1), (d.getD (j+1) 0).absUpper := by
  cases d with
  | nil => simp
  | cons a t =>
    simp only [List.tail_cons,List.length_cons,Nat.add_sub_cancel,List.getD_cons_succ]
    induction t with
    | nil => simp
    | cons b t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Finset.sum_range_succ']
      simp only [List.getD_cons_zero,List.getD_cons_succ,ih]
      apply add_comm

theorem center_norm_le_upper (Q : ℚ[X]) (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    (lanfordIntervalScale:ℚ)*lanfordCenterDisplacement Q ≤ (centerDisplacement.normUpper:ℚ) := by
  let p := centerDisplacement
  let d := Q-lanfordListPolynomial lanfordCenterFactoredRat
  have hD : p.Encloses d := centerDisplacement_sound Q hQ
  have hC := LanfordInterval.absUpper_sound
    (LanfordInterval.mul_sound (LanfordInterval.embed_sound ((10000:ℚ)/3669)) (hD 0))
  have hConst : |10*d.coeff 0/(3669/1000)|=|((10000:ℚ)/3669)*d.coeff 0| := by
    congr 1
    ring
  have hdeg : d.natDegree ≤ p.length-1 := by
    by_cases h0 : d=0
    · simp [h0]
    · have hlt : d.natDegree < p.length := by
        by_contra! h
        exact (leadingCoeff_ne_zero.mpr h0) ((coeff_natDegree).symm.trans
          (coeff_zero_beyond hD h))
      omega
  have hTailSum :
      (∑ j∈Finset.range d.natDegree, |d.coeff (j+1)|) ≤
        ∑ j∈Finset.range (p.length-1), |d.coeff (j+1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdeg) (fun _ _ _ => abs_nonneg _)
  have hs : ((lanfordIntervalScale:ℚ) * (∑ j∈Finset.range d.natDegree, |d.coeff (j+1)|)) ≤
      ((p.tail.map LanfordInterval.absUpper).sum:ℚ) := by
    rw [tail_sum_eq,Int.cast_sum]
    refine (mul_le_mul_of_nonneg_left hTailSum (by exact_mod_cast lanfordIntervalScale_pos.le)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => LanfordInterval.absUpper_sound (hD (j+1)))
  change (lanfordIntervalScale:ℚ) * (|10*d.coeff 0/(3669/1000)| +
    ∑ j∈Finset.range d.natDegree, |d.coeff (j+1)|) ≤ (p.normUpper:ℚ)
  rw [hConst,mul_add,normUpper,Int.cast_add]
  exact add_le_add hC hs

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
/-- Exact outward-rounded endpoint for the full degree-199
quotient. The arithmetic is reduced by the Lean kernel. -/
theorem center_norm_upper_checked : centerDisplacement.normUpper=58553493690 := by
  decide +kernel

theorem center_displacement_full_upper (Q : ℚ[X]) (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    lanfordCenterDisplacement Q ≤ (59:ℚ)/1000000 := by
  have h := center_norm_le_upper Q hQ
  rw [center_norm_upper_checked] at h
  norm_num [lanfordIntervalScale] at h
  linarith only [h]

#print axioms LanfordPolyBox.quotient_sound
#print axioms LanfordPolyBox.center_norm_le_upper
#print axioms LanfordPolyBox.center_norm_upper_checked
#print axioms LanfordPolyBox.center_displacement_full_upper

end LanfordPolyBox
end FeigenbaumTangency
