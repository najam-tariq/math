import Witness.LanfordResidualPrefix
import Witness.LanfordCoefficientEnclosure

namespace FeigenbaumTangency

open Polynomial
open scoped Polynomial BigOperators NNReal
noncomputable section

/-- Interpret an ascending list as an exact rational polynomial. -/
def lanfordListPolynomial : List ℚ → ℚ[X]
  | [] => 0
  | a::p => C a+X*lanfordListPolynomial p

@[simp] theorem lanfordListPolynomial_coeff (p : List ℚ) (n : ℕ) :
    (lanfordListPolynomial p).coeff n=p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [lanfordListPolynomial]
  | cons a p ih =>
    cases n with
    | zero => simp [lanfordListPolynomial,List.getD]
    | succ n => simp [lanfordListPolynomial,coeff_X_mul,ih,List.getD]

/-- Agreement of the first seven coefficients with a full
polynomial. No high-order coefficient is assumed zero. -/
def LanfordPrefixMatches (p : List ℚ) (P : ℚ[X]) : Prop :=
  ∀ n<lanfordPrefixLength, p.getD n 0=P.coeff n

theorem lanfordPrefix_list (p : List ℚ) : LanfordPrefixMatches p (lanfordListPolynomial p) :=
  fun n _ => (lanfordListPolynomial_coeff p n).symm

theorem lanfordPrefix_const (a : ℚ) : LanfordPrefixMatches [a] (C a) := by
  intro n hn
  cases n <;> simp [List.getD]

private theorem getD_mapped_range (f : ℕ → ℚ) {n : ℕ} (hn : n<lanfordPrefixLength) :
    ((List.range lanfordPrefixLength).map f).getD n 0 = f n := by
  have hh : n < ((List.range lanfordPrefixLength).map f).length := by simpa using hn
  rw [List.getD_eq_getElem _ _ hh,List.getElem_map,List.getElem_range]

theorem LanfordPrefixMatches.add {p q : List ℚ} {P Q : ℚ[X]}
    (hp : LanfordPrefixMatches p P) (hq : LanfordPrefixMatches q Q) :
    LanfordPrefixMatches (lanfordPrefixAdd p q) (P+Q) := by
  intro n hn
  rw [lanfordPrefixAdd,getD_mapped_range _ hn,hp _ hn,hq _ hn,coeff_add]

theorem LanfordPrefixMatches.scale {p : List ℚ} {P : ℚ[X]}
    (hp : LanfordPrefixMatches p P) (s : ℚ) :
    LanfordPrefixMatches (lanfordPrefixScale s p) (C s*P) := by
  intro n hn
  have h := List.getD_map (n:=n) p (0:ℚ) (s*·)
  simp only [mul_zero] at h
  rw [lanfordPrefixScale,h,hp _ hn,coeff_C_mul]

theorem LanfordPrefixMatches.mul {p q : List ℚ} {P Q : ℚ[X]}
    (hp : LanfordPrefixMatches p P) (hq : LanfordPrefixMatches q Q) :
    LanfordPrefixMatches (lanfordPrefixMul p q) (P*Q) := by
  intro n hn
  rw [lanfordPrefixMul,getD_mapped_range _ hn,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [hp _ (hi'.trans_lt hn),hq _ ((Nat.sub_le n i).trans_lt hn)]

theorem LanfordPrefixMatches.comp_list (p : List ℚ) {q : List ℚ} {Q : ℚ[X]}
    (hq : LanfordPrefixMatches q Q) :
    LanfordPrefixMatches (lanfordPrefixComp p q) ((lanfordListPolynomial p).comp Q) := by
  induction p with
  | nil => intro n hn; simp [lanfordPrefixComp,lanfordListPolynomial,List.getD]
  | cons a p ih =>
    change LanfordPrefixMatches (lanfordPrefixAdd [a] (lanfordPrefixMul q (lanfordPrefixComp p q)))
      ((C a+X*lanfordListPolynomial p).comp Q)
    simpa only [add_comp,C_comp,mul_comp,X_comp] using (lanfordPrefix_const a).add (hq.mul ih)

/-- The exact full center polynomial in the squared variable. -/
def lanfordCenterSquaredPolynomial : ℚ[X] :=
  1-X*(lanfordListPolynomial lanfordCenterFactoredRat).comp (C (2/5)*(X-1))

theorem LanfordPrefixMatches.squared_center {p : List ℚ} {P : ℚ[X]}
    (hp : LanfordPrefixMatches p P) :
    LanfordPrefixMatches (lanfordCenterSquaredPrefix p) (lanfordCenterSquaredPolynomial.comp P) := by
  have hZ := (hp.add (lanfordPrefix_const (-1))).scale (2/5)
  have hH := LanfordPrefixMatches.comp_list lanfordCenterFactoredRat hZ
  have h := (lanfordPrefix_const 1).add ((hp.mul hH).scale (-1))
  rw [lanfordCenterSquaredPolynomial,sub_comp,one_comp,mul_comp,X_comp,comp_assoc,
    mul_comp,C_comp,sub_comp,one_comp]
  simpa only [lanfordCenterSquaredPrefix,X_comp,sub_eq_add_neg,C_1,C_neg,neg_one_mul] using h

def lanfordCenterRatScale : ℚ := lanfordCenterFactoredRat.getD 0 0-1

def lanfordCenteredInput : ℚ[X] := 1+C (5/2)*X

def lanfordCenterReturnNumerator : ℚ[X] :=
  let a := lanfordCenterRatScale
  let inner := lanfordCenterSquaredPolynomial.comp (C (a*a)*lanfordCenteredInput)
  let outer := lanfordCenterSquaredPolynomial.comp (inner*inner)
  1+C a⁻¹*outer

theorem lanford_return_numerator_prefix_matches :
    LanfordPrefixMatches lanfordCenterReturnNumeratorPrefix lanfordCenterReturnNumerator := by
  have hX : LanfordPrefixMatches [1,5/2] lanfordCenteredInput := by
    have h : lanfordListPolynomial [1,5/2] = lanfordCenteredInput := by
      simp only [lanfordListPolynomial,C_1,mul_zero,add_zero,lanfordCenteredInput]
      ring
    rw [←h]
    exact lanfordPrefix_list _
  let a := lanfordCenterRatScale
  have hI := (hX.scale (a*a)).squared_center
  have hO := (hI.mul hI).squared_center
  simpa only [lanfordCenterReturnNumeratorPrefix,lanfordCenterReturnNumerator,
    lanfordCenterRatScale,C_1,a] using (lanfordPrefix_const 1).add (hO.scale a⁻¹)

/-- The ascending division used for the numerical certificate
agrees with the coefficients of any exact full quotient. -/
theorem LanfordPrefixMatches.linear_quotient {p : List ℚ} {Q : ℚ[X]}
    (hp : LanfordPrefixMatches p (lanfordCenteredInput*Q)) :
    ∀ n<lanfordPrefixLength, lanfordLinearQuotientCoeff p n=Q.coeff n := by
  intro n
  induction n with
  | zero =>
    intro hn
    rw [lanfordLinearQuotientCoeff,hp 0 hn]
    simp [lanfordCenteredInput]
  | succ n ih =>
    intro hn
    rw [lanfordLinearQuotientCoeff,hp _ hn,ih (Nat.lt_of_succ_lt hn)]
    simp only [lanfordCenteredInput,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
    ring

/-- This discrepancy applies to the exact full returned
polynomial, not only to the code evaluating its prefix. -/
theorem lanford_full_return_sixth_displacement (Q : ℚ[X])
    (hQ : lanfordCenteredInput*Q=lanfordCenterReturnNumerator) :
    (12:ℚ)/1000000 <
      (Q-lanfordListPolynomial lanfordCenterFactoredRat).coeff 6 ∧
    (Q-lanfordListPolynomial lanfordCenterFactoredRat).coeff 6 < (13:ℚ)/1000000 := by
  have h := lanford_return_numerator_prefix_matches
  rw [←hQ] at h
  have hh := h.linear_quotient 6 (by decide)
  simpa only [hh,coeff_sub,lanfordListPolynomial_coeff] using lanford_center_sixth_tail_displacement

/-- The full quotient exists, since the return fixes
the normalization at squared coordinate zero. -/
theorem exists_lanford_full_return_quotient :
    ∃ Q : ℚ[X], lanfordCenteredInput*Q=lanfordCenterReturnNumerator := by
  have h0 : lanfordCenterSquaredPolynomial.eval 0=1 := by
    simp [lanfordCenterSquaredPolynomial]
  have hval : (lanfordListPolynomial lanfordCenterFactoredRat).eval 0=lanfordCenterFactoredRat.getD 0 0 :=
    (coeff_zero_eq_eval_zero _).symm.trans (lanfordListPolynomial_coeff _ _)
  have h1 : lanfordCenterSquaredPolynomial.eval 1= -lanfordCenterRatScale := by
    simp only [lanfordCenterSquaredPolynomial,lanfordCenterRatScale,eval_sub,eval_one,eval_mul,
      eval_X,eval_comp,eval_C,sub_self,mul_zero,one_mul,hval]
    ring
  have hI : lanfordCenteredInput.eval (-(2:ℚ)/5)=0 := by
    norm_num [lanfordCenteredInput]
  have ha : lanfordCenterRatScale ≠ 0 := by decide +kernel
  have hz : IsRoot lanfordCenterReturnNumerator (-(2:ℚ)/5) := by
    change lanfordCenterReturnNumerator.eval (-(2:ℚ)/5)=0
    simp only [lanfordCenterReturnNumerator,eval_add,eval_one,eval_mul,eval_C,eval_comp,hI,
      mul_zero,h0,one_mul,h1,mul_neg,inv_mul_cancel₀ ha,add_neg_cancel]
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨C (2/5)*Q,?_⟩
  rw [←mul_assoc,hQ]
  congr 1
  simp only [lanfordCenteredInput]
  rw [add_mul,mul_right_comm,←C_mul]
  norm_num
  ring

/-- The exact coefficient norm of the Newton displacement:
the constant coefficient is expressed in the scaled first
coordinate, then the remaining coefficients are sign reversed
without changing their absolute values. -/
def lanfordCenterDisplacement (Q : ℚ[X]) : ℚ :=
  let d := Q-lanfordListPolynomial lanfordCenterFactoredRat
  |10*d.coeff 0/((3669:ℚ)/1000)| + ∑ j∈Finset.range d.natDegree, |d.coeff (j+1)|

/-- The exact norm for the full polynomial and printed
preconditioner exceeds the stated displacement bound. -/
theorem lanford_center_printed_displacement_fails :
    ∃ Q : ℚ[X], lanfordCenteredInput*Q=lanfordCenterReturnNumerator ∧
      (4:ℚ)/1000000 < lanfordCenterDisplacement Q := by
  obtain ⟨Q,hQ⟩ := exists_lanford_full_return_quotient
  let d := Q-lanfordListPolynomial lanfordCenterFactoredRat
  have h : (12:ℚ)/1000000 < d.coeff 6 := (lanford_full_return_sixth_displacement Q hQ).1
  have h₀ : 0 < d.coeff 6 := (by norm_num : (0:ℚ) < 12/1000000).trans h
  have hd : 6 ≤ d.natDegree := le_natDegree_of_ne_zero h₀.ne'
  have hsum := Finset.single_le_sum (s:=Finset.range d.natDegree) (f:=fun j => |d.coeff (j+1)|)
    (fun _ _ => abs_nonneg _) (show 5 ∈ Finset.range d.natDegree from Finset.mem_range.mpr (by omega))
  change |d.coeff 6| ≤ _ at hsum
  rw [abs_of_pos h₀] at hsum
  exact ⟨Q,hQ,(((by norm_num : (4:ℚ)/1000000 < 12/1000000).trans h).trans_le hsum).trans_le
    (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- The rational table used for the residual is exactly the
real coefficient center used by the geometric certificate. -/
theorem lanford_residual_center_matches_enclosure :
    (↑(lanfordCenterFactoredRat.getD 0 0) : ℝ)=lanfordCenterU/10 ∧
      ∀ n : ℕ, (↑(lanfordCenterFactoredRat.getD (n+1) 0) : ℝ)=lanfordCenterTail n := by
  constructor
  · norm_num [lanfordCenterFactoredRat,List.getD,lanfordCenterU]
  · intro n
    by_cases hn : n<9
    · interval_cases n <;> norm_num [lanfordCenterFactoredRat,List.getD,lanfordCenterTail]
    · have hh : 9≤n := Nat.le_of_not_gt hn
      have hl : lanfordCenterFactoredRat.length ≤ n+1 := by
        change 10 ≤ n+1
        omega
      rw [List.getD_eq_default _ _ hl,lanfordCenterTail_zero hh,Rat.cast_zero]

/-- The wider radius is sufficient for the contraction
argument if the separate 0.9 Lipschitz estimate is verified.
This certifies the numerical margin, not the actual infinite
dimensional Lipschitz estimate. -/
theorem lanford_fixed_point_of_repaired_displacement {X : Type*} [MetricSpace X]
    [CompleteSpace X] (f : X → X) (c : X)
    (hLip : LipschitzOnWith ((9:ℝ≥0)/10) f (Metric.closedBall c ((6:ℝ)/10000)))
    (hMove : dist (f c) c ≤ (59:ℝ)/1000000) :
    ∃ x∈Metric.closedBall c ((6:ℝ)/10000), f x=x := by
  let B := Metric.closedBall c ((6:ℝ)/10000)
  have hc : c∈B := Metric.mem_closedBall_self (by norm_num)
  have hMaps : Set.MapsTo f B B := by
    intro x hx
    have hr := Metric.mem_closedBall.mp hx
    have hD := (lipschitzOnWith_iff_dist_le_mul.mp hLip) x hx c hc
    change dist (f x) (f c) ≤ (9:ℝ)/10*dist x c at hD
    apply Metric.mem_closedBall.mpr
    have ht := dist_triangle (f x) (f c) c
    linarith only [hD,hMove,ht,hr]
  let g : B → B := hMaps.restrict f B B
  have hg : ContractingWith ((9:ℝ≥0)/10) g := ⟨by norm_num,hLip.mapsToRestrict hMaps⟩
  have hCB : IsClosed B := Metric.isClosed_closedBall
  letI : CompleteSpace B := hCB.completeSpace_coe
  letI : Nonempty B := ⟨⟨c,hc⟩⟩
  let x := ContractingWith.fixedPoint g hg
  have hx : g x=x := hg.fixedPoint_isFixedPt
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

#print axioms lanford_full_return_sixth_displacement
#print axioms exists_lanford_full_return_quotient
#print axioms lanford_center_printed_displacement_fails
#print axioms lanford_residual_center_matches_enclosure
#print axioms lanford_fixed_point_of_repaired_displacement

end
end FeigenbaumTangency
