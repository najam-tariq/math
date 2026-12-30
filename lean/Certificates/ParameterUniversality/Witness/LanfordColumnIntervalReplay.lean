import Witness.LanfordCenterColumnReplay
import Witness.LanfordIntervalFullReplay

namespace FeigenbaumTangency

open Polynomial
open scoped Polynomial BigOperators

namespace LanfordPolyBox

private theorem list_map_getD {n j : ℕ} (h : j<n) (f : ℕ→ℚ) :
    ((List.range n).map f).getD j 0=f j := by
  have hh : j<((List.range n).map f).length := by simpa using h
  rw [List.getD_eq_getElem _ _ hh,List.getElem_map,List.getElem_range]

/-- Exact finite derivative list, with no assumed
rounding relation between polynomial coefficients. -/
def rationalDerivList (p : List ℚ) : List ℚ :=
  (List.range (p.length-1)).map (fun n => ((n+1:ℕ):ℚ)*p.getD (n+1) 0)

theorem rationalDerivList_polynomial (p : List ℚ) :
    lanfordListPolynomial (rationalDerivList p) = (lanfordListPolynomial p).derivative := by
  ext n
  rw [lanfordListPolynomial_coeff,coeff_derivative,lanfordListPolynomial_coeff]
  by_cases hn : n<p.length-1
  · rw [rationalDerivList,list_map_getD hn,Nat.cast_add,Nat.cast_one,mul_comm]
  · have h₁ : (rationalDerivList p).length ≤ n := by
      simpa [rationalDerivList] using le_of_not_gt hn
    have h₂ : p.length≤n+1 := by omega
    rw [List.getD_eq_default _ _ h₁,List.getD_eq_default _ _ h₂,zero_mul]

private theorem listPolynomial_replicate_zero_append (n : ℕ) (p : List ℚ) :
    lanfordListPolynomial (List.replicate n 0 ++ p) = X^n*lanfordListPolynomial p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,lanfordListPolynomial,ih,C_0,zero_add,pow_succ']
    rw [mul_assoc]

def directionList (j : ℕ) : List ℚ :=
  List.replicate j 0 ++ [if j=0 then 1/10 else 1]

theorem directionList_polynomial (j : ℕ) :
    lanfordListPolynomial (directionList j)=lanfordPolynomialUnitDirection j := by
  rw [directionList,listPolynomial_replicate_zero_append,lanfordListPolynomial,
    lanfordListPolynomial,mul_zero,add_zero,lanfordPolynomialUnitDirection,←C_mul_X_pow_eq_monomial,mul_comm]

private theorem singleton_exact (s : ℚ) : (ofRationals [s]).Encloses (C s) := by
  simpa [lanfordListPolynomial] using ofRationals_sound [s]

private theorem singleton_interval {I : LanfordInterval} {r : ℚ} (h : I.Encloses r) :
    Encloses [I] (C r) := by
  intro n
  cases n with
  | zero => simpa only [List.getD_cons_zero,coeff_C_zero] using h
  | succ n =>
    simp only [List.getD_cons_succ,List.getD_nil,coeff_C_succ]
    exact LanfordInterval.zero_sound

def centerZ (x : LanfordPolyBox) : LanfordPolyBox :=
  (x.add (ofRationals [-1])).scale (LanfordInterval.embed (2/5))

theorem centerZ_sound {x : LanfordPolyBox} {X₀ : ℚ[X]} (hx : x.Encloses X₀) :
    (centerZ x).Encloses (lanfordPolynomialZ X₀) := by
  have h := scale_sound (LanfordInterval.embed_sound (2/5))
    (add_sound hx (singleton_exact (-1)))
  simpa only [centerZ,lanfordPolynomialZ,C_neg,C_1,sub_eq_add_neg] using h

theorem squaredCenterAt_center_sound {x : LanfordPolyBox} {X₀ : ℚ[X]} (hx : x.Encloses X₀) :
    (squaredCenterAt x).Encloses (lanfordPolynomialSquareAt lanfordCenterHPolynomial X₀) := by
  have he : lanfordCenterSquaredPolynomial.comp X₀=lanfordPolynomialSquareAt lanfordCenterHPolynomial X₀ := by
    simp only [lanfordCenterSquaredPolynomial,lanfordPolynomialSquareAt,lanfordCenterHPolynomial,
      lanfordPolynomialZ,sub_comp,one_comp,mul_comp,X_comp,comp_assoc,C_comp]
  rw [←he]
  exact squaredCenterAt_sound hx

def centerTangentSquare (x dX : LanfordPolyBox) (j : ℕ) : LanfordPolyBox :=
  let z := centerZ x
  let h := comp lanfordCenterFactoredRat z
  let e := comp (directionList j) z
  let dh := comp (rationalDerivList lanfordCenterFactoredRat) z
  ((x.mul (e.add ((dh.mul dX).scale (LanfordInterval.embed (2/5))))).add (dX.mul h)).neg

theorem centerTangentSquare_sound {x dX : LanfordPolyBox} {X₀ ξ : ℚ[X]}
    (hx : x.Encloses X₀) (hdX : dX.Encloses ξ) (j : ℕ) :
    (centerTangentSquare x dX j).Encloses
      (lanfordPolynomialSquareTangent lanfordCenterHPolynomial X₀ (lanfordPolynomialUnitDirection j) ξ) := by
  have hZ := centerZ_sound hx
  have hH := comp_sound lanfordCenterFactoredRat hZ
  have hE := comp_sound (directionList j) hZ
  have hHD := comp_sound (rationalDerivList lanfordCenterFactoredRat) hZ
  have hD := scale_sound (LanfordInterval.embed_sound (2/5)) (mul_sound hHD hdX)
  have h := neg_sound (add_sound (mul_sound hx (add_sound hE hD)) (mul_sound hdX hH))
  simpa only [centerTangentSquare,lanfordPolynomialSquareTangent,lanfordCenterHPolynomial,
    rationalDerivList_polynomial,directionList_polynomial] using h

def columnNumerator (j : ℕ) : LanfordPolyBox :=
  let a := lanfordCenterRatScale
  let da : ℚ := if j=0 then 1/10 else 0
  let input := ofRationals [1,5/2]
  let x₁ := input.scale (LanfordInterval.embed (a*a))
  let dx₁ := input.scale (LanfordInterval.embed (2*a*da))
  let B := squaredCenterAt x₁
  let dB := centerTangentSquare x₁ dx₁ j
  let x₂ := B.mul B
  let dx₂ := (B.mul dB).add (dB.mul B)
  let C₀ := squaredCenterAt x₂
  let dC := centerTangentSquare x₂ dx₂ j
  (dC.scale (LanfordInterval.embed a⁻¹)).add (C₀.scale (LanfordInterval.embed (-da/a^2)))

theorem columnNumerator_sound (j : ℕ) :
    (columnNumerator j).Encloses
      (lanfordPolynomialTangentNumerator lanfordCenterHPolynomial (lanfordPolynomialUnitDirection j)) := by
  let a := lanfordCenterRatScale
  let da : ℚ := if j=0 then 1/10 else 0
  have ha : lanfordCenterHPolynomial.coeff 0-1=a := by
    rw [lanfordCenterHPolynomial,lanfordListPolynomial_coeff]
    rfl
  have hda : (lanfordPolynomialUnitDirection j).coeff 0=da := by
    simp only [lanfordPolynomialUnitDirection,coeff_monomial,da]
    by_cases h : j=0 <;> simp [h]
  have hIn : (ofRationals [1,5/2]).Encloses lanfordCenteredInput := by
    have h : lanfordListPolynomial [1,5/2]=lanfordCenteredInput := by
      simp only [lanfordListPolynomial,C_1,mul_zero,add_zero,lanfordCenteredInput]
      ring
    rw [←h]
    exact ofRationals_sound _
  have hx₁ := scale_sound (LanfordInterval.embed_sound (a*a)) hIn
  have hdx₁ := scale_sound (LanfordInterval.embed_sound (2*a*da)) hIn
  have hB := squaredCenterAt_center_sound hx₁
  have hdB := centerTangentSquare_sound hx₁ hdx₁ j
  have hx₂ := mul_sound hB hB
  have hdx₂ := add_sound (mul_sound hB hdB) (mul_sound hdB hB)
  have hC := squaredCenterAt_center_sound hx₂
  have hdC := centerTangentSquare_sound hx₂ hdx₂ j
  simpa only [columnNumerator,lanfordPolynomialTangentNumerator,ha,hda,a,da] using
    add_sound (scale_sound (LanfordInterval.embed_sound a⁻¹) hdC)
      (scale_sound (LanfordInterval.embed_sound (-da/a^2)) hC)

/-- Full interval enclosure of a weighted derivative column,
including the different treatment of its first coordinate. -/
def centerColumnBox (j : ℕ) : LanfordPolyBox :=
  let q := (columnNumerator j).quotient
  let q₀ := q.getD 0 0
  let c := LanfordInterval.embed (if j=0 then (1:ℚ)+1000/3669 else 0)
  let h := c+((LanfordInterval.embed (10000/3669)).mul q₀).neg
  q.add [h+q₀.neg]

theorem centerColumnBox_sound (j : ℕ) (Q : ℚ[X])
    (hq : lanfordCenteredInput*Q=
      lanfordPolynomialTangentNumerator lanfordCenterHPolynomial (lanfordPolynomialUnitDirection j)) :
    (centerColumnBox j).Encloses (lanfordCenterWeightedColumnPolynomial j Q) := by
  have hQ := quotient_sound (columnNumerator_sound j) hq
  have h₀ := hQ 0
  have hHead := LanfordInterval.add_sound (LanfordInterval.embed_sound (if j=0 then (1:ℚ)+1000/3669 else 0))
    (LanfordInterval.neg_sound (LanfordInterval.mul_sound (LanfordInterval.embed_sound (10000/3669)) h₀))
  have hd := LanfordInterval.add_sound hHead (LanfordInterval.neg_sound h₀)
  simpa only [centerColumnBox,lanfordCenterWeightedColumnPolynomial,lanfordCenterColumnHead,sub_eq_add_neg]
    using add_sound hQ (singleton_interval hd)

def l1Upper (p : LanfordPolyBox) : ℤ := (p.map LanfordInterval.absUpper).sum

private theorem l1Upper_eq_sum (p : LanfordPolyBox) :
    l1Upper p=∑ j∈Finset.range p.length, (p.getD j 0).absUpper := by
  induction p with
  | nil => simp [l1Upper]
  | cons a p ih =>
    rw [l1Upper,List.map_cons,List.sum_cons,List.length_cons,Finset.sum_range_succ']
    rw [show (p.map LanfordInterval.absUpper).sum=l1Upper p from rfl,ih]
    simp only [List.getD_cons_zero,List.getD_cons_succ]
    apply add_comm

theorem l1Upper_sound {p : LanfordPolyBox} {P : ℚ[X]} (hp : p.Encloses P) :
    (lanfordIntervalScale:ℝ)*‖lanfordRatWiener P‖≤(p.l1Upper:ℝ) := by
  simp only [wiener_norm_eq,lanfordRatWiener_apply]
  have hSum : (∑' n, |(↑(P.coeff n):ℝ)|)=∑ n∈Finset.range p.length, |(↑(P.coeff n):ℝ)| := by
    apply tsum_eq_sum
    intro n hn
    rw [coeff_zero_beyond hp (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))),Rat.cast_zero,abs_zero]
  rw [hSum,l1Upper_eq_sum,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := LanfordInterval.absUpper_sound (hp n)
  exact_mod_cast h

/-- A checked finite interval column bound transfers to the
exact weighted operator and all its actual coefficients. -/
theorem centerColumn_norm_bound (j : ℕ) {K : ℚ}
    (h : ((centerColumnBox j).l1Upper:ℚ)≤(lanfordIntervalScale:ℚ)*K) :
    ‖lanfordWeightedNewtonTangent lanfordWeightedCenter (wienerMonomial j 1)‖ ≤ (K:ℝ) := by
  obtain ⟨Q,hQ,he⟩ := exists_lanfordCenterColumn_polynomial j
  rw [he]
  have hn := l1Upper_sound (centerColumnBox_sound j Q hQ)
  have hh : ((centerColumnBox j).l1Upper:ℝ)≤(lanfordIntervalScale:ℝ)*(K:ℝ) := by exact_mod_cast h
  have hpos : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  exact (mul_le_mul_iff_of_pos_left hpos).mp (hn.trans hh)

#print axioms LanfordPolyBox.columnNumerator_sound
#print axioms LanfordPolyBox.centerColumnBox_sound
#print axioms LanfordPolyBox.centerColumn_norm_bound

end LanfordPolyBox
end FeigenbaumTangency
