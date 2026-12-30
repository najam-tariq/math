import Mathlib

namespace FeigenbaumTangency

/-- The first seven coefficients of the centered variable,
computed by exact truncated rational arithmetic. -/
def lanfordPrefixLength : ℕ := 7

def lanfordPrefixAdd (p q : List ℚ) : List ℚ :=
  (List.range lanfordPrefixLength).map fun n => p.getD n 0+q.getD n 0

def lanfordPrefixScale (s : ℚ) (p : List ℚ) : List ℚ := p.map (s*·)

def lanfordPrefixMul (p q : List ℚ) : List ℚ :=
  (List.range lanfordPrefixLength).map fun n =>
    ((List.range (n+1)).map fun i => p.getD i 0*q.getD (n-i) 0).sum

def lanfordPrefixComp (p q : List ℚ) : List ℚ :=
  p.foldr (fun a acc => lanfordPrefixAdd [a] (lanfordPrefixMul q acc)) []

/-- The exact factored polynomial in Hertling–Spandl's
Table 2, including the division of its first entry by ten. -/
def lanfordCenterFactoredRat : List ℚ :=
  [1.399535280247654509657069657886239,
    -0.37020336425570944099807863650264,
    -0.1051644130848705939530670467124,
    0.046892245318664173569020642588375,
    -0.006571964344294895159402341197265625,
    -0.00092424880356949042888086870078125,
    0.0006019977571546570340827287265625,
    -0.0000726635816090358011441621484375,
    -0.00003921160572782132082950382843017578125,
    0.000001057835068053822221515655517578125]

/-- Substitute the squared argument into
1-X H((X-1)/(5/2)). -/
def lanfordCenterSquaredPrefix (x : List ℚ) : List ℚ :=
  let z := lanfordPrefixScale (2/5) (lanfordPrefixAdd x [-1])
  lanfordPrefixAdd [1] (lanfordPrefixScale (-1)
    (lanfordPrefixMul x (lanfordPrefixComp lanfordCenterFactoredRat z)))

/-- The numerator 1-Tf in the centered squared coordinate.
The inverse scale is the negative of the old endpoint. -/
def lanfordCenterReturnNumeratorPrefix : List ℚ :=
  let a := lanfordCenterFactoredRat.getD 0 0-1
  let x := [1,5/2]
  let inner := lanfordCenterSquaredPrefix (lanfordPrefixScale (a*a) x)
  let outer := lanfordCenterSquaredPrefix (lanfordPrefixMul inner inner)
  lanfordPrefixAdd [1] (lanfordPrefixScale a⁻¹ outer)

/-- The quotient coefficient of degree n on division by
1+(5/2)X, by the ascending synthetic recurrence. -/
def lanfordLinearQuotientCoeff (p : List ℚ) : ℕ → ℚ
  | 0 => p.getD 0 0
  | n+1 => p.getD (n+1) 0-(5/2)*lanfordLinearQuotientCoeff p n

/-- Already a single tail coefficient of the exact prefix
has absolute displacement greater than the entire printed
4e-6 displacement bound. The prefix recurrence is also
separately replayed against the full rational polynomial. -/
theorem lanford_center_sixth_tail_displacement :
    (12:ℚ)/1000000 <
      lanfordLinearQuotientCoeff lanfordCenterReturnNumeratorPrefix 6 -
        lanfordCenterFactoredRat.getD 6 0 ∧
    lanfordLinearQuotientCoeff lanfordCenterReturnNumeratorPrefix 6 -
        lanfordCenterFactoredRat.getD 6 0 < (13:ℚ)/1000000 := by
  decide +kernel

#print axioms lanford_center_sixth_tail_displacement

end FeigenbaumTangency
