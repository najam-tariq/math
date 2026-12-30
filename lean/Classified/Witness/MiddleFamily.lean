module

public import Witness.FamilyBounds

@[expose] public section

open Real
namespace HS.AlmostSimple

/-- Parameters of the manuscript's dimension 13–31 screens. The Boolean
flags select unitary type and the separate field-two endpoint. -/
def middleK (n : ℕ) : ℚ := 3*(n:ℚ)/2+14*((n.sqrt:ℚ)+1)+12
def middleL (n : ℕ) : ℕ := 2*n^6
def middleDelta (unitary : Bool) : ℕ := if unitary then 2 else 1
def middleD (n : ℕ) (two : Bool) : ℕ := if two && n == 13 then n-1 else n-2
def middleE (n : ℕ) (unitary two : Bool) : ℕ :=
  if unitary then n^2-n-2
  else if two && n == 13 then n^2-n
  else n*(n-2)/2-2
def middleF (n : ℕ) (unitary two : Bool) : ℕ := middleE n unitary two-3*middleDelta unitary*n

def middleA (n : ℕ) (unitary two : Bool) (q : ℚ) : ℚ :=
  (middleK n+q)/q^(middleD n two) +
    ((middleL n:ℚ)+n*q)/q^(middleF n unitary two)

/-- The base-field log screen uses a bounded search for the least b with
(8/3)^b ≥ n². The following certificate checks the inequality on the
whole interval where the search is used. -/
def middleB (n : ℕ) : ℕ :=
  ((List.range 32).find? (fun b => decide (3^b*n^2≤8^b))).getD 32

def middleEnvelope (n : ℕ) (unitary two : Bool) : ℚ :=
  if two then 2*(3*(middleB n:ℚ))*middleA n unitary true 2
  else (12*((2*n).sqrt+1)*Nat.clog 2 n : ℕ)*3*middleA n unitary false 3

/-- The exact rational maximum recorded in the manuscript bounds all
76 endpoints, with their actual exceptional branch at n=13, q=2. -/
theorem middle_endpoint_certificate (n : ℕ) (hn : 13≤n) (hn' : n≤31) (unitary two : Bool) :
    middleEnvelope n unitary two ≤ 54996042591/68719476736 := by
  interval_cases n <;> cases unitary <;> cases two <;> decide +kernel

theorem middle_log_certificate (n : ℕ) (hn : 13≤n) (hn' : n≤31) :
    3^(middleB n)*n^2 ≤ 8^(middleB n) := by
  interval_cases n <;> decide +kernel

theorem middle_exponents_ge_two (n : ℕ) (hn : 13≤n) (hn' : n≤31) (unitary two : Bool) :
    2≤ middleD n two ∧ 2≤ middleF n unitary two := by
  interval_cases n <;> cases unitary <;> cases two <;> decide +kernel

private theorem scaled_affine_term_antitone {q K B : ℚ} (hq : 3≤q) (hK : 0≤K) (hB : 0≤B)
    (d : ℕ) (hd : 2≤d) :
    (K+B*q)/q^d*q ≤ (K+B*3)/3^d*3 := by
  have ha (x : ℚ) (hx : 0<x) : (K+B*x)/x^d*x = K/x^(d-1)+B/x^(d-2) := by
    have h1 : x^d=x^(d-1)*x := by
      rw [← pow_succ]
      congr 1
      omega
    have h2 : x^(d-1)=x^(d-2)*x := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h1,h2]
    field_simp [hx.ne']
  have hq0 : 0<q := (by norm_num : (0:ℚ)<3).trans_le hq
  rw [ha q hq0,ha 3 (by norm_num)]
  have hb (e : ℕ) (A : ℚ) (hA : 0≤A) : A/q^e ≤ A/3^e :=
    div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ (by norm_num) hq e)
  exact add_le_add (hb _ _ hK) (hb _ _ hB)

/-- For q ≥ 3 the normalized bound only gets smaller. This justifies
checking q=3, rather than testing a grid of larger field sizes. -/
theorem middle_scaled_A_antitone (n : ℕ) (hn : 13≤n) (hn' : n≤31) (unitary : Bool)
    (q : ℚ) (hq : 3≤q) :
    middleA n unitary false q*q ≤ middleA n unitary false 3*3 := by
  have hd := middle_exponents_ge_two n hn hn' unitary false
  have hK : 0 ≤ middleK n := by unfold middleK; positivity
  have hx := scaled_affine_term_antitone hq hK (show (0:ℚ)≤1 by norm_num) _ hd.1
  have hy := scaled_affine_term_antitone hq (show (0:ℚ)≤(middleL n:ℚ) by positivity)
    (show (0:ℚ)≤n by positivity) _ hd.2
  simpa only [middleA,add_mul,one_mul] using add_le_add hx hy

#print axioms middle_endpoint_certificate
#print axioms middle_log_certificate
#print axioms middle_scaled_A_antitone

end HS.AlmostSimple
