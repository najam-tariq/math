module

public import Witness.LogScreen

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple

inductive ClassicalFamily where
  | L | U | S | B | plus | minus
  deriving DecidableEq

namespace ClassicalFamily

def allowedDimension (T : ClassicalFamily) (n : ℕ) : Prop :=
  match T with
  | .L => 2 ≤ n
  | .U => 3 ≤ n
  | .S => 4 ≤ n ∧ n % 2 = 0
  | .B => 7 ≤ n ∧ n % 2 = 1
  | .plus | .minus => 8 ≤ n ∧ n % 2 = 0

instance (T : ClassicalFamily) (n : ℕ) : Decidable (T.allowedDimension n) := by
  cases T <;> unfold allowedDimension <;> infer_instance

/-- The nonsimple parameters and duplicate simple types omitted in the
manuscript. For odd orthogonal groups use only odd characteristic. -/
def omitted (T : ClassicalFamily) (n q p : ℕ) : Bool :=
  match T with
  | .L => (n == 2 && ([2,3,4,5,9] : List ℕ).contains q) || (n == 4 && q == 2)
  | .U => n == 3 && q == 2
  | .S => n == 4 && (q == 2 || q == 3)
  | .B => p == 2
  | .plus | .minus => false

def linearConstants : List ℕ := [5,9,14,12,23,14,20,21,29,21,31]
def unitaryConstants : List ℕ := [0,8,13,10,20,11,17,16,25,16,26]

def constant (T : ClassicalFamily) (n : ℕ) : ℕ :=
  match T with
  | .L => linearConstants[n-2]?.getD 31
  | .U => unitaryConstants[n-2]?.getD 31
  | _ => 31

end ClassicalFamily

structure ClassicalCase where
  family : ClassicalFamily
  dimension : ℕ
  field : ℕ
  prime : ℕ
  exponent : ℕ

namespace ClassicalCase

def Allowed (c : ClassicalCase) : Prop :=
  c.family.allowedDimension c.dimension ∧ c.dimension ≤ 12 ∧
    c.family.omitted c.dimension c.field c.prime = false

instance (c : ClassicalCase) : Decidable c.Allowed := by unfold Allowed; infer_instance

def Valid (c : ClassicalCase) : Prop :=
  c.Allowed ∧ c.prime.Prime ∧ 0 < c.exponent ∧ c.field = c.prime ^ c.exponent

def dimensionTwoLinear (c : ClassicalCase) : Prop :=
  c.family = .L ∧ c.dimension = 2

instance (c : ClassicalCase) : Decidable c.dimensionTwoLinear := by
  unfold dimensionTwoLinear; infer_instance

def ell (c : ClassicalCase) : ℕ :=
  c.family.constant c.dimension + c.exponent.primeFactors.card

def outer (c : ClassicalCase) : ℕ :=
  let n := c.dimension
  let q := c.field
  let f := c.exponent
  match c.family with
  | .L => (if n=2 then 1 else 2) * n.gcd (q-1) * f
  | .U => 2 * n.gcd (q+1) * f
  | .S => (if n=4 ∧ c.prime=2 then 2 else (2:ℕ).gcd (q-1)) * f
  | .B => 2*f
  | .plus => (if n=8 then 6 else 2) * (4:ℕ).gcd (q^(n/2)-1) * f
  | .minus => 2 * (4:ℕ).gcd (q^(n/2)+1) * f

def minimum (c : ClassicalCase) : ℕ :=
  let n := c.dimension
  let q := c.field
  match c.family with
  | .L => if n=2 then q else q^(n-1)
  | .U => if n=4 then (q+1)*(q^3+1) else
      if n=3 ∧ q=5 then 50 else q^(2*n-2)/(q+1)
  | .S => if q=2 then 2^(n-2) else q^(n-1)
  | .B | .plus | .minus => q^(n-2)

/-- The exact order expressions checked against the tail and maximal-order data. -/
def size (c : ClassicalCase) : ℕ :=
  let n := c.dimension
  let z := n/2
  let q := c.field
  let linearPart := (List.range (n-1)).map (fun i => i+2)
  let evenPart (m : ℕ) := (List.range m).map (fun i => 2*(i+1))
  match c.family with
  | .L => q^(n*(n-1)/2) * (linearPart.map (fun i => q^i-1)).prod / n.gcd (q-1)
  | .U => q^(n*(n-1)/2) *
      (linearPart.map (fun i => if i%2=0 then q^i-1 else q^i+1)).prod / n.gcd (q+1)
  | .S | .B => q^(z*z) * ((evenPart z).map (fun i => q^i-1)).prod / (2:ℕ).gcd (q-1)
  | .plus => q^(z*(z-1)) * (q^z-1) * ((evenPart (z-1)).map (fun i => q^i-1)).prod /
      (4:ℕ).gcd (q^z-1)
  | .minus => q^(z*(z-1)) * (q^z+1) * ((evenPart (z-1)).map (fun i => q^i-1)).prod /
      (4:ℕ).gcd (q^z+1)

def logTest (c : ClassicalCase) (b : ℕ) : Prop :=
  3^b * (c.dimension^2 * Nat.clog 2 c.field) ≤ 8^b

instance (c : ClassicalCase) (b : ℕ) : Decidable (c.logTest b) := by
  unfold logTest; infer_instance

def logCeiling (c : ClassicalCase) : ℕ :=
  ((List.range 8).find? (fun b => decide (c.logTest b))).getD 8

theorem logTest_eight (c : ClassicalCase) (hn : c.dimension ≤ 12) (hq : c.field < 4096) :
    c.logTest 8 := by
  have hlog : Nat.clog 2 c.field ≤ 12 := Nat.clog_le_of_le_pow
    (hq.le.trans (by decide : (4096:ℕ) ≤ 2^12))
  have hs : c.dimension^2 ≤ 12^2 := Nat.pow_le_pow_left hn _
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hlog)).trans (by decide)

theorem logTest_logCeiling (c : ClassicalCase) (hn : c.dimension ≤ 12) (hq : c.field < 4096) :
    c.logTest c.logCeiling := by
  unfold logCeiling
  cases h : (List.range 8).find? (fun b => decide (c.logTest b)) with
  | none => exact c.logTest_eight hn hq
  | some b =>
    change c.logTest b
    exact of_decide_eq_true (List.find?_some (p := fun b => decide (c.logTest b)) h)

theorem field_two_le (c : ClassicalCase) (h : c.Valid) : 2 ≤ c.field := by
  rw [h.2.2.2]
  exact (Nat.Prime.two_le h.2.1).trans (Nat.le_self_pow h.2.2.1.ne' _)

theorem exponent_lt (c : ClassicalCase) (h : c.Valid) {b : ℕ} (hq : c.field < 2^b) :
    c.exponent < b := by
  have hp : 2^c.exponent ≤ c.field := by
    rw [h.2.2.2]
    exact Nat.pow_le_pow_left h.2.1.two_le _
  have hh : 2^c.exponent < 2^b := hp.trans_lt hq
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh

#print axioms ClassicalCase.logTest_logCeiling
#print axioms ClassicalCase.exponent_lt

end ClassicalCase
end HS.AlmostSimple
