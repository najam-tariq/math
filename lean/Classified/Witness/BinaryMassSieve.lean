module

public import Witness.BinaryMassOrder
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

/-- Every prime below 1024 survives; primality of the survivors is unnecessary. -/
def keep (s p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p ∣ s) &&
    (if p ≤ 32 then decide p.Prime else decide (p.gcd (Nat.factorial 32) = 1))

def num (p : ℕ) := Nat.sqrt (10000*p)
def den (p : ℕ) := num p - 100

def block (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,a => f a
  | k+1,a => block f k a * block f k (a+2^k)

def masked (s : ℕ) (f : ℕ → ℕ) (p : ℕ) := if keep s p then f p else 1

def Check (s e : ℕ) : Prop :=
  block (masked s num) 10 0 ≤ 2^e * block (masked s den) 10 0

instance (s e : ℕ) : Decidable (Check s e) := by unfold Check; infer_instance

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem unrestricted : Check 0 21 := by decide +kernel
theorem through64 : Check (2*oddPart 64) 12 := by decide +kernel

#print axioms unrestricted
#print axioms through64

end
end HS.AlmostSimple.BinaryMass
