module

public import Witness.QuadReflect
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

open Matrix
namespace HS.AlmostSimple.Quadratic.Eight
noncomputable section
open Equiv
abbrev Bit := ZMod 2
abbrev Label := Fin 8
abbrev Pair := Tail Bit 3

def code : Label → Pair := ![
  (![0,0,0],![0,0,0]),
  (![1,0,0],![1,0,0]),
  (![1,1,0],![0,1,0]),
  (![0,1,1],![1,1,0]),
  (![1,1,1],![0,0,1]),
  (![0,0,1],![1,0,1]),
  (![1,0,1],![0,1,1]),
  (![0,1,0],![1,1,1])]

def edge (i j : Label) := code i-code j
def val (a : Pair) := a.1 ⬝ᵥ a.2
def dot (a b : Pair) := a.1 ⬝ᵥ b.2+b.1 ⬝ᵥ a.2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem edge_one : ∀ i j : Label, i≠j → val (edge i j)=1 := by decide +kernel

theorem recover : ∀ i j r s : Label, i≠j → edge i j=edge r s → i=r ∨ i=s := by decide +kernel

theorem affine_swap : ∀ i j k : Label, i≠j →
    code k - dot (edge i j) (code k) • edge i j=code (swap i j k)-code (swap i j 0) := by
  decide +kernel

#print axioms edge_one
#print axioms recover
#print axioms affine_swap

end
end HS.AlmostSimple.Quadratic.Eight
