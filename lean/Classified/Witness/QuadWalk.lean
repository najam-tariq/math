module

public import Witness.QuadRelations
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D]

variable (F : Frame Q D) [Nontrivial D]


def walk (x : D × D) := first Q F x.1*second Q F x.2

def cost (x y : D × D) := -polar Q (F.L x.2) (F.L y.1)

theorem walk_comm (t : K) (x : D × D) : Commute (centerStep Q F t) (walk Q F x) :=
  (base_first Q F t x.1).mul_right (base_second Q F t x.2)

theorem walk_add (x y : D × D) :
    walk Q F x*walk Q F y=centerStep Q F (cost Q F x y)*walk Q F (x+y) := by
  unfold walk cost
  rw [Prod.fst_add,Prod.snd_add,first_add,second_add,mul_assoc,←mul_assoc (second Q F x.2),
    exchange,mul_assoc (centerStep Q F _),←mul_assoc (first Q F x.1),←(base_first Q F _ _).eq]
  simp only [mul_assoc]

theorem walk_zero : walk Q F 0=1 := by
  have h1 : first Q F 0=1 := mul_eq_left.mp (by rw [←first_add,zero_add])
  have h2 : second Q F 0=1 := mul_eq_left.mp (by rw [←second_add,zero_add])
  change first Q F 0*second Q F 0=1
  rw [h1,h2,mul_one]

def bracket (x : D × D) : D × D →+ K where
  toFun y := cost Q F x y-cost Q F y x
  map_zero' := by simp [cost]
  map_add' := by
    intro a b
    simp only [cost,Prod.fst_add,Prod.snd_add,map_add,polar_add_left,polar_add_right]
    ring

omit [Nontrivial D] in
theorem bracket_sub (x y z : D × D) :
    bracket Q F (x-y) z=bracket Q F x z-bracket Q F y z := by
  simp only [bracket,AddMonoidHom.coe_mk,ZeroHom.coe_mk,cost,Prod.fst_sub,Prod.snd_sub,
    map_sub,polar_sub_left,polar_sub_right]
  ring

omit [Nontrivial D] in
theorem bracket_onto (x : D × D) (hx : x≠0) : Function.Surjective (bracket Q F x) := by
  intro t
  by_cases h : x.1=0
  · obtain ⟨w,hw⟩ := F.onto x.2 (by intro e; exact hx (Prod.ext h e)) (-t)
    refine ⟨(w,0),?_⟩
    simp [bracket,cost,hw]
  obtain ⟨w,hw⟩ := F.onto x.1 h t
  refine ⟨(0,w),?_⟩
  simp [bracket,cost,polar_comm Q (F.L w),hw]

#print axioms walk_add
#print axioms bracket_onto

end
end HS.AlmostSimple.Quadratic
