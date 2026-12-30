module

public import Witness.QuadSystem

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


theorem pairing (x y : Space K E d) :
    polar (form Q d) x y=x.1 ⬝ᵥ y.2.1+y.1 ⬝ᵥ x.2.1+polar Q x.2.2 y.2.2 := by
  simp only [polar,form_apply,Prod.fst_add,Prod.snd_add,dotProduct_add,add_dotProduct]
  ring

def pad (a b : K) (x : Coords K d) : Coords K (d+2) := Fin.cons a (Fin.cons b x)

abbrev Tail (K : Type) (d : ℕ) := Coords K d × Coords K d

def tailMap (K E : Type) [Field K] [AddCommGroup E] [Module K E] (d : ℕ) :
    Tail K d →ₗ[K] Space K E (d+2) where
  toFun x := (pad 0 0 x.1,pad 0 0 x.2,0)
  map_add' x y := by
    apply Prod.ext
    · funext i
      cases i using Fin.cases
      · simp [pad]
      rename_i i
      cases i using Fin.cases <;> simp [pad]
    apply Prod.ext
    · funext i
      cases i using Fin.cases
      · simp [pad]
      rename_i i
      cases i using Fin.cases <;> simp [pad]
    simp
  map_smul' r x := by
    apply Prod.ext
    · funext i
      cases i using Fin.cases
      · simp [pad]
      rename_i i
      cases i using Fin.cases <;> simp [pad]
    apply Prod.ext
    · funext i
      cases i using Fin.cases
      · simp [pad]
      rename_i i
      cases i using Fin.cases <;> simp [pad]
    simp

theorem tail_pair (x y : Tail K d) :
    polar (form Q (d+2)) (tailMap K E d x) (tailMap K E d y)=x.1 ⬝ᵥ y.2+y.1 ⬝ᵥ x.2 := by
  simp [pairing,tailMap,pad,dotProduct,Fin.sum_univ_succ]

theorem tail_onto (x : Tail K d) (hx : x≠0) (t : K) :
    ∃ y, polar (form Q (d+2)) (tailMap K E d x) (tailMap K E d y)=t := by
  by_cases he : x.1=0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.2≠0 from fun h => hx (Prod.ext he h))
    change x.2 i≠0 at hi
    refine ⟨(Pi.single i (t/x.2 i),0),?_⟩
    rw [tail_pair]
    simp [single_dotProduct,div_mul_cancel₀ _ hi]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  change x.1 i≠0 at hi
  refine ⟨(0,Pi.single i (t/x.1 i)),?_⟩
  rw [tail_pair]
  simp [dotProduct_single,mul_div_cancel₀ _ hi]

#print axioms tail_onto

end
end HS.AlmostSimple.Quadratic
