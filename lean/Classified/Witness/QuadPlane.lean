module

public import Witness.QuadWide

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap


abbrev PlaneSpace (K E : Type) := K × K × E

def plane : QuadraticForm K (PlaneSpace K E) :=
  let a := LinearMap.fst K K (K × E)
  let b := LinearMap.snd K K (K × E)
  QuadraticMap.linMulLin a ((LinearMap.fst K K E).comp b) +
    Q.comp ((LinearMap.snd K K E).comp b)

theorem plane_eval (x : PlaneSpace K E) : plane Q x=x.1*x.2.1+Q x.2.2 := rfl

theorem plane_pair (x y : PlaneSpace K E) :
    polar (plane Q) x y=x.1*y.2.1+y.1*x.2.1+polar Q x.2.2 y.2.2 := by
  simp only [polar,plane_eval,Prod.fst_add,Prod.snd_add]
  ring

def Regular (Q : QuadraticForm K E) :=
  ∀ x, Q x=0 → (∀ y, polar Q x y=0) → x=0

def left (K E : Type) [Field K] [AddCommGroup E] : PlaneSpace K E := (1,0,0)
def right (K E : Type) [Field K] [AddCommGroup E] : PlaneSpace K E := (0,1,0)
def mid (K : Type) [Field K] (x : E) : PlaneSpace K E := (0,0,x)

@[simp] theorem left_zero : plane Q (left K E)=0 := by simp [plane_eval,left]
@[simp] theorem right_zero : plane Q (right K E)=0 := by simp [plane_eval,right]
@[simp] theorem mid_eval (x : E) : plane Q (mid K x)=Q x := by simp [plane_eval,mid]
@[simp] theorem left_pair (x : PlaneSpace K E) : polar (plane Q) (left K E) x=x.2.1 := by
  simp [left,plane_pair]
@[simp] theorem right_pair (x : PlaneSpace K E) : polar (plane Q) (right K E) x=x.1 := by
  simp [right,plane_pair]

theorem plane_regular (h : Regular Q) : Regular (plane Q) := by
  rintro ⟨a,b,x⟩ hx hy
  have hb : b=0 := by rw [←hy (left K E),polar_comm,left_pair]
  have ha : a=0 := by rw [←hy (right K E),polar_comm,right_pair]
  subst a b
  have hz : x=0 := h x (by simpa [plane_eval] using hx) (fun y => by
    simpa [plane_pair,mid] using hy (mid K y))
  subst x
  rfl

#print axioms plane_regular

end
end HS.AlmostSimple.Quadratic
