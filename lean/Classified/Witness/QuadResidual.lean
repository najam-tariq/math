module

public import Witness.QuadExact

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def fullTail (K E : Type) [Field K] [AddCommGroup E] [Module K E] (d : ℕ) :
    (Tail K d × E) →ₗ[K] Space K E (d+2) where
  toFun x := ((tailMap K E d x.1).1,(tailMap K E d x.1).2.1,x.2)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add]; rfl
  map_smul' c x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul]; rfl

theorem full_pair (x y : Tail K d × E) :
    polar (form Q (d+2)) (fullTail K E d x) (fullTail K E d y)=
      polar (form Q (d+2)) (tailMap K E d x.1) (tailMap K E d y.1)+polar Q x.2 y.2 := by
  simp [pairing,fullTail,tailMap]

def Nondeg (Q : QuadraticForm K E) := ∀ x, x≠0 → ∃ y, polar Q x y≠0

theorem full_onto (h : Nondeg Q) (x : Tail K d × E) (hx : x≠0) (t : K) :
    ∃ y, polar (form Q (d+2)) (fullTail K E d x) (fullTail K E d y)=t := by
  by_cases h1 : x.1=0
  · obtain ⟨z,hz⟩ := h x.2 (fun e => hx (Prod.ext h1 e))
    refine ⟨(0,(t/polar Q x.2 z) • z),?_⟩
    rw [full_pair]
    simp [smul_eq_mul,div_mul_cancel₀ _ hz]
  obtain ⟨z,hz⟩ := tail_onto Q x.1 h1 t
  refine ⟨(z,0),?_⟩
  rw [full_pair]
  simpa using hz

def fullFrame (h : Nondeg Q) (d : ℕ) : Frame (form Q (d+2)) (Tail K d × E) := by
  refine {
    v := (pad 1 0 0,0,0), u := (pad 0 1 0,0,0)
    a := (0,pad 1 0 0,0), b := (0,pad 0 1 0,0)
    L := fullTail K E d
    qv := ?_, qu := ?_, qa := ?_, qb := ?_
    va := ?_, ub := ?_, vu := ?_, vb := ?_, au := ?_, ab := ?_
    vl := ?_, ul := ?_, al := ?_, bl := ?_
    onto := full_onto Q h }
  all_goals simp [form_apply,pairing,fullTail,tailMap,pad,dotProduct,Fin.sum_univ_succ]

#print axioms fullFrame

end
end HS.AlmostSimple.Quadratic
