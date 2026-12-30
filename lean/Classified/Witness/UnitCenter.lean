module

public import Witness.UnitOrder

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}

def adjust (g : U K n) (i : Fin n) : SU K n := by
  let v : Vec K n := fun j => if j=i then star g.val.det else 1
  have hd : norm g.val.det=1 := (det_of_mem_unitary g.property).1
  have h : diagonal v∈U K n := diag_mem v (by
    intro j
    unfold v
    split
    · rw [norm,star_star,mul_comm]; exact hd
    simp [norm])
  refine ⟨diagonal v*g.val,mul_mem h g.property,?_⟩
  change (diagonal v*g.val).det=1
  rw [det_mul,det_diagonal]
  simpa [v,norm] using hd

theorem adjust_row (g : U K n) {i j : Fin n} (h : i≠j) (k : Fin n) :
    (adjust g i).val j k=g.val j k := by
  change (diagonal (fun r => if r=i then star g.val.det else 1) * g.val) j k=_
  rw [diagonal_mul,if_neg h.symm,one_mul]

theorem center_diagonal [Finite K] (h : FieldSize K q) (hn : 3≤n)
    {g : SU K n} (hg : g∈Subgroup.center (SU K n)) :
    g.val=diagonal (fun i => g.val i i) := by
  haveI : Nontrivial {a : K // norm a=1} :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [norm_card h (star_one K) one_ne_zero]; have := h.two; omega)
  obtain ⟨⟨b,hb⟩,hb1⟩ := exists_ne (⟨1,by simp [norm]⟩ : {a : K // norm a=1})
  have hb' : b≠1 := fun e => hb1 (Subtype.ext e)
  ext i j
  by_cases he : i=j
  · simp [he]
  obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  let v : Vec K n := fun r => if r=i then b else 1
  let d : U K n := ⟨diagonal v,diag_mem v (by intro r; unfold v; split; exact hb; simp [norm])⟩
  let w : Vec K n := fun r => if r=k then star d.val.det else 1
  have hh := congrArg (fun a : SU K n => a.val i j) (Subgroup.mem_center_iff.mp hg (adjust d k))
  change (diagonal w*diagonal v*g.val) i j=(g.val*(diagonal w*diagonal v)) i j at hh
  rw [diagonal_mul_diagonal,diagonal_mul,mul_diagonal] at hh
  simp only [v,w,if_neg hki.symm,if_neg hkj.symm,if_pos rfl,if_neg (Ne.symm he),
    one_mul,mul_one] at hh
  rw [diagonal_apply_ne _ he]
  by_contra ht
  exact hb' (mul_right_cancel₀ ht (hh.trans (one_mul _).symm))

theorem center_scalar [Finite K] (h : FieldSize K q) (hn : 3≤n)
    {g : SU K n} (hg : g∈Subgroup.center (SU K n)) :
    ∃ a : K, norm a=1 ∧ a^n=1 ∧ g.val=diagonal (fun _ => a) := by
  let j : Fin n := ⟨0,by omega⟩
  have hd := center_diagonal h hn hg
  have he (i : Fin n) : g.val i i=g.val j j := by
    have hu (r : Fin n) : lengthSq (Pi.single r (1:K))=1 := by
      rw [lengthSq,dotProduct_single_one]; simp
    obtain ⟨t,ht⟩ := sphere_move h (hu i) (hu j)
    obtain ⟨k,_,hk⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have hj : (adjust t k).val j i=1 := by
      rw [adjust_row t hk]
      rw [mulVec_single_one] at ht
      simpa using congrFun ht j
    have hh := congrArg (fun a : SU K n => a.val j i) (Subgroup.mem_center_iff.mp hg (adjust t k))
    change ((adjust t k).val*g.val) j i=(g.val*(adjust t k).val) j i at hh
    rw [hd,mul_diagonal,diagonal_mul,hj,one_mul,mul_one] at hh
    exact hh
  have hs : g.val=diagonal (fun _ => g.val j j) := hd.trans (congrArg diagonal (funext he))
  refine ⟨_,?_,?_,hs⟩
  · have hu := mem_unitaryGroup_iff'.mp g.property.1
    rw [hs,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal] at hu
    simpa [norm] using congrArg (fun m => m j j) hu
  · have ht : g.val.det=1 := g.property.2
    rw [hs,det_diagonal] at ht
    simpa using ht

#print axioms center_scalar

end
end HS.AlmostSimple.Hermitian
