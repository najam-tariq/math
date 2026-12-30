module

public import Witness.BinaryElementary

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

theorem vec_bits (a : K) : a=0 ∨ a=1 := (by decide : ∀ b : K, b=0 ∨ b=1) a

theorem vec_one {v : V n} (hv : v≠0) : ∃ i, v i=1 := by
  by_contra! h
  exact hv (funext fun i => (vec_bits _).resolve_right (h i))

theorem separate {v w : V n} (hv : v≠0) (hne : v≠w) :
    ∃ x : V n, v ⬝ᵥ x=1 ∧ w ⬝ᵥ x=0 := by
  obtain ⟨i,hi⟩ := vec_one hv
  by_cases h : ∃ k, v k=1 ∧ w k=0
  · obtain ⟨k,hk,hk'⟩ := h
    exact ⟨Pi.single k 1,by rw [dotProduct_single_one,hk],by rw [dotProduct_single_one,hk']⟩
  have hwi := (vec_bits (w i)).resolve_left (fun e => h ⟨i,hi,e⟩)
  have hx : ∃ k, v k=0 ∧ w k=1 := by
    by_contra hn
    apply hne
    funext k
    rcases vec_bits (v k) with h1|h1 <;> rcases vec_bits (w k) with h2|h2
    · exact h1.trans h2.symm
    · exact (hn ⟨k,h1,h2⟩).elim
    · exact (h ⟨k,h1,h2⟩).elim
    · exact h1.trans h2.symm
  obtain ⟨k,hk,hk'⟩ := hx
  refine ⟨Pi.single i 1+Pi.single k 1,?_,?_⟩
  · rw [dotProduct_add,dotProduct_single_one,dotProduct_single_one,hi,hk,add_zero]
  · rw [dotProduct_add,dotProduct_single_one,dotProduct_single_one,hwi,hk',binary_add_self]

structure Edge (x : BinarySL n) (u v : V n) : Prop where
  left : u≠0
  right : v≠0
  orth : v ⬝ᵥ u=0
  value : x.val=T u v

variable {x y : BinarySL n} {u v a b : V n}

theorem Edge.apply (hx : Edge x u v) (d : V n) :
    x.val *ᵥ d=d+(v ⬝ᵥ d) • u := by
  have he : x=element u v hx.orth := Subtype.ext hx.value
  rw [he,mulVec_element]

theorem Edge.comm_left {b : V n} (hx : Edge x u v) (hy : Edge y u b) : Commute x y :=
  rootGroup_commute u ⟨v,hx.orth,hx.value⟩ ⟨b,hy.orth,hy.value⟩

theorem Edge.comm_right (hx : Edge x u v) (hy : Edge y a v) : Commute x y := by
  apply Subtype.ext
  change x.val*y.val=y.val*x.val
  rw [hx.value,hy.value]
  simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    vecMulVec_mul_vecMulVec,hx.orth,hy.orth,zero_smul,vecMulVec_zero,add_zero]
  abel

theorem Edge.comm_orth (hx : Edge x u v) (hy : Edge y a b)
    (h1 : v ⬝ᵥ a=0) (h2 : b ⬝ᵥ u=0) : Commute x y := by
  apply Subtype.ext
  change x.val*y.val=y.val*x.val
  rw [hx.value,hy.value]
  simp only [T,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    vecMulVec_mul_vecMulVec,h1,h2,zero_smul,vecMulVec_zero,add_zero]
  abel

private theorem first_factor {r s : V n} (hx : Edge x u v) (hy : Edge y a b)
    (hp : Edge (x*y) r s) (hne : v≠b) : u=r := by
  obtain ⟨z,hz,hz'⟩ := separate hx.right hne
  have he := hp.apply z
  change (x.val*y.val) *ᵥ z=_ at he
  rw [← Matrix.mulVec_mulVec,hy.apply,hz',zero_smul,add_zero,hx.apply,hz,one_smul] at he
  have hh := add_left_cancel he
  rcases vec_bits (s ⬝ᵥ z) with h|h
  · rw [h,zero_smul] at hh
    exact (hx.left hh).elim
  · rwa [h,one_smul] at hh

/-- If two commuting transvections have transvection product, their
outer products have a common column or a common row. -/
theorem Edge.share (hx : Edge x u v) (hy : Edge y a b) (hc : Commute x y)
    (h : IsRoot (x*y)) : u=a ∨ v=b := by
  obtain ⟨r,s,hr,hs,ho,he⟩ := h
  have hp : Edge (x*y) r s := ⟨hr,hs,ho,he⟩
  by_cases hne : v=b
  · exact Or.inr hne
  · exact Or.inl ((first_factor hx hy hp hne).trans
      (first_factor hy hx (hc.eq ▸ hp) (Ne.symm hne)).symm)

#print axioms Edge.share
#print axioms Edge.comm_orth

end HS.AlmostSimple.BinaryGeometry
