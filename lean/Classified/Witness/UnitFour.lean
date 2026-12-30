module

public import Witness.UnitRotate

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix Finset
variable [CharP K 2]

def rot (i : Fin 4) (b : K) (z : Vec K 4) : Vec K 4 := fun j => if j=i then z j else b*z j

omit [CharP K 2] in
theorem rot_pair (i : Fin 4) (b : K) (z : Vec K 4) :
    pair z (rot i b z)=norm (z i)+b*∑ j∈univ.erase i, norm (z j) := by
  unfold pair dotProduct
  rw [←add_sum_erase _ _ (mem_univ i),Finset.mul_sum]
  congr 1
  · simp [norm,rot]
  apply sum_congr rfl
  intro j hj
  simp only [rot,if_neg (mem_erase.mp hj).1,Pi.star_apply,norm]
  ring

theorem odd_three {z : Vec K 4} (hz : z≠0) : ∃ i, (∑ j∈univ.erase i, norm (z j))≠0 := by
  by_contra! he
  let s := ∑ j, norm (z j)
  have hc (i) : norm (z i)=s := by
    unfold s
    rw [←add_sum_erase _ _ (mem_univ i),he i,add_zero]
  have hs : s=0 := by
    have hh : s=∑ _ : Fin 4, s := sum_congr rfl (fun i _ => hc i)
    rw [sum_const,card_univ,Fintype.card_fin,show (4:ℕ)=2+2 from rfl,add_smul,two_smul,
      CharTwo.add_self_eq_zero] at hh
    exact hh
  exact hz (funext fun i => (norm_zero _).mp ((hc i).trans hs))

theorem rot_cross (h : FieldSize K 2) (i : Fin 4) {b : K} (hb : star b≠b)
    (z : Vec K 4) (hi : (∑ j∈univ.erase i, norm (z j))≠0) : cross z (rot i b z)=1 := by
  apply (cross_bit h z _).resolve_left
  intro he
  rw [cross,←flip z,rot_pair,star_add,StarMul.star_mul,norm_fixed,star_sum] at he
  simp_rw [norm_fixed] at he
  have hh := eq_neg_of_add_eq_zero_right he
  rw [CharTwo.neg_eq,add_right_inj,mul_comm _ (star b)] at hh
  exact hb (mul_right_cancel₀ hi hh)

omit [CharP K 2] in
theorem rot_pair_same (i : Fin 4) {b : K} (hb : norm b=1)
    (z w : Vec K 4) : pair (rot i b z) (rot i b w)=pair z w := by
  unfold pair dotProduct
  apply sum_congr rfl
  intro j _
  simp only [Pi.star_apply,rot]
  split
  · rfl
  rw [StarMul.star_mul]
  calc
    _ = star b*b*(star (z j)*w j) := by ring
    _ = _ := by rw [show star b*b=1 from hb,one_mul]

theorem triple [Finite K] (h : FieldSize K 2) {z : Vec K 4} (hz : z≠0) :
    ∃ i b, b≠(0:K) ∧ cross z (rot i b z)=1 ∧ cross z (rot i (star b) z)=1 ∧
      cross (rot i b z) (rot i (star b) z)=1 := by
  obtain ⟨i,hi⟩ := odd_three hz
  obtain ⟨b,hb⟩ := nonfixed h
  have hb0 : b≠0 := by intro e; simp [e] at hb
  have he := rot_cross h i hb z hi
  refine ⟨i,b,hb0,he,rot_cross h i (by rw [star_star]; exact hb.symm) z hi,?_⟩
  have ht : rot i (star b) z=rot i b (rot i b z) := by
    ext j
    simp only [rot,h.conj,pow_two]
    split <;> simp [mul_assoc]
  rw [ht,cross,rot_pair_same i (one_norm h hb0),rot_pair_same i (one_norm h hb0)]
  exact he

#print axioms triple

end
end HS.AlmostSimple.Hermitian
