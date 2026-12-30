module

public import Witness.UnitTransvection

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}

theorem adjust_move {x y : Vec K n} (g : U K n) (he : g.val *ᵥ x=y)
    (i : Fin n) (hi : y i=0) : (adjust g i).val *ᵥ x=y := by
  change (diagonal (fun r => if r=i then star g.val.det else 1) * g.val) *ᵥ x=y
  rw [←mulVec_mulVec,he]
  ext j
  rw [mulVec_diagonal]
  by_cases e : j=i
  · rw [e,hi,mul_zero]
  rw [if_neg e,one_mul]

theorem scale_plane {x y : Vec K n} (hx : lengthSq x=0) (hy : lengthSq y=0)
    (h : star y ⬝ᵥ x=1) {i j : Fin n} (hi : x i=0) (hj : y j=0)
    {b : K} (hb : b≠0) : ∃ g : SU K n, g.val *ᵥ x=b • x := by
  have hz : lengthSq (b • x)=0 := by
    rw [lengthSq,star_smul,smul_dotProduct,dotProduct_smul,show star x ⬝ᵥ x=0 from hx,smul_zero,smul_zero]
  obtain ⟨g,hg⟩ := reflect_equal (star_zero K) hx hy (by rw [h]; exact one_ne_zero)
  obtain ⟨k,hk⟩ := reflect_equal (star_zero K) hy hz (by
    rw [star_smul,smul_dotProduct,star_dotProduct x y,h,star_one,smul_eq_mul,mul_one]
    simpa using hb)
  refine ⟨adjust k i * adjust g j,?_⟩
  change ((adjust k i).val*(adjust g j).val) *ᵥ x=_
  rw [←mulVec_mulVec,adjust_move g hg j hj,adjust_move k hk i (by simp [hi])]

theorem plane_exists [Finite K] (h : FieldSize K q) (hn : 3≤n) :
    ∃ x : Vec K n, lengthSq x=0 ∧ x≠0 ∧ ∀ b : K, b≠0 → ∃ g : SU K n, g.val *ᵥ x=b • x := by
  obtain ⟨b,hb⟩ := fixed_norm h (a:=-1) (by simp) (by simp)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤n by omega)
  let i : Fin (m+1) := 0
  let j : Fin (m+1) := ⟨1,by omega⟩
  have hij : i≠j := by simp [i,j]
  let z (r : Fin (m+1)) : Vec K (m+2) := Fin.cons 1 (Pi.single r b)
  have hz (r) : lengthSq (z r)=0 := by
    rw [split_len]
    simp only [z,Fin.tail_cons,Fin.cons_zero,lengthSq,dotProduct_single,Pi.star_apply,
      Pi.single_eq_same]
    change norm (1:K)+norm b=0
    rw [hb]; simp [norm]
  refine ⟨z i,hz i,fun he => one_ne_zero (α:=K) (by simpa [z] using congrFun he 0),
    fun t ht => scale_plane (hz i) (hz j) ?_ (i:=j.succ) ?_ (j:=i.succ) ?_ ht⟩
  · simp [z,dotProduct,Fin.sum_univ_succ,Pi.single_apply,hij]
  · simp [z,Ne.symm hij]
  · simp [z,hij]

#print axioms plane_exists

end
end HS.AlmostSimple.Hermitian
