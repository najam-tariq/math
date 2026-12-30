module

public import Witness.UnitRecognition

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem root_line (h : FieldSize K q) (hn : 3≤n) (hx : lengthSq x=0) (hy : lengthSq y=0)
    {a b : Parameter K} (ha : a≠1) (hne : x≠0) (he : root hx a=root hy b) :
    ∃ c : K, x=c • y := by
  obtain ⟨l,hl,hc,hd⟩ := char_dvd h
  letI : Fact l.Prime := ⟨hl⟩
  letI : CharP K l := hc
  have ht := lift_unique h hn hd (flag_pow l hn (tr_flag hx a.toAdd))
    (flag_pow l hn (tr_flag hy b.toAdd)) he
  obtain ⟨u,hu⟩ := partner hne
  have hh := congrArg (fun g : SU K n => g.val *ᵥ u) ht
  try dsimp only at hh
  rw [tr_apply,tr_apply,hu,mul_one,add_right_inj] at hh
  have ha0 : a.toAdd.val≠0 := fun e => ha (show a.toAdd=0 from Subtype.ext e)
  exact ⟨_,by rw [←inv_smul_smul₀ ha0 x,hh,smul_smul]⟩

omit [Finite K] in
theorem conj_root (g : SU K n) (hx : lengthSq x=0) (a : Parameter K) :
    π K n g * root hx a * (π K n g)⁻¹ =
      root (v:=g.val *ᵥ x) ((preserve g x x).trans hx) a := by
  change π K n g * π K n (transvection hx _) * (π K n g)⁻¹=π K n (transvection _ _)
  rw [←map_inv,←map_mul,←map_mul]
  apply congrArg (π K n)
  apply Subtype.ext
  change g.val*(1+a.toAdd.val • vecMulVec x (star x))*star g.val=
    1+a.toAdd.val • vecMulVec (g.val *ᵥ x) (star (g.val *ᵥ x))
  rw [mul_add,mul_one,add_mul,mem_unitaryGroup_iff.mp g.property.1,mul_smul_comm,
    smul_mul_assoc,mul_vecMulVec,vecMulVec_mul,star_eq_conjTranspose,star_mulVec]

theorem root_comm (h : FieldSize K q) (hn : 3≤n) (hx : lengthSq x=0) (hy : lengthSq y=0)
    {a b : Parameter K} (ha : a≠1) (hb : b≠1) :
    Commute (root hx a) (root hy b) ↔ pair x y=0 := by
  let g := transvection hx a.toAdd
  change Commute (π K n g) (root hy b) ↔ _
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul,conj_root]
  constructor
  · intro he
    by_contra hxy
    have hx0 : x≠0 := fun e => hxy (by simp [e])
    have hy0 : y≠0 := fun e => hxy (by simp [e])
    obtain ⟨c,hc⟩ := root_line h hn _ hy hb (act_ne g hy0) he
    have hh := preserve g x y
    have hg : g.val *ᵥ x=x := tr_fix hx _
    rw [hg,hc,right_smul] at hh
    have h1 : c=1 := mul_right_cancel₀ hxy (hh.trans (one_mul _).symm)
    unfold g at hc
    rw [h1,one_smul,tr_apply,add_eq_left] at hc
    have ha0 : a.toAdd.val≠0 := fun e => ha (show a.toAdd=0 from Subtype.ext e)
    exact smul_ne_zero (mul_ne_zero ha0 hxy) hx0 hc
  intro he
  have hh : g.val *ᵥ y=y := by unfold g; rw [tr_apply,he,mul_zero,zero_smul,add_zero]
  have eqr {r s : Vec K n} (he : r=s) (hr : lengthSq r=0) (hs : lengthSq s=0) :
      root hr b=root hs b := by subst s; rfl
  exact eqr hh _ _

#print axioms root_comm
#print axioms root_line
#print axioms conj_root

end
end HS.AlmostSimple.Hermitian
