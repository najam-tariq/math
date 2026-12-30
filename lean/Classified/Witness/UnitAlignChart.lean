module

public import Witness.UnitAligned

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable {F : MulAut (PSU K n)}

theorem root_rescale (hy : lengthSq y=0) {s : K} (hs : s≠0)
    (a : Parameter K) :
    ∃ hy' : lengthSq (s • y)=0, ∃ b, root hy a=root hy' b := by
  have hy' : lengthSq (s • y)=0 := by
    change pair _ _=0
    rw [left_smul,right_smul,show pair y y=0 from hy,mul_zero,mul_zero]
  let d := par a/norm s
  have hd : star d= -d := by
    unfold d
    rw [star_div₀,norm_fixed,show star (par a)= -par a from a.toAdd.property,neg_div]
  let b : Parameter K := Multiplicative.ofAdd ⟨d,hd⟩
  refine ⟨hy',b,congrArg (π K n) (show transvection hy a.toAdd=transvection hy' b.toAdd from ?_)⟩
  apply Subtype.ext
  change 1+par a • vecMulVec y (star y)=1+d • vecMulVec (s • y) (star (s • y))
  rw [star_smul,vecMulVec_smul,smul_vecMulVec,smul_smul,smul_smul,mul_assoc,
    show star s*s=norm s from rfl,show d=_ from rfl,div_mul_cancel₀ _ (norm_ne hs)]

variable [Finite K]

theorem align_one (h : FieldSize K q) (hn : 3≤n) (hv : Aligned F v u)
    (hx : lengthSq x=0) (hy : lengthSq y=0) (h1 : pair v x=1) (h2 : pair u y=1)
    (he : ∀ a, ∃ b, F (root hx a)=root hy b) : Aligned F x y := by
  refine ⟨hx,hy,fun a => ?_⟩
  by_cases ha : a=1
  · rw [ha,map_one,map_one,map_one]
  obtain ⟨b,hb⟩ := he a
  have hb0 : b≠1 := by
    intro e
    rw [e,map_one] at hb
    have hx0 : x≠0 := by intro e; simp [e] at h1
    exact ha (root_inj h hn hx hx0 (F.injective (by rw [hb,map_one,map_one])))
  obtain ⟨t,ht,hm⟩ := matching ha (star_one K) one_ne_zero
  have hh := ((test_iff h hn hv.source hx ht ha).mpr (by
    rw [h1,show norm (1:K)=1 by simp [norm],mul_comm (par t)]
    exact hm)).map F
  rw [hv.param,hb,test_iff h hn hv.target hy ht hb0,h2,show norm (1:K)=1 by simp [norm],
    mul_one] at hh
  rw [mul_one,mul_comm (par a)] at hm
  have heq : par b=par a := mul_left_cancel₀ (par_ne ht) (add_left_cancel (hh.trans hm.symm))
  exact hb.trans (congrArg (root hy) (show b.toAdd=a.toAdd from Subtype.ext heq))

theorem aligned_chart (h : FieldSize K q) (hn : 3≤n) (hv : Aligned F v u)
    (hx : lengthSq x=0) (h1 : pair v x=1) :
    ∃ y, Aligned F x y ∧ pair u y=1 := by
  obtain ⟨z,hz,_,σ,hσ⟩ := root_image h hn hx (by intro e; simp [e] at h1) F
  obtain ⟨a,ha⟩ := par_exists h
  have he : pair u z≠0 := by
    intro ht
    have ha' : σ a≠1 := fun e => ha (σ.injective (e.trans (map_one σ).symm))
    have hc := (root_comm h hn hv.target hz ha ha').mpr ht
    rw [←hv.param,←hσ,commute_iff_eq,←map_mul,←map_mul,F.injective.eq_iff,←commute_iff_eq,
      root_comm h hn hv.source hx ha ha] at hc
    exact one_ne_zero (h1.symm.trans hc)
  let c := (pair u z)⁻¹
  have hc : c≠0 := inv_ne_zero he
  obtain ⟨hy,_⟩ := root_rescale hz hc a
  have h2 : pair u (c • z)=1 := by rw [right_smul]; exact inv_mul_cancel₀ he
  refine ⟨_,align_one h hn hv hx hy h1 h2 ?_,h2⟩
  intro b
  obtain ⟨_,d,hd⟩ := root_rescale hz hc (σ b)
  exact ⟨d,(hσ b).trans hd⟩

#print axioms aligned_chart

end
end HS.AlmostSimple.Hermitian
