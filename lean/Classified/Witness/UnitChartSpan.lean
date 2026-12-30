module

public import Witness.UnitSeparate

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def On (v x : Vec K n) := lengthSq x=0 ∧ pair v x=1

theorem make_chart [Finite K] (h : FieldSize K q) (hv : lengthSq v=0)
    (hx : pair v x=1) : ∃ a : K, On v (x+a • v) := by
  obtain ⟨a,ha⟩ := trace_surj h (a:= -pair x x) (by rw [star_neg,flip])
  have hy : pair x v=1 := by rw [←flip,hx,star_one]
  have hv' : pair v v=0 := hv
  refine ⟨a,?_,by simp [hv',hx]⟩
  change pair _ _=0
  simp only [right_add,left_add,left_smul,right_smul,hv',hx,hy,mul_zero,add_zero,mul_one]
  linear_combination ha

theorem cover_chart [Finite K] (h : FieldSize K q) (hv : lengthSq v=0)
    (hu : On v u) (x : Vec K n) : ∃ a b : K, On v (x+a • u+b • v) := by
  let t := 1-pair v x
  obtain ⟨b,hb⟩ := make_chart h hv (x:=x+t • u) (by
    rw [right_add,right_smul,hu.2,mul_one,show t=1-pair v x from rfl,add_sub_cancel])
  exact ⟨t,b,hb⟩

theorem chart_partner [Finite K] (h : FieldSize K q) (hv : lengthSq v=0)
    (hne : v≠0) : ∃ r, On v r := by
  obtain ⟨u,hu⟩ := partner hne
  obtain ⟨a,ha⟩ := make_chart h hv hu
  exact ⟨_,ha⟩

theorem chart_ext [Finite K] (h : FieldSize K q) (hv : lengthSq v=0) (hu : On v u)
    (h1 : pair x v=pair y v) (h2 : ∀ z, On v z → pair x z=pair y z) : x=y := by
  apply pair_ext
  intro z
  obtain ⟨a,b,he⟩ := cover_chart h hv hu z
  have hh := h2 _ he
  simpa only [right_add,right_smul,h1,h2 _ hu,add_left_inj] using hh

#print axioms chart_ext

end
end HS.AlmostSimple.Hermitian
