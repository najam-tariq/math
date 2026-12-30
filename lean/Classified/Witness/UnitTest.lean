module

public import Witness.UnitDirections

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

def Test {G : Type} [Group G] (s t : G) := ¬Commute s t ∧ Commute t (s*t*s*(s*t)⁻¹)

theorem Test.map {G : Type} [Group G] {s t : G} (h : Test s t) (F : MulAut G) :
    Test (F s) (F t) := by
  refine ⟨fun e => h.1 (F.injective (by rw [map_mul,map_mul,e.eq])),?_⟩
  simpa only [map_mul,map_inv] using h.2.map F

abbrev par (a : Parameter K) : K := a.toAdd.val

theorem par_ne {a : Parameter K} (ha : a≠1) : par a≠0 :=
  fun e => ha (show a.toAdd=0 from Subtype.ext e)

theorem test_iff [Finite K] (h : FieldSize K q) (hn : 3≤n) (hx : lengthSq x=0) (hy : lengthSq y=0)
    {a b : Parameter K} (ha : a≠1) (hb : b≠1) :
    Test (root hx a) (root hy b) ↔ 1+par a*par b*norm (pair x y)=0 := by
  let g := transvection hx a.toAdd * transvection hy b.toAdd
  have he : root hx a * root hy b=π K n g := (map_mul (π K n) (transvection hx a.toAdd) (transvection hy b.toAdd)).symm
  have hp : pair y (g.val *ᵥ x)=pair y x*(1+par a*par b*norm (pair x y)) := by
    unfold g
    rw [act_mul,tr_apply,tr_apply,norm,flip]
    simp only [right_add,right_smul,show pair x x=0 from hx,show pair y y=0 from hy,par]
    ring
  erw [Test,root_comm h hn hx hy ha hb,he,conj_root,root_comm h hn hy _ hb ha,hp]
  constructor
  · rintro ⟨hne,ht⟩
    exact (mul_eq_zero.mp ht).resolve_left (by rw [←flip]; simpa using hne)
  intro ht
  exact ⟨fun e => by simp [e,norm] at ht,by rw [ht,mul_zero]⟩

theorem matching {a : Parameter K} (ha : a≠1) {r : K} (hr : star r=r) (hr0 : r≠0) :
    ∃ b : Parameter K, b≠1 ∧ 1+par a*par b*r=0 := by
  let c := -(par a*r)⁻¹
  have hc : star c= -c := by
    unfold c
    rw [star_neg,star_inv₀,StarMul.star_mul,hr,show star (par a)= -par a from a.toAdd.property,
      mul_neg,mul_comm r,inv_neg,neg_neg]
  let b : Parameter K := Multiplicative.ofAdd ⟨c,hc⟩
  have hh : 1+par a*par b*r=0 := by
    change 1+par a*c*r=0
    rw [mul_right_comm,show c=_ from rfl,mul_neg,mul_inv_cancel₀ (mul_ne_zero (par_ne ha) hr0),
      add_neg_cancel]
  exact ⟨b,fun e => by rw [e,show par (1 : Parameter K)=0 from rfl] at hh; simp at hh,hh⟩

#print axioms test_iff
#print axioms matching

end
end HS.AlmostSimple.Hermitian
