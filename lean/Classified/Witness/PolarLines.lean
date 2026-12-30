module

public import Witness.PolarRootOrbit

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {x y z v : V} {p : ℕ} [CharP K p]

theorem root_zero (x : V) : root B x 0=1 := by rw [root,tr_zero,map_one]

theorem root_ne (hp : Odd p) (hx : x≠0) {a : K} (ha : a≠0) : root B x a≠1 :=
  fun he => ha (root_inj B hp hx (he.trans (root_zero B x).symm))

theorem root_line (hp : Odd p) {a b : K} (hx : x≠0) (ha : a≠0)
    (he : root B x a=root B y b) : ∃ t : K, t≠0 ∧ x=t • y :=
  tr_vector B ha hx (proj_unique B hp (tr_char B _ _ _) (tr_char B _ _ _) he)

theorem root_comm (hp : Odd p) {a b : K} (ha : a≠0) (hb : b≠0) :
    Commute (root B x a) (root B y b) ↔ B.pair x y=0 := by
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul]
  change proj B (tr B x a)*_*(proj B (tr B x a))⁻¹=_ ↔ _
  rw [root_conj,tr_apply]
  constructor
  · intro he
    by_cases hy : y=0
    · simp [hy]
    obtain ⟨t,ht0,ht⟩ := root_line B hp hy hb he.symm
    by_contra hn
    have he' := congrArg (B.pair y) ht
    simp only [map_smul,smul_eq_mul,map_add,B.alt,skew B y x,zero_add] at he'
    exact (mul_ne_zero ht0 (mul_ne_zero (mul_ne_zero ha hn) (neg_ne_zero.mpr hn))) he'.symm
  · intro he
    rw [he,mul_zero,zero_smul,add_zero]

def Along (f : MulAut (P B)) (x y : V) : Prop :=
  ∀ a : K, ∃ b, f (root B x a)=root B y b

variable {f : MulAut (P B)}

omit [CharP K p] in
theorem along_scale {s t : K} (ht : t≠0) (h : Along B f x y) :
    Along B f (s • x) (t • y) := by
  intro a
  obtain ⟨b,hb⟩ := h (s^2*a)
  refine ⟨b/t^2,?_⟩
  rw [root,tr_scale,root,tr_scale,mul_div_cancel₀ _ (pow_ne_zero _ ht)]
  exact hb

theorem along_pair (hp : Odd p) {x' y' : V} (hx : x≠0) (hy : y≠0)
    (h : Along B f x x') (k : Along B f y y') :
    B.pair x y=0 ↔ B.pair x' y'=0 := by
  obtain ⟨a,ha⟩ := h 1
  obtain ⟨b,hb⟩ := k 1
  have h1 : a≠0 := fun e => root_ne B hp hx one_ne_zero
    (f.injective (by rw [ha,e,root_zero,map_one]))
  have h2 : b≠0 := fun e => root_ne B hp hy one_ne_zero
    (f.injective (by rw [hb,e,root_zero,map_one]))
  rw [←root_comm B (x:=x') (y:=y') hp h1 h2,←ha,←hb,←root_comm B hp (one_ne_zero (α:=K)) one_ne_zero]
  exact ⟨fun hh => hh.map f,fun hh => f.injective (by rw [map_mul,map_mul,hh.eq])⟩

theorem along_unique (hp : Odd p) (hx : x≠0) (hy : B.pair v y=1) (hz : B.pair v z=1)
    (h : Along B f x y) (k : Along B f x z) : y=z := by
  obtain ⟨a,ha⟩ := h 1
  obtain ⟨b,hb⟩ := k 1
  have h1 : a≠0 := fun e => root_ne B hp hx one_ne_zero
    (f.injective (by rw [ha,e,root_zero,map_one]))
  have hy' : y≠0 := by intro e; simp [e] at hy
  obtain ⟨t,_,ht⟩ := root_line B hp hy' h1 (ha.symm.trans hb)
  rw [ht,map_smul,hz,smul_eq_mul,mul_one] at hy
  rwa [hy,one_smul] at ht

#print axioms root_comm
#print axioms along_unique

end
end HS.AlmostSimple.Polar
