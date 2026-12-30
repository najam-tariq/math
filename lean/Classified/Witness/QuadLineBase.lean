module

public import Witness.QuadPrimary

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

theorem scaled_push (a c : K) (x : E) :
    shear (plane Q) (c • left K E) (a,0,x)=push Q (c • x) := by
  apply ortho_ext
  intro v
  rw [shear_apply _ (by rw [QuadraticMap.map_smul,left_zero,smul_zero])
    (by rw [polar_smul_left,left_pair]; exact smul_zero _),shift,polar_smul_left,left_pair,push_eval]
  ext <;> simp [left,plane_eval,plane_pair,smul_eq_mul,QuadraticMap.map_smul]
  · ring
  module

theorem push_line (g : orth (plane Q)) {c : K} (he : g.val (left K E)=c • left K E) (x : E) :
    ∃ y, g*push Q x*g⁻¹=push Q y := by
  have hc : c≠0 := by
    intro h0
    have hz : left K E=0 := g.val.map_eq_zero_iff.mp (by rw [he,h0,zero_smul])
    exact one_ne_zero (α:=K) (congrArg Prod.fst hz)
  have ht := preserve _ g (left K E) (mid K x)
  rw [he,polar_smul_left,left_pair,left_pair,smul_eq_mul] at ht
  let v := g.val (mid K x)
  have hv : v.2.1=0 := (mul_eq_zero.mp ht).resolve_left hc
  refine ⟨c • v.2.2,?_⟩
  rw [push,shear_conj _ _ (left_zero Q) (by simp [mid]),he,
    show g.val (mid K x)=(v.1,0,v.2.2) from Prod.ext rfl (Prod.ext hv rfl),scaled_push]

theorem point_line (h : TwoPairs Q) (g : Omega (plane Q))
    (he : ∃ c : K, g.val.val (left K E)=c • left K E) :
    ∀ a∈pointGroup Q h, bar _ g*a*(bar _ g)⁻¹∈pointGroup Q h := by
  obtain ⟨c,he⟩ := he
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := push_line Q g.val he x.toAdd
  refine ⟨Multiplicative.ofAdd y,?_⟩
  change bar _ _=bar _ g*bar _ _*(bar _ g)⁻¹
  rw [←map_inv,←map_mul,←map_mul]
  exact congrArg (bar _) (Subtype.ext hy.symm)

abbrev tr (h : TwoPairs Q) (x : E) := pointMap Q h (Multiplicative.ofAdd x)

theorem tr_conj (h : TwoPairs Q) (g : Omega (plane Q))
    (he : g.val.val (left K E)=left K E) (x : E) :
    bar _ g*tr Q h x*(bar _ g)⁻¹=tr Q h (g.val.val (mid K x)).2.2 ∧
    Q (g.val.val (mid K x)).2.2=Q x := by
  have ht := preserve _ g.val (left K E) (mid K x)
  rw [he,left_pair,left_pair] at ht
  let v := g.val.val (mid K x)
  have hv : v.2.1=0 := ht
  refine ⟨?_,?_⟩
  · change bar _ g*bar _ _*(bar _ g)⁻¹=bar _ _
    rw [←map_inv,←map_mul,←map_mul]
    apply congrArg (bar _)
    apply Subtype.ext
    change g.val*push Q x*g.val⁻¹=push Q v.2.2
    rw [push,shear_conj _ _ (left_zero Q) (by simp [mid]),he,
      show g.val.val (mid K x)=(v.1,0,v.2.2) from Prod.ext rfl (Prod.ext hv rfl)]
    simpa using scaled_push Q v.1 1 v.2.2
  have hz := g.val.property (mid K x)
  rw [plane_eval,hv,mul_zero,zero_add,mid_eval] at hz
  exact hz

#print axioms point_line
#print axioms tr_conj

theorem singular_generate (h : TwoPairs Q) (B : E → Prop) (hz : ∀ v, Q v=0 → B v)
    (hs : ∀ x y, B x → B y → B (x-y)) (x : E) : B x := by
  obtain ⟨u,b,_,_,hu,hb,hp,_⟩ := h
  have step (v : E) (hv : polar Q u v≠0) : B v := by
    let c := -Q v / polar Q u v
    have ht : Q (v+c • u)=0 := by
      rw [QuadraticMap.map_add Q,QuadraticMap.map_smul,hu,smul_zero,add_zero,polar_smul_right,
        polar_comm Q v u,smul_eq_mul,show c=_ from rfl,div_mul_cancel₀ _ hv,add_neg_cancel]
    simpa using hs _ _ (hz _ ht) (hz (c • u) (by rw [QuadraticMap.map_smul,hu,smul_zero]))
  by_cases he : polar Q u x=0
  · simpa using hs _ _ (step (x+b) (by rw [polar_add_right,he,hp,zero_add]; exact one_ne_zero))
      (hz _ hb)
  exact step x he

#print axioms singular_generate

theorem stable_conj {G : Type} [Group G] [Finite G] (F : MulAut G) (X : Set G)
    (hx : ∀ x∈X, F x∈X) (U : Subgroup G)
    (hu : ∀ x∈X, ∀ a∈U, x*a*x⁻¹∈U) :
    ∀ x∈X, ∀ a∈U.map F.toMonoidHom, x*a*x⁻¹∈U.map F.toMonoidHom := by
  let f : X → X := fun x => ⟨F x.val,hx _ x.property⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (F.injective (congrArg Subtype.val he))
  intro x hy
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hi ⟨x,hy⟩
  have hb' : F b.val=x := congrArg Subtype.val hb
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨_,hu b.val b.property a ha,?_⟩
  change F _=x*F _*x⁻¹
  rw [map_mul,map_mul,map_inv,hb']

theorem fixed_label {G D : Type} [Group G] [Finite D] {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) (hp : IsPGroup p P) (hd : p ∣ Nat.card D)
    (f : D → G) (hi : Function.Injective f) (z : D) (hz : f z=1)
    (hs : ∀ g∈P, ∀ x, ∃ y, g*f x*g⁻¹=f y) :
    ∃ x : D, x≠z ∧ ∀ g∈P, g*f x*g⁻¹=f x := by
  choose a ha using (fun g : P => hs g.val g.property)
  letI : MulAction P D := {
    smul := a
    one_smul := fun x => hi (by change f (a 1 x)=_; rw [←ha]; simp)
    mul_smul := fun g k x => hi (by
      change f (a (g*k) x)=f (a g (a k x))
      rw [←ha,←ha,←ha,Subgroup.coe_mul]
      group) }
  have hh : z∈MulAction.fixedPoints P D := fun g => hi (by
    change f (a g z)=_
    rw [←ha,hz,mul_one,mul_inv_cancel])
  obtain ⟨x,hx,hx0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hd hh
  exact ⟨x,Ne.symm hx0,fun g hg => (ha ⟨g,hg⟩ x).trans (congrArg f (hx ⟨g,hg⟩))⟩

#print axioms stable_conj
#print axioms fixed_label

end
end HS.AlmostSimple.Quadratic
