module

public import Witness.PolarRigid
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {p : ℕ} [CharP K p] {v w : V}
    {f : MulAut (P B)} {φ : K → K}

def Coeff (f : MulAut (P B)) (v w : V) (φ : K → K) :=
  ∀ t : K, f (root B v t)=root B w (φ t)

theorem root_add (x : V) (a b : K) : root B x (a+b)=root B x a*root B x b := by
  rw [root,tr_add,map_mul]; rfl

theorem Coeff.inj (hp : Odd p) (hv : v≠0) (h : Coeff B f v w φ) :
    Function.Injective φ := by
  intro a b he
  exact root_inj B hp hv (f.injective (by rw [h a,h b,he]))

theorem Coeff.add (hp : Odd p) (hw : w≠0) (h : Coeff B f v w φ) (a b : K) :
    φ (a+b)=φ a+φ b := by
  apply root_inj B hp hw
  rw [←h (a+b),root_add,map_mul,h a,h b,root_add]

theorem Coeff.nonzero (hp : Odd p) (hv : v≠0) (h : Coeff B f v w φ) : φ 1≠0 := by
  intro he
  exact root_ne B hp hv one_ne_zero (f.injective (by rw [h 1,he,root_zero,map_one]))

theorem Coeff.squares (hp : Odd p) (hv : v≠0) (hw : w≠0)
    (h : Coeff B f v w φ) (a t : K) :
    φ (a^2*t)*φ 1=φ (a^2)*φ t := by
  by_cases ha : a=0
  · have h0 := Coeff.add B hp hw h 0 0
    have hz : φ 0=0 := by simpa using h0.symm
    simp [ha,hz]
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hv (smul_ne_zero ha hv)
  obtain ⟨k,hk⟩ := (show Function.Surjective (proj B) from QuotientGroup.mk'_surjective _) (f (proj B g))
  have he (u : K) : root B (k.val w) (φ u)=root B w (φ (a^2*u)) := by
    have ht : proj B g * root B v u * (proj B g)⁻¹=root B v (a^2*u) := by
      rw [root_conj,hg,root,tr_scale]; rfl
    have hm := congrArg f ht
    rw [map_mul,map_mul,map_inv,h u,h _,←hk,root_conj] at hm
    exact hm
  obtain ⟨b,_,hb⟩ := root_line B hp (k.val.map_ne_zero_iff.mpr hw) (Coeff.nonzero B hp hv h) (he 1)
  have hr (u : K) : b^2*φ u=φ (a^2*u) := by
    apply root_inj B hp hw
    have hh := he u
    rw [hb,root,tr_scale] at hh
    exact hh
  have h1 := hr 1
  rw [mul_one] at h1
  rw [←hr,←h1]
  ring

theorem Coeff.mult (hp : Odd p) (h2 : (2:K)≠0) (hv : v≠0) (hw : w≠0)
    (h : Coeff B f v w φ) (a t : K) :
    φ (a*t)*φ 1=φ a*φ t := by
  let x := (a+1)/2
  let y := (a-1)/2
  have he : a+y^2=x^2 := by unfold x y; field_simp; ring
  have hh := Coeff.squares B hp hv hw h x t
  rw [←he,add_mul,Coeff.add B hp hw h,Coeff.add B hp hw h,add_mul,add_mul,
    Coeff.squares B hp hv hw h y t,add_left_inj] at hh
  exact hh

theorem Coeff.std [Finite K] (hp : Odd p) (h2 : (2:K)≠0) (hv : v≠0) (hw : w≠0)
    (h : Coeff B f v w φ) : ∃ σ : RingAut K, ∀ t, φ t=φ 1*σ t := by
  let s := fun t => φ t / φ 1
  have hn := Coeff.nonzero B hp hv h
  have hi : Function.Injective s :=
    fun _ _ he => Coeff.inj B hp hv h ((div_left_inj' hn).mp he)
  have hadd (a b : K) : s (a+b)=s a+s b := by
    unfold s; rw [Coeff.add B hp hw h,add_div]
  have hmul (a b : K) : s (a*b)=s a*s b := by
    unfold s; field_simp; exact Coeff.mult B hp h2 hv hw h a b
  let σ : RingAut K := { Equiv.ofBijective s ((Nat.bijective_iff_injective_and_card s).mpr
    ⟨hi,rfl⟩) with map_add' := hadd,map_mul' := hmul }
  exact ⟨σ,fun t => (mul_div_cancel₀ (φ t) hn).symm⟩

#print axioms Coeff.std

end
end HS.AlmostSimple.Polar
