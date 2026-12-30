module

public import Witness.PolarLines

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v x y : V} {f : MulAut (P B)}

def FixRoot (f : MulAut (P B)) (v : V) := ∀ a, f (root B v a)=root B v a

theorem second_ne (h : B.pair v x=1) : x≠0 := by intro e; simp [e] at h

theorem shift_line (hf : FixRoot B f v) (hx : B.pair v x=1) (hy : B.pair v y=1)
    (he : Along B f x y) (t : K) : Along B f (x+t • v) (y+t • v) := by
  have hm (w : V) (hw : B.pair v w=1) (a : K) :
      root B (w+t • v) a=root B v t * root B w a * (root B v t)⁻¹ := by
    have h := root_conj B (tr B v t) w a
    rw [tr_apply,hw,mul_one] at h
    exact h.symm
  intro a
  obtain ⟨b,hb⟩ := he a
  exact ⟨b,by rw [hm _ hx,hm _ hy,map_mul,map_mul,map_inv,hf t,hb]⟩

variable {p : ℕ} [CharP K p]

theorem chart_pair (hp : Odd p) (hf : FixRoot B f v)
    {r s : V} (hx : B.pair v x=1) (hy : B.pair v y=1)
    (hr : B.pair v r=1) (hs : B.pair v s=1) (h : Along B f x r) (k : Along B f y s) :
    B.pair r s=B.pair x y := by
  let t := -(B.pair x y)
  have hx' : B.pair v (x+t • v)=1 := by rw [map_add,map_smul,B.alt,smul_zero,add_zero,hx]
  have hz : B.pair (x+t • v) y=0 := by
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,hy,smul_eq_mul,mul_one]
    exact add_neg_cancel _
  have hh := (along_pair B hp (second_ne B hx') (second_ne B hy)
    (shift_line B hf hx hr h t) k).mp hz
  rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,hs,smul_eq_mul,mul_one] at hh
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hh)

theorem chart_exists [Finite V] [Fact p.Prime] (hp : Odd p) (h2 : (2:K)≠0)
    (hd : p ∣ Nat.card V) (hv : v≠0) (hf : FixRoot B f v) :
    ∃ F : V → V, (∀ x, B.pair v x=1 → B.pair v (F x)=1 ∧ Along B f x (F x)) ∧
      ∀ x y, B.pair v x=1 → B.pair v y=1 → B.pair (F x) (F y)=B.pair x y := by
  classical
  have chooseLine (x : V) : ∃ y, B.pair v x=1 → B.pair v y=1 ∧ Along B f x y := by
    by_cases hx : B.pair v x=1
    · obtain ⟨z,hz,he⟩ := root_image B hp h2 hd f (second_ne B hx)
      have h0 : B.pair v z≠0 := by
        intro hw
        have hv' : Along B f v v := fun a => ⟨a,hf a⟩
        exact one_ne_zero (hx.symm.trans ((along_pair B hp hv (second_ne B hx) hv' he).mpr hw))
      refine ⟨(B.pair v z)⁻¹ • z,fun _ => ⟨?_,?_⟩⟩
      · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h0]
      · simpa only [one_smul] using along_scale B (s:=(1:K)) (inv_ne_zero h0) he
    exact ⟨0,fun h => (hx h).elim⟩
  choose F hF using chooseLine
  exact ⟨F,hF,fun x y hx hy =>
    chart_pair B hp hf hx hy (hF x hx).1 (hF y hy).1 (hF x hx).2 (hF y hy).2⟩

omit [CharP K p] in
theorem chart_ext (hv : v≠0) (h : ∀ z, B.pair v z=1 → B.pair x z=B.pair y z) : x=y := by
  obtain ⟨u,hu⟩ := partner B hv
  apply sub_eq_zero.mp
  apply B.nondeg
  intro z
  have hh := h (z+(1-B.pair v z) • u) (by
    rw [map_add,map_smul,hu,smul_eq_mul,mul_one,add_sub_cancel])
  rw [map_add,map_add,map_smul,map_smul,h u hu,add_left_inj] at hh
  rw [map_sub,LinearMap.sub_apply,hh,sub_self]

#print axioms chart_exists
#print axioms chart_ext

end
end HS.AlmostSimple.Polar
