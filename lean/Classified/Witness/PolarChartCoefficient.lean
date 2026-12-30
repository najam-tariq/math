module

public import Witness.PolarChartLift

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v x : V} {p : ℕ} [CharP K p] {f : MulAut (P B)}

theorem chart_coeff (hp : Odd p) (hf : FixRoot B f v)
    (g : sp B) (hg : g.val v=v) (hx : B.pair v x=1)
    (ha : ∀ y, B.pair v y=1 → Along B f y (g.val y))
    (a : K) : f (root B x a) = root B (g.val x) a := by
  by_cases h0 : a=0
  · rw [h0,root_zero,root_zero,map_one]
  obtain ⟨b,hb⟩ := ha x hx a
  let y := x-a⁻¹ • v
  have hy : B.pair v y=1 := by simp [y,hx,B.alt]
  have h1 : (tr B x a).val v = (-a) • y := by
    rw [tr_apply,skew B x v,hx]
    unfold y
    rw [smul_sub,smul_smul,neg_mul,mul_inv_cancel₀ h0,neg_one_smul]
    simp
    abel
  have ht : root B x a * root B v 1 * (root B x a)⁻¹ = root B y ((-a)^2*1) := by
    have h := root_conj B (tr B x a) v 1
    simp only [h1,root,tr_scale] at h
    exact h
  obtain ⟨c,hc⟩ := ha y hy ((-a)^2*1)
  have he := congrArg f ht
  rw [map_mul,map_mul,map_inv,hb,hf 1,hc] at he
  have hz : root B ((tr B (g.val x) b).val v) 1 = root B (g.val y) c :=
    (root_conj B (tr B (g.val x) b) v 1).symm.trans he
  have hv := first_ne B hx
  obtain ⟨t,_,ht⟩ := root_line B hp ((tr B (g.val x) b).val.map_ne_zero_iff.mpr hv) one_ne_zero hz
  have h2 := g.property v x
  rw [hg,hx] at h2
  rw [tr_apply,skew B _ v,h2,mul_neg_one] at ht
  have h3 := g.property v y
  rw [hg,hy] at h3
  have hh := congrArg (B.pair v) ht
  rw [map_add,B.alt,zero_add,map_smul,map_smul,h2,h3,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
  have hk := congrArg (B.pair (g.val x)) ht
  rw [map_add,map_smul,B.alt,smul_zero,add_zero,skew B _ v,h2,map_smul,g.property x y] at hk
  unfold y at hk
  rw [map_sub,B.alt,map_smul,skew B x v,hx,smul_eq_mul a⁻¹,mul_neg_one,zero_sub,neg_neg,smul_eq_mul,←hh] at hk
  have hab : a=b := by
    have hh := congrArg (fun z => z*a) hk
    try dsimp only at hh
    rw [mul_assoc,inv_mul_cancel₀ h0,mul_one,neg_one_mul,neg_inj] at hh
    exact hh
  exact hb.trans (congrArg (root B (g.val x)) hab.symm)

#print axioms chart_coeff

end
end HS.AlmostSimple.Polar
