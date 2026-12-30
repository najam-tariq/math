module

public import Witness.PolarChartCoefficient
public import Witness.SocleOuter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [Finite V] [Finite K] {v : V} {d : ℕ}

theorem chart_generates (hV : Nat.card V=Nat.card K^(2*d))
    (hv : v≠0) (H : Subgroup (sp B)) (hH : ∀ x, B.pair v x=1 → ∀ a, tr B x a∈H) : H=⊤ := by
  have outside (x) (hx : B.pair v x≠0) (a : K) : tr B x a∈H := by
    let t := B.pair v x
    have hh : B.pair v (t⁻¹ • x)=1 := by rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ hx
    have he := hH _ hh (t^2*a)
    rw [tr_scale,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hx)] at he
    exact he
  apply generate B d hV
  intro x a
  by_cases hx : B.pair v x=0
  · by_cases hz : x=0
    · rw [show tr B x a=1 from sp_ext B fun y => by rw [hz]; simp [tr_apply]]
      exact H.one_mem
    obtain ⟨y,hy,hxy⟩ : ∃ y, B.pair v y=1 ∧ B.pair y x≠0 := by
      by_contra! he
      apply hz
      apply chart_ext B hv
      intro y hy
      rw [skew B x y,he y hy,neg_zero,map_zero,LinearMap.zero_apply]
    have hm : B.pair v ((tr B y 1).val x) ≠ 0 := by
      rw [tr_apply,map_add,hx,zero_add,map_smul,hy,smul_eq_mul,one_mul,mul_one]
      exact hxy
    have ht := outside _ hm a
    rw [←conj_tr, H.mul_mem_cancel_right (H.inv_mem (hH y hy 1)),
      H.mul_mem_cancel_left (hH y hy 1)] at ht
    exact ht
  exact outside _ hx a

theorem rigid {p : ℕ} [Fact p.Prime] [CharP K p] (hp : Odd p) (h2 : (2:K)≠0)
    (hd : p ∣ Nat.card V) (hV : Nat.card V=Nat.card K^(2*d))
    (hv : v≠0) (f : MulAut (P B)) (hf : FixRoot B f v) :
    f∈innerAut (P B) := by
  obtain ⟨F,hF,hp'⟩ := chart_exists B hp h2 hd hv hf
  obtain ⟨g,hg,hg'⟩ := extend_chart B hv F (fun x hx => (hF x hx).1) hp'
  let a := MulAut.conj (proj B g)
  let H := (a.toMonoidHom.comp (proj B)).eqLocus (f.toMonoidHom.comp (proj B))
  have ht : H=⊤ := by
    apply chart_generates B hV hv
    intro x hx t
    change proj B g * root B x t * (proj B g)⁻¹=f (root B x t)
    rw [root_conj]
    exact (chart_coeff B hp hf g hg hx (fun y hy => by rw [hg' y hy]; exact (hF y hy).2) t).symm
  refine ⟨proj B g,MulEquiv.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (sp B)) x
  change x∈H
  rw [ht]; exact Subgroup.mem_top _

#print axioms chart_generates
#print axioms rigid

end
end HS.AlmostSimple.Polar
