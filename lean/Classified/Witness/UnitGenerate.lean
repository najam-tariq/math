module

public import Witness.UnitExtend

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem chart_generate (h : FieldSize K q) (hv : lengthSq v=0) (hne : v≠0)
    (L : Subgroup (PSU K n)) (hc : ∀ x : Vec K n, ∀ hx : lengthSq x=0, pair v x=1 →
      ∀ a, root hx a∈L) (hy : lengthSq y=0) (hy0 : y≠0) (a : Parameter K) : root hy a∈L := by
  have away (z : Vec K n) (hz : lengthSq z=0) (h1 : pair v z≠0) (t : Parameter K) :
      root hz t∈L := by
    obtain ⟨hw,b,he⟩ := root_rescale hz (inv_ne_zero h1) t
    rw [he]
    exact hc _ hw (by rw [right_smul,inv_mul_cancel₀ h1]) b
  by_cases he : pair v y=0
  · obtain ⟨u,hu⟩ := chart_partner h hv hne
    obtain ⟨x,hx,hxy⟩ : ∃ x, On v x ∧ pair x y≠0 := by
      by_contra! hz
      apply hy0
      apply chart_ext h hv hu
      · rw [←flip,he,star_zero,left_zero]
      intro z ht
      rw [←flip,hz z ht,star_zero,left_zero]
    obtain ⟨b,hb⟩ := par_exists h
    let g := transvection hx.1 b.toAdd
    have hg : π K n g∈L := hc x hx.1 hx.2 b
    have ht : pair v (g.val *ᵥ y)≠0 := by
      unfold g
      rw [tr_apply,right_add,right_smul,he,hx.2,zero_add,mul_one]
      exact mul_ne_zero (par_ne hb) hxy
    have hm := away _ ((preserve g y y).trans hy) ht a
    rw [←conj_root g hy] at hm
    exact (L.mul_mem_cancel_left hg).mp ((L.mul_mem_cancel_right (L.inv_mem hg)).mp hm)
  exact away _ hy he a

theorem aut_ext [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n)
    (hv : lengthSq v=0) (hne : v≠0) (F G : MulAut (PSU K n))
    (hc : ∀ x : Vec K n, ∀ hx : lengthSq x=0, pair v x=1 →
      ∀ a, F (root hx a)=G (root hx a)) : F=G := by
  let L := F.toMonoidHom.eqLocus G.toMonoidHom
  obtain ⟨a,ha⟩ := par_exists h
  have he : root hv a ∈ L.normalCore := by
    intro k
    obtain ⟨g,rfl⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _) k
    rw [conj_root]
    exact chart_generate h hv hne L hc _ (act_ne g hne) a
  rcases (inferInstance : L.normalCore.Normal).eq_bot_or_eq_top with ht|ht
  · rw [ht,Subgroup.mem_bot] at he
    exact (ha (root_inj h hn hv hne (he.trans (map_one _).symm))).elim
  apply MulEquiv.ext
  intro z
  exact L.normalCore_le (show z∈L.normalCore by rw [ht]; trivial)

#print axioms aut_ext

end
end HS.AlmostSimple.Hermitian
