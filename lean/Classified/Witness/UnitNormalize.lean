module

public import Witness.UnitFrobenius

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem uniform_scale (h : FieldSize K q) (τ : MulAut (Parameter K))
    (hw : ∀ r : RealPart K, ∃ s : K, ∀ b, par (τ (times r b))=s*par (τ b)) :
    ∃ σ : RingAut K, ∃ c : K, ∀ a, σ (par (τ a))=par a*norm c := by
  obtain ⟨a,ha⟩ := par_exists h
  obtain ⟨φ,hφ⟩ := ratios τ a ha hw
  obtain ⟨σ,hσ⟩ := extend_field h φ
  have ht : par (τ a)≠0 := par_ne (fun e => ha (τ.injective (e.trans (map_one τ).symm)))
  have he : star (σ.symm (par (τ a)))= -σ.symm (par (τ a)) := by
    rw [←star_map h,show star (par (τ a))= -par (τ a) from (τ a).toAdd.property,map_neg]
  have hf : star (σ.symm (par (τ a))/par a)=σ.symm (par (τ a))/par a := by
    rw [star_div₀,he,show star (par a)= -par a from a.toAdd.property,neg_div_neg_eq]
  obtain ⟨c,hc⟩ := fixed_norm h hf (div_ne_zero (by simpa using ht) (par_ne ha))
  refine ⟨σ.symm,c,fun b => ?_⟩
  have hr : times (ratio b a) a=b := par_inj (div_mul_cancel₀ (par b) (par_ne ha))
  have hh := hφ (ratio b a) a
  rw [hr,←hσ] at hh
  rw [hh,map_mul,σ.symm_apply_apply,hc]
  change par b / par a * _=_
  ring

theorem normalize (h : FieldSize K q) (hn : 3≤n) (F : MulAut (PSU K n)) :
    ∃ σ : RingAut K, ∃ v u, v≠0 ∧ Aligned (twist h n σ * F) v u := by
  obtain ⟨v,hv,hv0,hs⟩ := plane_exists h hn
  obtain ⟨x,hx,hx0,τ,hτ⟩ := root_image h hn hv hv0 F
  obtain ⟨σ,c,hc⟩ := uniform_scale h τ (weights h hn hv hx hx0 hs hτ)
  refine ⟨σ,v,c • push σ x,hv0,hv,null_smul (push_null h σ hx) c,fun a => ?_⟩
  rw [MulAut.mul_apply,hτ,root_scaled (push_null h σ hx)]
  exact twist_root h σ hx _ _ (hc a)

theorem semilinear [IsSimpleGroup (PSU K n)] (h : FieldSize K q) (hn : 3≤n)
    (F : MulAut (PSU K n)) :
    ∃ σ : RingAut K, twist h n σ * F∈(unitAction K n).range := by
  obtain ⟨σ,v,u,hv0,hv⟩ := normalize h hn F
  obtain ⟨ρ,hρ⟩ := matched h hn hv hv0
  exact ⟨ρ*σ,by rw [map_mul,mul_assoc]; exact hρ⟩

#print axioms normalize
#print axioms semilinear

end
end HS.AlmostSimple.Hermitian
