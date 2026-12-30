module

public import Witness.UnitNormalize

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K] [IsSimpleGroup (PSU K n)]

theorem unit_normal (h : FieldSize K q) (hn : 3≤n) : (unitAction K n).range.Normal := by
  constructor
  rintro _ ⟨g,rfl⟩ F
  obtain ⟨σ,k,hk⟩ := semilinear h hn F
  have he : F=twist h n σ⁻¹*unitAction K n k := by rw [hk,map_inv,inv_mul_cancel_left]
  refine ⟨twistU h σ⁻¹ (k*g*k⁻¹),?_⟩
  rw [he,←mul_inv_cancel_right (unitAction K n (twistU h σ⁻¹ (k*g*k⁻¹))) (twist h n σ⁻¹),
    ←twist_unit,map_mul (unitAction K n),map_mul (unitAction K n),map_inv (unitAction K n)]
  group

theorem twist_surj (h : FieldSize K q) (hn : 3≤n)
    [(unitAction K n).range.Normal] :
    Function.Surjective ((QuotientGroup.mk' (unitAction K n).range).comp (twist h n)) := by
  intro z
  obtain ⟨F,rfl⟩ := QuotientGroup.mk'_surjective (unitAction K n).range z
  obtain ⟨σ,hσ⟩ := semilinear h hn F
  refine ⟨σ⁻¹,?_⟩
  rw [MonoidHom.comp_apply,map_inv]
  apply QuotientGroup.eq.mpr
  rw [inv_inv]
  exact hσ

theorem field_index (h : FieldSize K q) (hn : 3≤n) :
    (unitAction K n).range.index ∣ Nat.card (RingAut K) := by
  letI := unit_normal h hn
  exact Subgroup.card_dvd_of_surjective (twist_surj h hn)

#print axioms field_index

end
end HS.AlmostSimple.Hermitian
