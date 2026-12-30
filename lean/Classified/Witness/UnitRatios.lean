module

public import Witness.UnitWeights

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

theorem ratios [Finite K] (τ : MulAut (Parameter K)) (a : Parameter K) (ha : a≠1)
    (hw : ∀ r : RealPart K, ∃ s : K, ∀ b, par (τ (times r b))=s*par (τ b)) :
    ∃ φ : RingAut (RealPart K), ∀ r : RealPart K, ∀ b, par (τ (times r b))=(φ r).val*par (τ b) := by
  let f := fun r : RealPart K => ratio (τ (times r a)) (τ a)
  have hn := par_ne (a:=τ a) (fun e => ha (τ.injective (e.trans (map_one _).symm)))
  have spec (r : RealPart K) (b) : par (τ (times r b))=(f r).val*par (τ b) := by
    obtain ⟨s,hs⟩ := hw r
    change _=par (τ (times r a))/par (τ a)*_
    rw [hs,hs,mul_div_cancel_right₀ _ hn]
  have hi : Function.Injective f := by
    intro x y e
    have hh : τ (times x a)=τ (times y a) := par_inj (by rw [spec,spec,e])
    exact Subtype.ext (mul_right_cancel₀ (par_ne ha) (congrArg par (τ.injective hh)))
  refine ⟨{ Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩) with
    map_mul' := ?_, map_add' := ?_ },spec⟩
  · intro r s
    apply Subtype.ext
    change (f (r*s)).val=(f r).val*(f s).val
    apply mul_right_cancel₀ hn
    have he : times (r*s) a=times r (times s a) := par_inj (mul_assoc r.val s.val (par a))
    rw [←spec,he,spec,spec,mul_assoc]
  intro r s
  apply Subtype.ext
  change (f (r+s)).val=(f r).val+(f s).val
  apply mul_right_cancel₀ hn
  have he : times (r+s) a=times r a*times s a := par_inj (add_mul r.val s.val (par a))
  rw [←spec,he,map_mul,add_mul,←spec,←spec]
  rfl

#print axioms ratios

end
end HS.AlmostSimple.Hermitian
