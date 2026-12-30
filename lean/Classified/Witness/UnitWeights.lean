module

public import Witness.UnitMatched

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

abbrev RealPart (K : Type) [Field K] [StarRing K] := (starRingEnd K).eqLocusField (RingHom.id K)

def times (r : RealPart K) (a : Parameter K) : Parameter K :=
  Multiplicative.ofAdd ⟨r.val*par a,by
    change star _= -_
    rw [StarMul.star_mul,show star r.val=r.val from r.property,
      show star (par a)= -par a from a.toAdd.property,neg_mul,mul_comm]⟩

theorem par_inj : Function.Injective (par (K:=K)) := fun _ _ he =>
  Multiplicative.toAdd.injective (Subtype.ext he)

theorem times_val (r : RealPart K) (a : Parameter K) : par (times r a)=r.val*par a := rfl

def ratio (a b : Parameter K) : RealPart K :=
  ⟨par a/par b,by
    change star _= _
    rw [star_div₀,show star (par a)= -par a from a.toAdd.property,
      show star (par b)= -par b from b.toAdd.property,neg_div_neg_eq]; rfl⟩

variable [Finite K] {F : MulAut (PSU K n)} {τ : MulAut (Parameter K)}

theorem weights (h : FieldSize K q) (hn : 3≤n) (hv : lengthSq v=0) (hx : lengthSq x=0)
    (hx0 : x≠0) (hs : ∀ b : K, b≠0 → ∃ g : SU K n, g.val *ᵥ v=b • v)
    (hf : ∀ a, F (root hv a)=root hx (τ a)) (r : RealPart K) :
    ∃ s : K, ∀ a, par (τ (times r a))=s*par (τ a) := by
  by_cases hr : r.val=0
  · have he (a) : times r a=1 := par_inj (by rw [times_val,hr,zero_mul]; rfl)
    exact ⟨0,fun a => by rw [he,map_one,zero_mul]; rfl⟩
  obtain ⟨c,hc⟩ := fixed_norm h (show star r.val=r.val from r.property) hr
  obtain ⟨g,hg⟩ := hs c (fun e => hr (hc.symm.trans ((norm_zero _).mpr e)))
  obtain ⟨k,hk⟩ := (show Function.Surjective (π K n) from QuotientGroup.mk'_surjective _)
    (F (π K n g))
  have move (a) : π K n k*root hx (τ a)*(π K n k)⁻¹=root hx (τ (times r a)) := by
    have he : π K n g*root hv a*(π K n g)⁻¹=root hv (times r a) := by
      have hh := tr_scale hv g c hg a.toAdd (times r a).toAdd
        (by change par a*norm c=r.val*par a; rw [hc,mul_comm])
      have eq := congrArg (π K n) hh
      rw [map_mul,map_mul,map_inv] at eq
      exact eq
    rw [hk,←hf,←hf,←map_inv,←map_mul,←map_mul,he]
  obtain ⟨a,ha⟩ := par_exists h
  have hu := move a
  rw [conj_root] at hu
  obtain ⟨b,hb⟩ := root_line h hn _ hx
    (fun e => ha (τ.injective (e.trans (map_one _).symm))) (act_ne k hx0) hu
  refine ⟨norm b,fun z => ?_⟩
  have he := move z
  have he' := tr_scale hx k b hb (τ z).toAdd (scaled b (τ z)).toAdd rfl
  have hh : root hx (τ (times r z))=root hx (scaled b (τ z)) := by
    rw [←he]
    have eq := congrArg (π K n) he'
    rw [map_mul,map_mul,map_inv] at eq
    exact eq
  rw [root_inj h hn hx hx0 hh]
  exact mul_comm _ _

#print axioms weights

end
end HS.AlmostSimple.Hermitian
