module

public import Witness.UnitPlane
public import Witness.ProjectiveThreeFourBurnside

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ} {v : Vec K n}
abbrev Parameter (K : Type) [Field K] [StarRing K] := Multiplicative (traceZero K)

theorem tr_scale (hv : lengthSq v=0) (g : SU K n) (c : K) (hg : g.val *ᵥ v=c • v)
    (a b : traceZero K) (he : a.val*norm c=b.val) :
    g*transvection hv a*g⁻¹=transvection hv b := by
  apply Subtype.ext
  change g.val*(1+a.val • vecMulVec v (star v))*star g.val=1+b.val • vecMulVec v (star v)
  rw [mul_add,mul_one,add_mul,mem_unitaryGroup_iff.mp g.property.1,mul_smul_comm,
    smul_mul_assoc,mul_vecMulVec,vecMulVec_mul,star_eq_conjTranspose,←star_mulVec,hg,
    star_smul,vecMulVec_smul,smul_vecMulVec,smul_smul,smul_smul]
  rw [mul_assoc,show star c*c=norm c from rfl,he]

theorem norm_ratio [Finite K] (h : FieldSize K q) (a b : Parameter K) (ha : a≠1) (hb : b≠1) :
    ∃ c : K, c≠0 ∧ a.toAdd.val*norm c=b.toAdd.val := by
  have ha0 : a.toAdd.val≠0 := fun e => ha (show a.toAdd=0 from Subtype.ext e)
  have hb0 : b.toAdd.val≠0 := fun e => hb (show b.toAdd=0 from Subtype.ext e)
  obtain ⟨c,hc⟩ := fixed_norm h (a:=b.toAdd.val/a.toAdd.val) (by
    rw [star_div₀,show star b.toAdd.val= -b.toAdd.val from b.toAdd.property,
      show star a.toAdd.val= -a.toAdd.val from a.toAdd.property,neg_div_neg_eq]) (div_ne_zero hb0 ha0)
  exact ⟨c,fun e => div_ne_zero hb0 ha0 (hc.symm.trans ((norm_zero c).mpr e)),
    by rw [hc,mul_div_cancel₀ _ ha0]⟩

theorem degree [Finite K] (h : FieldSize K q) (hn : 3≤n)
    (α : Type) [Finite α] [MulAction (PSU K n) α] [FaithfulSMul (PSU K n) α] :
    q≤Nat.card α := by
  obtain ⟨v,hv,hne,hs⟩ := plane_exists h hn
  have ht : Nat.card (Parameter K)=q := trace_card h
  letI : Nontrivial (Parameter K) := Finite.one_lt_card_iff_nontrivial.mp (ht.symm ▸ h.two)
  rw [←ht]
  apply degree_ge_of_conjugate_subgroup (root hv) (root_inj h hn hv hne)
  intro a b ha hb
  obtain ⟨c,hc,hc'⟩ := norm_ratio h a b ha hb
  obtain ⟨g,hg⟩ := hs c hc
  refine ⟨QuotientGroup.mk' _ g,?_⟩
  have he := congrArg (QuotientGroup.mk' (Subgroup.center (SU K n)))
    (tr_scale hv g c hg a.toAdd b.toAdd hc')
  rw [map_mul,map_mul,map_inv] at he
  exact he

#print axioms degree

end
end HS.AlmostSimple.Hermitian
