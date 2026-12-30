module

public import Witness.ProjectiveThreeFourCyclicRows

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.PSL34

abbrev cycle (a : SL3) : Subgroup Projective3 := Subgroup.zpowers (proj a)
abbrev cycleNorm (a : SL3) : Subgroup Projective3 := Subgroup.normalizer (cycle a : Set Projective3)
abbrev liftedNormalizer (a : SL3) : Subgroup SL3 := (cycleNorm a).comap proj

private theorem conjugator_maps_cycle {a : SL3} {g : Projective3} {k : ℕ}
    (h : g*proj a*g⁻¹=(proj a)^k) :
    (cycle a).map (MulAut.conj g).toMonoidHom = cycle a := by
  let f : Projective3 →* Projective3 := (MulAut.conj g).toMonoidHom
  have ha : f (proj a) = (proj a)^k := h
  have hle : (cycle a).map f ≤ cycle a := by
    rw [MonoidHom.map_zpowers,ha,Subgroup.zpowers_le]
    exact (cycle a).pow_mem (Subgroup.mem_zpowers _) _
  have hc : Nat.card ((cycle a).map f)=Nat.card (cycle a) :=
    Subgroup.card_map_of_injective (MulAut.conj g).injective
  exact Subgroup.eq_of_le_of_card_ge hle hc.ge

private theorem conjugator_mem_normalizer {a : SL3} {g : Projective3} {k : ℕ}
    (h : g*proj a*g⁻¹=(proj a)^k) : g∈cycleNorm a := by
  have he := conjugator_maps_cycle h
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hh : (MulAut.conj g) x∈(cycle a).map (MulAut.conj g).toMonoidHom :=
      Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    exact he ▸ hh
  · intro hx
    have hh : (MulAut.conj g) x∈(cycle a).map (MulAut.conj g).toMonoidHom := by
      rw [he]
      exact hx
    obtain ⟨y,hy,hxy⟩ := Subgroup.mem_map.mp hh
    exact (MulAut.conj g).injective hxy ▸ hy

private theorem row_lift_mem {p : ℕ} {a : SL3}
    (r : Row p a.val) : rowLift r∈liftedNormalizer a := by
  apply conjugator_mem_normalizer (k:=r.val.1.val)
  rw [←map_mul,←map_inv,←map_mul,←map_pow]
  exact proj_eq_of_raw_scalar (rowLift_conj r)

private def rowToNormalizer {p : ℕ} {a : SL3} (r : Row p a.val) : liftedNormalizer a :=
  ⟨rowLift r,row_lift_mem r⟩

private theorem finite_power_of_normalizer {p : ℕ} {a : SL3}
    (hOrder : orderOf (proj a)=p) (hp : 1<p) (g : liftedNormalizer a) :
    ∃ k : Fin p, k.val≠0 ∧ proj (g.val*a*g.val⁻¹)=(proj a)^k.val := by
  have hg : proj (g.val*a*g.val⁻¹)∈cycle a := by
    rw [map_mul,map_mul,map_inv]
    exact (Subgroup.mem_normalizer_iff.mp g.property (proj a)).mp (Subgroup.mem_zpowers _)
  classical
  have he := mem_zpowers_iff_mem_range_orderOf.mp hg
  rw [hOrder] at he
  obtain ⟨i,hi,hpow⟩ := Finset.mem_image.mp he
  have hi' : i<p := Finset.mem_range.mp hi
  refine ⟨⟨i,hi'⟩,?_,hpow.symm⟩
  intro hz
  have hne : proj a≠1 := by
    intro h
    rw [h,orderOf_one] at hOrder
    omega
  change i=0 at hz
  rw [hz,pow_zero,map_mul,map_mul,map_inv] at hpow
  apply hne
  calc
    proj a=(proj g.val)⁻¹*((proj g.val*proj a*(proj g.val)⁻¹)*proj g.val) := by
      simp [mul_assoc]
    _ = 1 := by rw [←hpow,one_mul,inv_mul_cancel]

private theorem row_toNormalizer_surjective {p : ℕ} {a : SL3} (hA : CompanionShape a.val)
    (hOrder : orderOf (proj a)=p) (hp : 1<p) :
    Function.Surjective (rowToNormalizer (p:=p) (a:=a)) := by
  intro g
  obtain ⟨k,hk,he⟩ := finite_power_of_normalizer hOrder hp g
  rw [←map_pow] at he
  obtain ⟨c,hc⟩ := raw_scalar_of_proj_eq he
  have hEq : g.val.val*a.val=(c • a.val^k.val)*g.val.val := by
    have h := congrArg (fun X : M => X*g.val.val) hc
    change g.val.val*a.val*(g.val⁻¹).val*g.val.val
      =(c • (a^k.val).val)*g.val.val at h
    rw [Matrix.mul_assoc (g.val.val*a.val),show (g.val⁻¹).val*g.val.val=(1:M) by
      change (g.val⁻¹*g.val).val=(1:SL3).val
      rw [inv_mul_cancel],Matrix.mul_one] at h
    rw [←show raw (a^k.val)=(a^k.val).val from rfl,map_pow] at h
    exact h
  let r := (k,c,g.val.val *ᵥ e₀)
  have hr : g.val.val=rowMatrix a.val r := from_first_column hA hEq
  have hrow : RowValid a.val r := by
    refine ⟨hk,hr ▸ g.val.prop,?_⟩
    rw [←hr]
    exact hEq
  exact ⟨⟨r,hrow⟩,Subtype.ext (Subtype.ext hr.symm)⟩

private theorem scalar_smul_inj_of_sl (a : SL3) {s c : K} (h : s • a.val=c • a.val) : s=c := by
  have hn : a.val≠0 := by
    intro hz
    have hd := a.prop
    rw [hz,Matrix.det_zero] at hd <;> try exact inferInstance
    exact zero_ne_one hd
  exact smul_left_injective K hn h

private theorem row_toNormalizer_injective {p : ℕ} {a : SL3}
    (hOrder : orderOf (proj a)=p) :
    Function.Injective (rowToNormalizer (p:=p) (a:=a)) := by
  intro r s hrs
  have h : rowLift r=rowLift s := congrArg Subtype.val hrs
  have hr := proj_eq_of_raw_scalar (rowLift_conj r)
  have hs := proj_eq_of_raw_scalar (rowLift_conj s)
  rw [h] at hr
  have he := hr.symm.trans hs
  rw [map_pow,map_pow] at he
  have hk : r.val.1=s.val.1 := Fin.ext
    (pow_injOn_Iio_orderOf (hOrder.symm ▸ r.val.1.isLt) (hOrder.symm ▸ s.val.1.isLt) he)
  have hp := rowLift_conj r
  rw [h,rowLift_conj s,hk] at hp
  have hc : r.val.2.1=s.val.2.1 := (scalar_smul_inj_of_sl _ hp).symm
  have hv := congrArg (fun g : SL3 => g.val *ᵥ e₀) h
  change rowMatrix a.val r.val *ᵥ e₀=rowMatrix a.val s.val *ᵥ e₀ at hv
  rw [rowMatrix,rowMatrix,cyclic_first_column,cyclic_first_column] at hv
  exact Subtype.ext (Prod.ext hk (Prod.ext hc hv))

/-- The exact raw normalizer is enumerated by a projective power, a
central scalar, and one column of the conjugating matrix. -/
theorem liftedNormalizer_card_of_rows {p : ℕ} {a : SL3} (hA : CompanionShape a.val)
    (hOrder : orderOf (proj a)=p) (hp : 1<p) :
    Nat.card (liftedNormalizer a)=Nat.card (Row p a.val) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨row_toNormalizer_injective hOrder,
    row_toNormalizer_surjective hA hOrder hp⟩).symm

private def normalizerQuotientMap (a : SL3) : liftedNormalizer a →* cycleNorm a where
  toFun x := ⟨proj x.val,x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private theorem normalizerQuotientMap_onto (a : SL3) : Function.Surjective (normalizerQuotientMap a) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL3) x
  exact ⟨⟨y,hx⟩,rfl⟩

private def centerToKernel (a : SL3) :
    Subgroup.center SL3 ≃ (normalizerQuotientMap a).ker where
  toFun x :=
    have h : proj x.val=1 := (QuotientGroup.eq_one_iff _).mpr x.property
    ⟨⟨x.val,by change proj x.val∈cycleNorm a; rw [h]; exact (cycleNorm a).one_mem⟩,Subtype.ext h⟩
  invFun x := ⟨x.val.val,(QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem liftedNormalizer_card (a : SL3) :
    Nat.card (liftedNormalizer a)=Nat.card (cycleNorm a)*3 := by
  let f := normalizerQuotientMap a
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
    (normalizerQuotientMap_onto a)).toEquiv
  rw [hq,←Nat.card_congr (centerToKernel a),center_card] at h
  exact h

#print axioms liftedNormalizer_card_of_rows
#print axioms liftedNormalizer_card
end HS.AlmostSimple.PSL34
