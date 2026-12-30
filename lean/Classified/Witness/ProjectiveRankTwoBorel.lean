module

public import Witness.ProjectiveRankTwoSylowIndex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped MatrixGroups Pointwise

namespace HS.AlmostSimple.RankTwo

section Action

variable {G B : Type*} [Group G] [Group B]

@[reducible] private def nonidentityConjAction (f : B →* G) (W : Subgroup G)
    (hW : ∀ b : B, ∀ w ∈ W, f b*w*(f b)⁻¹ ∈ W) : MulAction B {w : W // w.val ≠ 1} where
  smul b w := ⟨⟨f b*w.val.val*(f b)⁻¹,hW b _ w.val.property⟩,fun hw =>
    w.property (conj_eq_one_iff.mp hw)⟩
  one_smul x := by
    apply Subtype.ext
    apply Subtype.ext
    change f 1*x.val.val*(f 1)⁻¹ = x.val.val
    simp
  mul_smul b c x := by
    apply Subtype.ext
    apply Subtype.ext
    change f (b*c)*x.val.val*(f (b*c))⁻¹ = f b*(f c*x.val.val*(f c)⁻¹)*(f b)⁻¹
    simp [mul_inv_rev,mul_assoc]

private theorem nonidentity_card [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  letI : Unique {x : G // x = 1} := ⟨⟨1,rfl⟩,fun x => Subtype.ext x.property⟩
  let e : ({x : G // x = 1} ⊕ {x : G // x ≠ 1}) ≃ G := Equiv.sumCompl (fun x : G => x = 1)
  have h := Nat.card_congr e
  rw [Nat.card_sum,Nat.card_unique] at h
  omega

private theorem subgroup_nonidentity_card [Finite G] (W : Subgroup G) :
    Nat.card {x : W // x.val ≠ 1} = Nat.card W - 1 := by
  let e : {x : W // x.val ≠ 1} ≃ {x : W // x ≠ 1} :=
    Equiv.subtypeEquivRight fun x => not_congr
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact (Nat.card_congr e).trans nonidentity_card

private theorem commonStabilizer_index_dvd {X : Type*} [MulAction B X]
    (P : Subgroup B) (hP : ∀ x : X, MulAction.stabilizer B x = P) :
    P.index ∣ Nat.card X := by
  let O := Quotient (MulAction.orbitRel B X)
  let e : X ≃ O × (B ⧸ P) :=
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer B X).trans
      (Equiv.sigmaEquivProdOfEquiv fun o : O => by
        show (B ⧸ MulAction.stabilizer B o.out) ≃ (B ⧸ P)
        rw [hP])
  have h := Nat.card_congr e
  rw [Nat.card_prod,mul_comm] at h
  exact ⟨_,h⟩

end Action

section Projective

variable {K : Type*} [Field K]

private abbrev U := projectiveUpperRoot K
private def translate (x : K) : PSL(2,K) := toProjective K (upper x)

private theorem translate_zero : translate (0:K) = 1 := by
  simp [translate,upper_zero]

private theorem translate_conj (g : SL(2,K)) (hg : g 1 0 = 0) (x : K) :
    toProjective K g * translate x * (toProjective K g)⁻¹ =
      translate (g 0 0 ^ 2*x) := by
  unfold translate
  rw [← map_mul,← map_inv,← map_mul,upperTriangular_mul_upper g hg,mul_inv_cancel_right]

private theorem translate_comm (x y : K) :
    translate x * translate y = translate y * translate x := by
  unfold translate
  rw [← map_mul,← map_mul,← upper_add,← upper_add,add_comm]

private theorem translation_fixed_infinity {x : PSL(2,K)} (h : x ∈ U (K:=K)) :
    x • infinity K = infinity K :=
  (fixed_by_projectiveUpperRoot_iff (infinity K)).mpr rfl x h

private theorem conjugate_mem_upper_of_fix {g x : PSL(2,K)}
    (hg : g • infinity K = infinity K) (hx : x ∈ U (K:=K)) :
    g*x*g⁻¹ ∈ U (K:=K) := by
  obtain ⟨a,rfl⟩ := toProjective_surjective g
  obtain ⟨t,rfl⟩ := mem_projectiveUpperRoot.mp hx
  change toProjective K a * translate t * (toProjective K a)⁻¹ ∈ U (K:=K)
  rw [translate_conj a (lower_entry_eq_zero_of_fix a hg)]
  exact mem_projectiveUpperRoot.mpr ⟨_,rfl⟩

/-- Within the projective stabilizer of infinity, centralizing any one
nonidentity translation is equivalent to being a translation. -/
private theorem conjugate_eq_iff_mem_upper {g x : PSL(2,K)}
    (hg : g • infinity K = infinity K) (hx : x ∈ U (K:=K)) (hx1 : x ≠ 1) :
    g*x*g⁻¹ = x ↔ g ∈ U (K:=K) := by
  obtain ⟨t,rfl⟩ := mem_projectiveUpperRoot.mp hx
  change g*translate t*g⁻¹ = translate t ↔ g ∈ U (K:=K)
  have ht : t ≠ 0 := fun hn => hx1 (by rw [show toProjective K (upper t) = translate t from rfl,hn,translate_zero])
  constructor
  · obtain ⟨m,rfl⟩ := toProjective_surjective g
    have hz := lower_entry_eq_zero_of_fix m hg
    intro h
    rw [translate_conj m hz] at h
    have hh := translation_injective h
    have hsq : m 0 0 ^ 2 = 1 := (mul_left_inj' ht).mp (hh.trans (one_mul t).symm)
    obtain ⟨a,b,ha,rfl⟩ := Matrix.SpecialLinearGroup.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero m hz
    change a^2 = 1 at hsq
    let d := diagonal (Units.mk0 a ha)
    have hi : a⁻¹ = a := by
      calc
        a⁻¹ = a⁻¹ * (a*a) := by rw [← pow_two,hsq,mul_one]
        _ = a := by rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
    have hd : d ∈ Subgroup.center (SL(2,K)) := by
      apply (Matrix.SpecialLinearGroup.mem_center_iff (A:=d)).mpr
      refine ⟨a,by simpa only [Fintype.card_fin] using hsq,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [d,diagonal,Matrix.scalar_apply,Units.val_inv_eq_inv_val,hi]
    have he : (Matrix.SpecialLinearGroup.mk !![a,b;0,a⁻¹] (by simp [ha]) : SL(2,K)) = d * upper (a⁻¹*b) := by
      apply Subtype.ext
      simp [d,diagonal,upper,Matrix.SpecialLinearGroup.coe_mul,Units.val_inv_eq_inv_val,ha]
    have hd0 : toProjective K d = 1 := (QuotientGroup.eq_one_iff d).mpr hd
    rw [he,map_mul,hd0,one_mul]
    exact mem_projectiveUpperRoot.mpr ⟨_,rfl⟩
  · intro h
    obtain ⟨a,rfl⟩ := mem_projectiveUpperRoot.mp h
    change translate a * translate t * (translate a)⁻¹ = translate t
    rw [translate_comm,mul_inv_cancel_right]

variable [Finite K]

/-- At a projective point, the subgroup of translations is the common
stabilizer for conjugation on nonidentity translations, both in the
ambient root group and in its intersection with the acting subgroup. -/
private theorem translation_card_constraints (H : Subgroup (PSL(2,K)))
    {x : PSL(2,K)} (hxH : x ∈ H) (hxU : x ∈ U (K:=K)) (hx1 : x ≠ 1) :
    ∃ s k t : ℕ, 1 < s ∧ s ∣ Nat.card K ∧ k ∣ (Nat.card K-1) ∧ k ∣ (s-1) ∧
      t ≤ Nat.card K+1 ∧ Nat.card H = (s*k)*t := by
  let B := MulAction.stabilizer H (infinity K)
  let φ : B →* PSL(2,K) := H.subtype.comp B.subtype
  let P := (U (K:=K)).comap φ
  let W : Subgroup (PSL(2,K)) := (U (K:=K)) ⊓ H
  have hBfix (b : B) : φ b • infinity K = infinity K := b.property
  have hφ (b : B) : φ b ∈ H := b.val.property
  have hPi : Function.Injective φ := H.subtype_injective.comp B.subtype_injective
  let f (b : P) : W := ⟨φ b.val, b.property,hφ b.val⟩
  have hfi : Function.Injective f := fun a b h => Subtype.ext (hPi (congrArg (fun z : W => z.val) h))
  have hfs : Function.Surjective f := by
    intro w
    let b : B := ⟨⟨w.val,w.property.2⟩,translation_fixed_infinity w.property.1⟩
    exact ⟨⟨b,w.property.1⟩,Subtype.ext rfl⟩
  have hPW : Nat.card P = Nat.card W := Nat.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)
  have hD : P.index ∣ Nat.card K-1 := by
    letI := nonidentityConjAction φ (U (K:=K))
      (fun b _ hu => conjugate_mem_upper_of_fix (hBfix b) hu)
    have he (y : {u : U (K:=K) // u.val ≠ 1}) : MulAction.stabilizer B y = P := by
      ext b
      change b • y = y ↔ φ b ∈ U (K:=K)
      rw [← conjugate_eq_iff_mem_upper (hBfix b) y.val.property y.property]
      exact ⟨fun h => congrArg (fun z : {u : U (K:=K) // u.val ≠ 1} => z.val.val) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    have h := commonStabilizer_index_dvd P he
    rwa [subgroup_nonidentity_card (U (K:=K)),projectiveUpperRoot_card] at h
  have hE : P.index ∣ Nat.card P-1 := by
    letI := nonidentityConjAction φ W (fun b _ hu =>
      ⟨conjugate_mem_upper_of_fix (hBfix b) hu.1,H.mul_mem (H.mul_mem (hφ b) hu.2) (H.inv_mem (hφ b))⟩)
    have he (y : {u : W // u.val ≠ 1}) : MulAction.stabilizer B y = P := by
      ext b
      change b • y = y ↔ φ b ∈ U (K:=K)
      rw [← conjugate_eq_iff_mem_upper (hBfix b) y.val.property.1 y.property]
      exact ⟨fun h => congrArg (fun z : {u : W // u.val ≠ 1} => z.val.val) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    have h := commonStabilizer_index_dvd P he
    rwa [subgroup_nonidentity_card W,← hPW] at h
  let O := MulAction.orbit H (infinity K)
  have hH := (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H (infinity K))).symm
  rw [Nat.card_prod,← P.card_mul_index] at hH
  have hO : Nat.card O ≤ Nat.card K + 1 :=
    (Nat.card_le_card_of_injective (Subtype.val : O → Line K) Subtype.val_injective).trans_eq (projectiveLine_card K)
  have hP1 : 1 < Nat.card P := by
    rw [hPW]
    exact Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨x,hxU,hxH⟩,1,fun h => hx1 (congrArg Subtype.val h)⟩⟩
  have hPD : Nat.card P ∣ Nat.card K := by
    rw [hPW,← projectiveUpperRoot_card (K:=K)]
    exact Subgroup.card_dvd_of_le inf_le_left
  exact ⟨Nat.card P,P.index,Nat.card O,hP1,hPD,hD,hE,hO,hH.trans (mul_comm _ _)⟩

/-- A subgroup divisible by the field characteristic has an even tighter
order constraint: two orbits of a point stabilizer force a common divisor
of q−1 and s−1, where s is the size of a nontrivial translation subgroup. -/
theorem subgroup_order_constraints {p : ℕ} [Fact p.Prime] [CharP K p]
    (H : Subgroup (PSL(2,K))) (hH : p ∣ Nat.card H) :
    ∃ s k t : ℕ, 1 < s ∧ s ∣ Nat.card K ∧ k ∣ (Nat.card K-1) ∧ k ∣ (s-1) ∧
      t ≤ Nat.card K+1 ∧ Nat.card H = (s*k)*t := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=H) p hH
  have hox : orderOf x.val = p :=
    (orderOf_injective H.subtype H.subtype_injective x).trans hx
  have hzp : IsPGroup p (Subgroup.zpowers x.val) := IsPGroup.of_card (n:=1) (by
    rw [Nat.card_zpowers,hox,pow_one])
  obtain ⟨S,hS⟩ := hzp.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (PSL(2,K)) S (projectiveUpperSylow p)
  let e := MulAut.conj g
  let H' := H.map e.toMonoidHom
  let y := e x.val
  have hyU : y ∈ U (K:=K) := by
    change y ∈ projectiveUpperSylow p
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul x.val e S.toSubgroup (hS (Subgroup.mem_zpowers _))
  have hyH : y ∈ H' := ⟨x.val,x.property,rfl⟩
  have hy1 : y ≠ 1 := by
    intro h
    have h1 : x.val = 1 := e.injective (h.trans (map_one e).symm)
    rw [h1,orderOf_one] at hox
    exact (Fact.out : Nat.Prime p).ne_one hox.symm
  obtain ⟨s,k,t,h1,h2,h3,h4,h5,h6⟩ := translation_card_constraints H' hyH hyU hy1
  have he : Nat.card H = Nat.card H' :=
    Nat.card_congr (H.equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  exact ⟨s,k,t,h1,h2,h3,h4,h5,he.trans h6⟩

#print axioms subgroup_order_constraints

end Projective

end HS.AlmostSimple.RankTwo
