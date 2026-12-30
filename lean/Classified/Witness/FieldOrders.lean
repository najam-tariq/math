module

public import Witness.FieldLargeSocle

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open ProjectiveFull

theorem scalar_count [Finite K] [NeZero n] :
    Nat.card (Kˣ ⧸ Powers K n) = Nat.gcd n (Nat.card K-1) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have he : Powers K n = Subgroup.zpowers (g^n) := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      obtain ⟨z,hz⟩ := hg u
      rw [←hz,map_zpow]
      exact ⟨z,rfl⟩
    · exact Subgroup.zpowers_le.mpr ⟨g,rfl⟩
  have ho : Nat.card (Powers K n)=Nat.card Kˣ / Nat.gcd n (Nat.card Kˣ) := by
    rw [he,Nat.card_zpowers,orderOf_pow' g (NeZero.ne n),orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.gcd_comm]
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup (Powers K n)
  have hpos : 0 < Nat.card (Powers K n) := Nat.card_pos
  rw [←Nat.card_units]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [←hc,ho,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem det_onto [NeZero n] : Function.Surjective (GeneralLinearGroup.det : Change K n →* Kˣ) := by
  intro u
  let M : Mat K n := diagonal fun i => if i=0 then (u:K) else 1
  have hd : M.det=u.val := by
    simp [M,Matrix.det_diagonal]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M (hd.symm ▸ u.ne_zero),Units.ext hd⟩

theorem detClass_onto [NeZero n] : Function.Surjective (detClass K n) := by
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Powers K n) x
  obtain ⟨g,rfl⟩ := det_onto (n:=n) u
  exact ⟨ProjGenLinGroup.mk g,rfl⟩

theorem det_index [Finite K] [NeZero n] :
    Nat.card (PGL(n,K) ⧸ (detClass K n).ker) = Nat.gcd n (Nat.card K-1) := by
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ detClass_onto).toEquiv]
  exact scalar_count

theorem gl_center_card [Finite K] [NeZero n] :
    Nat.card (Subgroup.center (Change K n))=Nat.card K-1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar,←Nat.card_units]
  have hi : Function.Injective (GeneralLinearGroup.scalar (Fin n) : Kˣ →* Change K n) := by
    intro a b h
    apply Units.ext
    have he := congrArg (fun g : Change K n => g.val 0 0) h
    change Matrix.scalar _ (a:K) (0:Fin n) 0=Matrix.scalar _ (b:K) (0:Fin n) 0 at he
    simpa [Matrix.scalar_apply] using he
  exact (Nat.card_congr (Equiv.ofInjective _ hi)).symm

theorem pgl_card [Finite K] [NeZero n] :
    Nat.card (PGL(n,K)) * (Nat.card K-1) = BinaryMass.linearSize (Nat.card K) n := by
  letI := Fintype.ofFinite K
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (Change K n))
  rw [gl_center_card] at hh
  change Nat.card (Change K n) = Nat.card (PGL(n,K)) * (Nat.card K-1) at hh
  rw [←hh,Matrix.card_GL_field,←Nat.card_eq_fintype_card]
  rfl

theorem psl_card [Finite K] [NeZero n] :
    Nat.card (PSL(n,K)) * Nat.gcd n (Nat.card K-1) * (Nat.card K-1) =
      BinaryMass.linearSize (Nat.card K) n := by
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup (detClass K n).ker
  rw [det_index,Nat.card_congr specialEquiv.toEquiv,mul_comm] at hh
  rw [←hh,pgl_card]

#print axioms det_index
#print axioms psl_card

end HS.AlmostSimple.FieldGeometry
