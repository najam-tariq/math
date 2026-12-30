module

public import Witness.QuadAutomorphism
public import Witness.FieldDerived
public import Witness.AlternatingSixOuter

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- The field automorphism part of a semilinear similitude. -/
def sigmaHom (Q : QuadraticForm K E) : SemiSim Q →* RingAut K where
  toFun A := A.σ
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sigma_eq_refl {Q : QuadraticForm K E} {A : SemiSim Q}
    (h : A ∈ (sigmaHom Q).ker) : A.σ = RingEquiv.refl K := by
  rw [MonoidHom.mem_ker] at h
  exact h

/-- The multiplier of a linear similitude. -/
def linMulHom (Q : QuadraticForm K E) : (sigmaHom Q).ker →* Kˣ where
  toFun A := Units.mk0 A.val.c A.val.ne
  map_one' := by
    apply Units.ext
    change (1 : SemiSim Q).c = (1 : K)
    rfl
  map_mul' A B := by
    apply Units.ext
    change (A.val * B.val).c = A.val.c * B.val.c
    change A.val.c * A.val.σ B.val.c = A.val.c * B.val.c
    rw [sigma_eq_refl A.property]
    rfl

theorem c_eq_one_of_linMul {Q : QuadraticForm K E} {A : (sigmaHom Q).ker}
    (h : linMulHom Q A = 1) : A.val.c = 1 := by
  have := congrArg Units.val h
  simpa [linMulHom] using this

/-- A linear isometry reconstructed from its semilinear similitude data. -/
def orthOf {Q : QuadraticForm K E} (A : SemiSim Q)
    (hσ : A.σ = RingEquiv.refl K) (hc : A.c = 1) : orth Q where
  val :=
    { toFun := A.f
      invFun := A.f.symm
      map_add' := A.f.map_add
      map_smul' := fun t x => by
        have h := A.smul t x
        rw [hσ] at h
        simpa using h
      left_inv := A.f.left_inv
      right_inv := A.f.right_inv }
  property := fun x => by
    have h := A.form x
    rw [hσ, hc] at h
    change Q (A.f x) = Q x
    simpa using h

theorem orthSemiSim_orthOf {Q : QuadraticForm K E} (A : SemiSim Q)
    (hσ : A.σ = RingEquiv.refl K) (hc : A.c = 1) :
    orthSemiSim (orthOf A hσ hc) = A := by
  apply SemiSim.ext
  · apply AddEquiv.ext
    intro x
    rfl
  · rw [hσ]
    rfl
  · rw [hc]
    rfl

def orthToKer (Q : QuadraticForm K E) : orth Q →* (sigmaHom Q).ker where
  toFun g := ⟨orthSemiSim g, by
    rw [MonoidHom.mem_ker]
    change (orthSemiSim g).σ = 1
    rfl⟩
  map_one' := by
    apply Subtype.ext
    apply SemiSim.ext
    · apply AddEquiv.ext
      intro x
      rfl
    · apply RingEquiv.ext
      intro t
      rfl
    · rfl
  map_mul' g h := by
    apply Subtype.ext
    exact orthSemiSim_mul g h

theorem range_orthToKer (Q : QuadraticForm K E) :
    (orthToKer Q).range = (linMulHom Q).ker := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (orthSemiSim g).c = 1
    rfl
  · intro hA
    rw [MonoidHom.mem_ker] at hA
    have hσ : A.val.σ = RingEquiv.refl K := sigma_eq_refl A.property
    have hc : A.val.c = 1 := c_eq_one_of_linMul hA
    let g := orthOf A.val hσ hc
    have hg : orthSemiSim g = A.val := orthSemiSim_orthOf A.val hσ hc
    refine ⟨g, ?_⟩
    apply Subtype.ext
    exact hg

theorem derived_one_le_ker (Q : QuadraticForm K E) [Finite K] :
    Subgroup.derivedSeries (SemiSim Q) 1 ≤ (sigmaHom Q).ker := by
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [MonoidHom.mem_ker, map_commutatorElement]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  exact FieldGeometry.ring_comm (sigmaHom Q x) (sigmaHom Q y)

theorem derived_two_le_orth (Q : QuadraticForm K E) [Finite K] :
    Subgroup.derivedSeries (SemiSim Q) 2 ≤ (orthSemiSimHom Q).range := by
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hxK : x ∈ (sigmaHom Q).ker := derived_one_le_ker Q hx
  have hyK : y ∈ (sigmaHom Q).ker := derived_one_le_ker Q hy
  have hcK : ⁅x, y⁆ ∈ (sigmaHom Q).ker := by
    rw [MonoidHom.mem_ker] at hxK hyK
    rw [MonoidHom.mem_ker, map_commutatorElement, hxK, hyK]
    simp
  let X : (sigmaHom Q).ker := ⟨x, (by
    rw [MonoidHom.mem_ker] at hxK
    exact hxK)⟩
  let Y : (sigmaHom Q).ker := ⟨y, (by
    rw [MonoidHom.mem_ker] at hyK
    exact hyK)⟩
  have hlin : linMulHom Q ⁅X, Y⁆ = 1 := by
    rw [map_commutatorElement]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    exact mul_comm (linMulHom Q X) (linMulHom Q Y)
  have hval : (⁅X, Y⁆ : (sigmaHom Q).ker).val = ⁅x, y⁆ := rfl
  have hc1 : (⁅x, y⁆ : SemiSim Q).c = 1 := by
    have := c_eq_one_of_linMul hlin
    simpa [hval] using this
  have hσ1 : (⁅x, y⁆ : SemiSim Q).σ = RingEquiv.refl K := sigma_eq_refl hcK
  let g := orthOf ⁅x, y⁆ hσ1 hc1
  refine ⟨g, ?_⟩
  exact orthSemiSim_orthOf ⁅x, y⁆ hσ1 hc1

theorem derived_three_le_omega (Q : QuadraticForm K E) [Finite K] :
    Subgroup.derivedSeries (SemiSim Q) 3 ≤ omegaSub Q := by
  rw [Subgroup.derivedSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨g, hg⟩ := derived_two_le_orth Q hx
  obtain ⟨h, hh⟩ := derived_two_le_orth Q hy
  change orthSemiSimHom Q g = x at hg
  change orthSemiSimHom Q h = y at hh
  rw [← hg, ← hh, ← map_commutatorElement]
  refine ⟨⟨⁅g, h⁆, ?_⟩, rfl⟩
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

theorem simAutHom_omegaSub_inner (Q : QuadraticForm K E) {A : SemiSim Q}
    (h : A ∈ omegaSub Q) :
    simAutHom Q A ∈ innerAut (project (orth Q)) := by
  obtain ⟨x, hx⟩ := simAutHom_omegaSub h
  rw [hx]
  exact ⟨x, rfl⟩

theorem derived_three_inner (Q : QuadraticForm K E) [Finite K] [Finite E] (k : ℕ)
    (ha : Q.Anisotropic) (hk : 3 ≤ k)
    (he : ¬(k=4 ∧ Module.finrank K E=0)) :
    Subgroup.derivedSeries (MulAut (POmega Q k)) 3 ≤ innerAut (POmega Q k) := by
  have hsurj := paired_simAut_surjective (Q:=Q) ha k hk he
  have hmap := map_derivedSeries_eq hsurj 3
  rw [← hmap]
  rintro z ⟨x, hx, rfl⟩
  exact simAutHom_omegaSub_inner (form Q k) (derived_three_le_omega (form Q k) hx)

theorem outer_solvable (Q : QuadraticForm K E) [Finite K] [Finite E] (k : ℕ)
    (ha : Q.Anisotropic) (hk : 3 ≤ k)
    (he : ¬(k=4 ∧ Module.finrank K E=0)) :
    Group.IsSolvable (OuterAut (POmega Q k)) := by
  refine ⟨3, ?_⟩
  have hs := map_derivedSeries_eq (QuotientGroup.mk'_surjective (innerAut (POmega Q k))) 3
  refine hs.symm.trans ?_
  apply bot_unique
  rintro _ ⟨f, hf, rfl⟩
  exact Subgroup.mem_bot.mpr
    ((QuotientGroup.eq_one_iff f).mpr (derived_three_inner Q k ha hk he hf))

theorem extension_solvable (Q : QuadraticForm K E) [Finite K] [Finite E] (k : ℕ)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* POmega Q k)
    (ha : Q.Anisotropic) (hk : 3 ≤ k)
    (he : ¬(k=4 ∧ Module.finrank K E=0))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) :
    Group.IsSolvable (G ⧸ N) := by
  haveI : Group.IsSolvable (OuterAut (POmega Q k)) := outer_solvable Q k ha hk he
  haveI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
    (f := (outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
  exact quotient_solvable_of_outer N hC

#print axioms outer_solvable
#print axioms extension_solvable

end
end HS.AlmostSimple.Quadratic
