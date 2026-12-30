module

public import Bridge.Classical
public import CFSG.Open.StatedDefs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.ClassicalGroups.Symplectic.Model

public section
namespace HS.Classified

open CFSG.Open Matrix
open scoped MatrixGroups commutatorElement

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {S : Type} [Group S] [IsSimpleGroup S]
    (hn : ∃ a b : S, ¬ Commute a b)

include hn in
theorem simple_center : Subgroup.center S = ⊥ := by
  apply (Subgroup.Normal.eq_bot_or_eq_top _).resolve_right
  intro ht
  obtain ⟨a,b,hab⟩ := hn
  have hb : b ∈ Subgroup.center S := by rw [ht]; trivial
  exact hab (Subgroup.mem_center_iff.mp hb a)

include hn in
theorem quotient_center {P : Type} [Group P] (Z : Subgroup P) [Z.Normal]
    (hz : Z ≤ Subgroup.center P) (e : S ≃* P ⧸ Z) :
    Z = Subgroup.center P := by
  apply le_antisymm hz
  intro x hx
  let q := QuotientGroup.mk' Z
  have hc : e.symm (q x) ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply]
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective Z (e g)
    rw [←hy]
    change q y * q x = q x * q y
    rw [←map_mul,←map_mul,Subgroup.mem_center_iff.mp hx]
  rw [simple_center hn,Subgroup.mem_bot] at hc
  exact (QuotientGroup.eq_one_iff x).mp (e.symm.injective (hc.trans (map_one _).symm))

include hn in
theorem stated_center {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {H : Subgroup (GL ι K)} (e : S ≃* StatedProj H) :
    (StatedScalars ι K).subgroupOf H = Subgroup.center H := by
  apply quotient_center hn _ _ e
  intro x hx
  rw [Subgroup.mem_subgroupOf,CFSG.Open.StatedAPI.statedScalars_eq_center] at hx
  exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp hx y.val)

include hn in
theorem stated_proj {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {H : Subgroup (GL ι K)} (e : S ≃* StatedProj H)
    {P : Type} [Group P] (u : H ≃* P) :
    Nonempty (S ≃* (P ⧸ Subgroup.center P)) := by
  exact ⟨e.trans (QuotientGroup.congr _ _ u
    (by rw [stated_center hn e]; exact Subgroup.map_center_eq u))⟩

theorem sl {K : Type} [Field K] {n : ℕ} (e : S ≃* StatedProj (StatedSL n K)) :
    Nonempty (S ≃* PSL(n,K)) :=
  ⟨e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj n K).symm⟩

include hn in
theorem sp {K : Type} [Field K] {n : ℕ} (e : S ≃* StatedProj (StatedSp n K)) :
    Nonempty (S ≃* PSp n K) := by
  let u : StatedSp n K ≃* symplecticGroup (Fin n) K :=
    (MulEquiv.subgroupCongr CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic).trans
      (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin n) K)
  exact stated_proj hn e u

#print axioms simple_center
#print axioms stated_proj
#print axioms sl
#print axioms sp
end HS.Classified
