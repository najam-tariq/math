module

public import Witness.QuadAllLabels
public import Witness.QuadFlatStab

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem line_maps (h : TwoPairs Q) (F : MulAut (project (orth (plane Q))))
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) (hl : AtLeft Q P)
    (hm : P.map (bar (plane Q))=(pointGroup Q h).map F.toMonoidHom) :
    ∀ a∈LineSet Q, F a∈LineSet Q := by
  rintro _ ⟨g,rfl,c,hg⟩
  obtain ⟨k,hk⟩ := (show Function.Surjective (bar (plane Q)) from
    QuotientGroup.mk'_surjective _) (F (bar _ g))
  have hc : c≠0 := by
    intro e
    have hz : left K E=0 := g.val.val.map_eq_zero_iff.mp (by rw [hg,e,zero_smul])
    exact one_ne_zero (α:=K) (congrArg Prod.fst hz)
  have hi : (g⁻¹).val.val (left K E)=c⁻¹ • left K E := by
    apply inverse_at _ (g:=g.val)
    rw [map_smul,hg,inv_smul_smul₀ hc]
  have hz (z) (ha : z∈Subgroup.center (Omega (plane Q))) (n : ℕ) :=
    center_primary Q h p ha (n:=n)
  have hh : F (bar _ g⁻¹)=bar _ k⁻¹ := by rw [map_inv,map_inv,map_inv,hk]
  have hs := lift_normal hz P hp F _ hm _ _ hh (point_line Q h g⁻¹ ⟨_,hi⟩)
  refine ⟨k,hk,(hl _).mp ⟨?_,(k.val.property _).trans (left_zero _)⟩⟩
  intro a ha
  have ht := ((hl (left K E)).mpr ⟨1,(one_smul _ _).symm⟩).1 _ (hs a ha)
  rw [inv_inv] at ht
  change k.val.val.symm (a.val.val (k.val.val (left K E)))=left K E at ht
  exact k.val.val.symm_apply_eq.mp ht

theorem line_image [Finite K] [Finite E] (h : TwoPairs Q)
    (ht : TransNull Q) (hd : p ∣ Nat.card (Null Q))
    (F : MulAut (project (orth (plane Q)))) (P : Subgroup (Omega (plane Q)))
    (hp : IsPGroup p P) (hl : AtLeft Q P)
    (hm : P.map (bar (plane Q))=(pointGroup Q h).map F.toMonoidHom) :
    (pointGroup Q h).map F.toMonoidHom=pointGroup Q h := by
  have hu : ∀ g∈LineSet Q, ∀ a∈pointGroup Q h, g*a*g⁻¹∈pointGroup Q h := by
    rintro _ ⟨g,rfl,hg⟩
    exact point_line Q h g hg
  have hs := stable_conj F _ (line_maps Q h F P hp hl hm) _ hu
  have h1 := point_self_central Q h p
  have h2 := self_image F _ h1
  have hc : SelfCentral (plane Q) P := by unfold SelfCentral; rw [hm]; exact h2
  obtain ⟨x,hx⟩ := first_label Q h hd P hp hl hc
  rw [hm] at hx
  have hle := all_labels Q h ht _ hs x hx
  apply le_antisymm _ hle
  exact h2.ge.trans ((Subgroup.centralizer_le hle).trans h1.le)

#print axioms line_image

end
end HS.AlmostSimple.Quadratic
