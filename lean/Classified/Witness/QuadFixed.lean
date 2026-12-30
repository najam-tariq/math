module

public import Witness.QuadSelfCentral

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


variable {p : ℕ} [Fact p.Prime]

theorem group_lift {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) (U : Subgroup H) (hu : IsPGroup p U) :
    ∃ P : Subgroup G, IsPGroup p P ∧ P.map f=U := by
  obtain ⟨S,hS⟩ := hu.exists_le_sylow
  obtain ⟨T,hT⟩ := Sylow.mapSurjective_surjective hf p S
  refine ⟨T.toSubgroup ⊓ U.comap f,T.isPGroup'.to_inf_left,le_antisymm ?_ ?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact hg.2
  intro u h
  have hm : u∈T.toSubgroup.map f := by rw [←Sylow.coe_mapSurjective hf,hT]; exact hS h
  obtain ⟨g,hg,rfl⟩ := hm
  exact ⟨g,⟨hg,h⟩,rfl⟩

def fixedSpace (P : Subgroup (Omega Q)) : Submodule K E where
  carrier := {v | ∀ g∈P, g.val.val v=v}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  smul_mem' a x hx g hg := by rw [map_smul,hx g hg]

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

theorem fixed_null [Finite K] [Finite E] (hk : p ∣ Nat.card K) (he : p ∣ Nat.card E)
    (P : Subgroup (Omega (plane Q))) (hp : IsPGroup p P) :
    ∃ x∈fixedSpace (plane Q) P, plane Q x=0 ∧ x≠0 := by
  have hd : p ∣ Nat.card (Null (plane Q)) := by
    rw [null_step]
    exact dvd_add (dvd_mul_of_dvd_left hk _) (dvd_mul_of_dvd_right he _)
  letI : MulAction P (Null (plane Q)) := {
    smul := fun g v => ⟨g.val.val.val v.val,(g.val.val.property _).trans v.property⟩
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let z : Null (plane Q) := ⟨0,(plane Q).map_zero⟩
  have hz : z∈MulAction.fixedPoints P (Null (plane Q)) := fun g =>
    Subtype.ext (map_zero g.val.val.val)
  obtain ⟨x,hx,hx0⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd hz
  exact ⟨x.val,fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩),x.property,
    fun e => hx0 (Subtype.ext e.symm)⟩

theorem chart_pair (hr : Regular Q) {x y : PlaneSpace K E} (hx : plane Q x=0)
    (hy : plane Q y=0) (he : polar (plane Q) x y=1) :
    ∃ k : orth (plane Q), k.val (left K E)=x ∧ k.val (right K E)=y := by
  have hx0 : x≠0 := by intro e; simp [e] at he
  obtain ⟨g,hg⟩ := transitive _ (plane_regular Q hr) hx hx0 (left_zero Q)
    (fun e => one_ne_zero (α:=K) (congrArg Prod.fst e))
  have hp := preserve _ g x y
  rw [hg,he] at hp
  have ht := unique_partner _ (g.val y) ((g.property _).trans hy) hp
  refine ⟨g⁻¹ * push Q (g.val y).2.2,by rw [act_mul,push_left]; exact inverse_at _ hg,?_⟩
  rw [act_mul,push_right,←ht]
  exact g.val.symm_apply_apply _

#print axioms group_lift
#print axioms fixed_null
#print axioms chart_pair

end
end HS.AlmostSimple.Quadratic
