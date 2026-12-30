module

public import Witness.QuadParameters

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


def Hits {G : Type} [Group G] (U : Subgroup G) (g : G) :=
  ∃ t∈U, t≠1 ∧ g*t*g⁻¹∈U

theorem hits_image {G : Type} [Group G] {U : Subgroup G} (F : MulAut G)
    (hf : ∀ b, F b∈U ↔ b∈U) (g : G) : Hits U (F g) ↔ Hits U g := by
  constructor
  · rintro ⟨y,hy,hne,hg⟩
    obtain ⟨x,rfl⟩ := F.surjective y
    refine ⟨x,(hf _).mp hy,fun he => hne (by rw [he,map_one]),?_⟩
    rwa [←map_inv,←map_mul,←map_mul,hf] at hg
  rintro ⟨x,hx,hne,hg⟩
  refine ⟨F x,(hf _).mpr hx,fun he => hne (F.injective (he.trans (map_one F).symm)),?_⟩
  rwa [←map_inv,←map_mul,←map_mul,hf]

theorem push_reverse (a : K) {x : E} (hx : Q x=0) :
    shear (plane Q) (a,0,x) (left K E)=push Q (-x) := by
  apply ortho_ext
  intro v
  rw [shear_apply _ (by simp [plane_eval,hx]) (by rw [polar_comm,left_pair]),shift,push_eval]
  ext <;> simp [left,plane_pair,plane_eval,hx]
  · ring
  abel

omit [AddCommGroup E] [Module K E] in
theorem axis_shape (y : PlaneSpace K E) (hy : y.2.1=0) :
    y=(y.1,0,y.2.2) := Prod.ext rfl (Prod.ext hy rfl)

theorem perp_push (k : orth (plane Q)) (hk : (k.val (left K E)).2.1=0) :
    ((k⁻¹).val (left K E)).2.1=0 ∧
    k*push Q ((k⁻¹).val (left K E)).2.2*k⁻¹=push Q (-(k.val (left K E)).2.2) := by
  let x := k.val (left K E)
  let y := (k⁻¹).val (left K E)
  have he : k.val y=left K E := k.val.apply_symm_apply _
  have hy : y.2.1=0 := by
    rw [←left_pair Q,←preserve _ k,he,polar_comm,left_pair,hk]
  have hx : Q x.2.2=0 := by
    have ht := (k.property _).trans (left_zero Q)
    rw [plane_eval,hk,mul_zero,zero_add] at ht
    exact ht
  have hw : shear (plane Q) (left K E) y=push Q y.2.2 := by
    conv_lhs => rw [axis_shape y hy,push_remove]
  refine ⟨hy,?_⟩
  change k*push Q y.2.2*k⁻¹=push Q (-x.2.2)
  rw [←hw,shear_conj _ _ (left_zero Q) (by rw [left_pair,hy]),he]
  conv_lhs => rw [axis_shape _ hk,push_reverse Q _ hx]

#print axioms perp_push

end
end HS.AlmostSimple.Quadratic
