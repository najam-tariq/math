module

public import Witness.ProjectiveThreeTwoModel
public import Mathlib.GroupTheory.GroupAction.Quotient

set_option backward.privateInPublic true

@[expose] public section

open Matrix
namespace HS.AlmostSimple

private abbrev V := Fin 3 → ZMod 2
private abbrev e (i : Fin 3) : V := Pi.single i 1

def ThreeTwoPoint := {v : V // v ≠ 0}

instance : Fintype ThreeTwoPoint := inferInstanceAs (Fintype {v : V // v ≠ 0})

instance : MulAction SLThreeTwo ThreeTwoPoint where
  smul g v := ⟨SpecialLinearGroup.toLin' g v.1,
    (SpecialLinearGroup.toLin' g).map_ne_zero_iff.mpr v.2⟩
  one_smul v := Subtype.ext (congrFun
    (congrArg (fun f : V ≃ₗ[ZMod 2] V => (f : V → V))
      (map_one (SpecialLinearGroup.toLin' (n := Fin 3) (R := ZMod 2)))) v.1)
  mul_smul g h v := Subtype.ext (congrFun
    (congrArg (fun f : V ≃ₗ[ZMod 2] V => (f : V → V))
      (map_mul SpecialLinearGroup.toLin' g h)) v.1)

theorem threeTwoPoint_card : Nat.card ThreeTwoPoint = 7 := by
  change Nat.card {v : V // v ≠ 0} = 7
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have hh := congrFun h i
  simp at hh

private def basePoint (i : Fin 3) : ThreeTwoPoint := ⟨e i,e_ne_zero i⟩

private def pairMatrix (x y : V) (k : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  fun i j => ![x i,y i,e k i] j

/-- The two nonzero, distinct columns can be completed by one of the three
coordinate vectors. This finite calculation covers all vectors over F₂. -/
private theorem pairMatrix_det :
    ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → ∃ k : Fin 3, (pairMatrix x y k).det = 1 := by
  decide +kernel

private theorem move_base_pair (x y : ThreeTwoPoint) (h : x ≠ y) :
    ∃ g : SLThreeTwo, g • basePoint 0 = x ∧
      g • basePoint 1 = y := by
  obtain ⟨k,hk⟩ := pairMatrix_det x.1 y.1 x.2 y.2 (fun hxy => h (Subtype.ext hxy))
  let g : SLThreeTwo := ⟨pairMatrix x.1 y.1 k,hk⟩
  refine ⟨g,Subtype.ext ?_,Subtype.ext ?_⟩
  · change (pairMatrix x.1 y.1 k).mulVec (e 0) = x.1
    rw [Matrix.mulVec_single_one]
    rfl
  · change (pairMatrix x.1 y.1 k).mulVec (e 1) = y.1
    rw [Matrix.mulVec_single_one]
    rfl

/-- The natural faithful action on the seven nonzero vectors is doubly
transitive. -/
theorem slThreeTwo_move_pair {x y u v : ThreeTwoPoint} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ g : SLThreeTwo, g • x = u ∧ g • y = v := by
  obtain ⟨g,hgx,hgy⟩ := move_base_pair x y hxy
  obtain ⟨h,hhu,hhv⟩ := move_base_pair u v huv
  refine ⟨h * g⁻¹,?_,?_⟩
  · rw [SemigroupAction.mul_smul, ← hgx, inv_smul_smul, hhu]
  · rw [SemigroupAction.mul_smul, ← hgy, inv_smul_smul, hhv]

theorem slThreeTwo_eq_one_of_fix_points (g : SLThreeTwo) (h : ∀ x : ThreeTwoPoint, g • x = x) :
    g = 1 := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change _ = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec (e i)
  rw [Matrix.one_mulVec]
  exact congrArg Subtype.val (h (basePoint i))

/-- A nontrivial normal subgroup must act transitively: carry a pair moved
by one of its elements to any prescribed distinct pair by conjugation. -/
theorem slThreeTwo_seven_dvd_card_normal (N : Subgroup SLThreeTwo) [N.Normal] (hN : N ≠ ⊥) :
    7 ∣ Nat.card N := by
  classical
  obtain ⟨g,hg,hg1⟩ : ∃ g : SLThreeTwo, g ∈ N ∧ g ≠ 1 := by
    by_contra! h
    exact hN (le_antisymm (fun a ha => Subgroup.mem_bot.mpr (h a ha)) bot_le)
  have hmoved : ∃ x : ThreeTwoPoint, g • x ≠ x := by
    by_contra! h
    exact hg1 (slThreeTwo_eq_one_of_fix_points g h)
  obtain ⟨x,hx⟩ := hmoved
  let a : ThreeTwoPoint := ⟨e 0,e_ne_zero 0⟩
  have horbit (b : ThreeTwoPoint) : b ∈ MulAction.orbit N a := by
    by_cases hb : b = a
    · exact ⟨1,by simpa using hb.symm⟩
    obtain ⟨f,hfa,hfb⟩ := slThreeTwo_move_pair (Ne.symm hx) (Ne.symm hb)
    let g' : N := ⟨f*g*f⁻¹, ‹N.Normal›.conj_mem g hg f⟩
    refine ⟨g',?_⟩
    change (f*g*f⁻¹) • a = b
    rw [SemigroupAction.mul_smul,SemigroupAction.mul_smul,← hfa,inv_smul_smul,hfb]
  let equiv : MulAction.orbit N a ≃ ThreeTwoPoint :=
    ⟨Subtype.val,fun b => ⟨b,horbit b⟩,fun _ => rfl,fun _ => rfl⟩
  letI := Fintype.ofFinite N
  letI := Fintype.ofFinite (MulAction.orbit N a)
  letI := Fintype.ofFinite (MulAction.stabilizer N a)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N a
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_congr equiv,threeTwoPoint_card] at h
  exact ⟨_,h.symm⟩

#print axioms slThreeTwo_move_pair
#print axioms slThreeTwo_seven_dvd_card_normal
end HS.AlmostSimple
