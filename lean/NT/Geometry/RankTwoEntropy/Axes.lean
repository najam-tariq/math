import Mathlib

open Set Subgroup

namespace GromovEntropy

abbrev Z1 := Multiplicative ℤ
abbrev Z2 := Fin 2 → Z1

def centerOf {G : Type*} [Group G] (g : G) : Subgroup G := Subgroup.centralizer {g}

/-- Restriction of a commuting isometry to the oriented axis, read as
its signed translation. The restriction is injective for a free action;
the image is discrete for a properly discontinuous action. -/
structure AxisAction {G : Type*} [Group G] (g : G) where
  translation : Additive (centerOf g) →+ ℝ
  injective : Function.Injective translation
  discrete : DiscreteTopology translation.range

def HasAxes (G : Type*) [Group G] : Prop := ∀ g : G, g ≠ 1 → Nonempty (AxisAction g)

theorem in_own_center {G : Type*} [Group G] (g : G) : g ∈ centerOf g := by
  change g ∈ Subgroup.centralizer {g}
  simp [Subgroup.mem_centralizer_iff]

theorem mem_centerOf {G : Type*} [Group G] {g h : G} :
    h ∈ centerOf g ↔ g*h=h*g := by simp [centerOf,Subgroup.mem_centralizer_iff]

theorem AxisAction.isCyclic {G : Type*} [Group G] {g : G} (D : AxisAction g) :
    IsCyclic (centerOf g) := by
  haveI : IsAddCyclic D.translation.range := (AddSubgroup.discrete_iff_addCyclic).2 D.discrete
  apply isAddCyclic_additive_iff.mp
  apply isAddCyclic_of_injective D.translation.rangeRestrict
  intro a b h
  exact D.injective (congrArg Subtype.val h)

theorem AxisAction.infinite {G : Type*} [Group G] {g : G}
    (D : AxisAction g) (hg : g ≠ 1) : Infinite (centerOf g) := by
  let x : centerOf g := ⟨g,in_own_center g⟩
  have hx : D.translation (Additive.ofMul x) ≠ 0 := by
    intro h
    have hh : Additive.ofMul x = 0 := D.injective (h.trans (map_zero _).symm)
    have he : x = 1 := congrArg Additive.toMul hh
    exact hg (congrArg Subtype.val he)
  let f (n : ℤ) : centerOf g := x^n
  have hf : Function.Injective f := by
    intro i j e
    have h := congrArg (fun y : centerOf g => D.translation (Additive.ofMul y)) e
    change D.translation (Additive.ofMul (x^i)) = D.translation (Additive.ofMul (x^j)) at h
    change D.translation (i • Additive.ofMul x) = D.translation (j • Additive.ofMul x) at h
    simp only [map_zsmul,zsmul_eq_mul] at h
    exact_mod_cast (mul_right_cancel₀ hx h)
  exact Infinite.of_injective f hf

/-- The cyclic axis comes with both a primitive generator and an
identification of the whole centralizer with the infinite cyclic group. -/
theorem fundamental_axis {G : Type*} [Group G] (axes : HasAxes G) {g : G} (hg : g ≠ 1) :
    ∃ a : G, a ≠ 1 ∧ centerOf g = Subgroup.zpowers a ∧ Nonempty (centerOf g ≃* Z1) := by
  obtain ⟨T⟩ := axes g hg
  haveI : Infinite (centerOf g) := T.infinite hg
  haveI : IsCyclic (centerOf g) := T.isCyclic
  obtain ⟨a,ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top (centerOf g)).mp T.isCyclic
  have hane : a ≠ 1 := by
    intro h
    have hm := in_own_center g
    rw [← ha,h,Subgroup.zpowers_one_eq_bot] at hm
    exact hg (Subgroup.mem_bot.mp hm)
  obtain ⟨b,hb⟩ := isCyclic_iff_exists_zpowers_eq_top.mp T.isCyclic
  exact ⟨a,hane,ha.symm,⟨(intEquivOfZPowersEqTop b hb).symm⟩⟩

def PrimitiveAxis {G : Type*} [Group G] (g : G) : Prop :=
  g ≠ 1 ∧ ∃ h : G, h ≠ 1 ∧ centerOf h = Subgroup.zpowers g

/-- The generator of a nontrivial axial centralizer is primitive, even
with respect to roots in the full deck group. -/
theorem primitive_centralizer {G : Type*} [Group G] {g : G}
    (hg : PrimitiveAxis g) : centerOf g = Subgroup.zpowers g := by
  obtain ⟨_,a,_,ha⟩ := hg
  have hax : a ∈ Subgroup.zpowers g := ha ▸ in_own_center a
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hax
  apply le_antisymm
  · intro x hx
    have hc : Commute g x := mem_centerOf.mp hx
    have ha' : Commute a x := hn ▸ hc.zpow_left n
    exact ha ▸ mem_centerOf.mpr ha'
  · intro x hx
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact mem_centerOf.mpr ((Commute.refl g).zpow_right m)

#print axioms fundamental_axis
#print axioms primitive_centralizer

end GromovEntropy
