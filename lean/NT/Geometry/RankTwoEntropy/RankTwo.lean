import NT.Geometry.RankTwoEntropy.Axes
import Mathlib.LinearAlgebra.FreeModule.Int

open Set Subgroup

namespace GromovEntropy

variable {G K P : Type*} [Group G] [Group K] [Group P]

def RankTwo (H : Subgroup G) : Prop := Nonempty (H ≃* Z2)
def AbelianIn (H : Subgroup G) : Prop := ∀ a ∈ H, ∀ b ∈ H, Commute a b
def MaxAbelian (H : Subgroup G) : Prop :=
  AbelianIn H ∧ ∀ C : Subgroup G, H ≤ C → AbelianIn C → H=C

def twoCoords : Z2 ≃* (Z1 × Z1) where
  toFun z := (z 0,z 1)
  invFun z := ![z.1,z.2]
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem not_cyclic_rank_two (H : Subgroup G) (h : RankTwo H) : ¬ IsCyclic H := by
  intro hc
  letI := hc
  obtain ⟨e⟩ := h
  exact not_isCyclic_prod_of_infinite_nontrivial Z1 Z1
    (isCyclic_of_surjective _ (e.trans twoCoords).surjective)

theorem rank_two_abelian (H : Subgroup G) (h : RankTwo H) : AbelianIn H := by
  obtain ⟨e⟩ := h
  intro a ha b hb
  have h0 : (⟨a,ha⟩ : H)*⟨b,hb⟩=⟨b,hb⟩*⟨a,ha⟩ :=
    e.injective (by rw [map_mul,map_mul,mul_comm])
  exact congrArg Subtype.val h0

theorem map_abelian {H : Subgroup G} (ha : AbelianIn H) (f : G →* K) :
    AbelianIn (H.map f) := by
  rintro _ ⟨a,ha',rfl⟩ _ ⟨b,hb',rfl⟩
  exact (ha a ha' b hb').map f

theorem contained_in_axis {H : Subgroup G} (ha : AbelianIn H) {g : G} (hg : g ∈ H) :
    H ≤ centerOf g := fun h hh => mem_centerOf.mpr (ha g hg h hh)

theorem nontrivial_member {H : Subgroup G} (h : H ≠ ⊥) : ∃ g ∈ H, g ≠ 1 := by
  by_contra! h'
  exact h (le_bot_iff.mp fun a ha => Subgroup.mem_bot.mpr (h' a ha))

theorem abelian_is_cyclic (axes : HasAxes G) (H : Subgroup G) (ha : AbelianIn H) :
    IsCyclic H := by
  by_cases h : H = ⊥
  · subst H
    infer_instance
  · obtain ⟨g,hg,h1⟩ := nontrivial_member h
    obtain ⟨T⟩ := axes g h1
    haveI : IsCyclic (centerOf g) := T.isCyclic
    exact Subgroup.isCyclic_of_le (contained_in_axis ha hg)

abbrev fstG : G × K →* G := MonoidHom.fst G K
abbrev sndG : G × K →* K := MonoidHom.snd G K

theorem fst_nontrivial (H : Subgroup (G × K)) (hr : RankTwo H) (axes : HasAxes K) :
    H.map fstG ≠ ⊥ := by
  intro h
  haveI : IsCyclic (H.map sndG) := abelian_is_cyclic axes _ (map_abelian (rank_two_abelian H hr) _)
  let f : H →* H.map sndG :=
    (sndG.comp H.subtype).codRestrict _ fun a => ⟨a.val,a.property,rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · have hh (x : H) : x.val.1 = 1 := by
        have ht : x.val.1 ∈ H.map fstG := ⟨x.val,x.property,rfl⟩
        exact Subgroup.mem_bot.mp (h ▸ ht)
      exact (hh a).trans (hh b).symm
    · exact congrArg Subtype.val hab
  exact not_cyclic_rank_two H hr (isCyclic_of_injective f hinj)

theorem snd_nontrivial (H : Subgroup (G × K)) (hr : RankTwo H) (axes : HasAxes G) :
    H.map sndG ≠ ⊥ := by
  intro h
  haveI : IsCyclic (H.map fstG) := abelian_is_cyclic axes _ (map_abelian (rank_two_abelian H hr) _)
  let f : H →* H.map fstG :=
    (fstG.comp H.subtype).codRestrict _ fun a => ⟨a.val,a.property,rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hab
    · have hh (x : H) : x.val.2 = 1 := by
        have ht : x.val.2 ∈ H.map sndG := ⟨x.val,x.property,rfl⟩
        exact Subgroup.mem_bot.mp (h ▸ ht)
      exact (hh a).trans (hh b).symm
  exact not_cyclic_rank_two H hr (isCyclic_of_injective f hinj)

theorem full_rank_finite_index {H C : Subgroup P} (hle : H ≤ C) (ha : RankTwo H) (hc : RankTwo C) :
    (H.subgroupOf C).FiniteIndex := by
  obtain ⟨a⟩ := ha
  obtain ⟨c⟩ := hc
  let J := H.subgroupOf C
  let L := J.map (c : C →* Z2)
  have e : L ≃* Z2 :=
    (J.equivMapOfInjective _ c.injective).symm.trans ((Subgroup.subgroupOfEquivOfLe hle).trans a)
  have hi : L.index ≠ 0 := Int.subgroup_index_ne_zero_iff.mpr ⟨e⟩
  rw [Subgroup.finiteIndex_iff,← J.index_map_equiv c]
  exact hi

def axisProduct (a : G) (b : K) : Subgroup (G × K) :=
  (Subgroup.zpowers a).prod (Subgroup.zpowers b)

theorem axisProduct_abelian (a : G) (b : K) : AbelianIn (axisProduct a b) := by
  rintro ⟨u,v⟩ hu ⟨x,y⟩ hx
  obtain ⟨hu,hv⟩ := hu
  obtain ⟨hx,hy⟩ := hx
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨l,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  apply Prod.ext
  · exact (Commute.refl a).zpow_zpow i k
  · exact (Commute.refl b).zpow_zpow j l

/-- Even if all rank-two subgroups are included, each has finite index
in the product of the two primitive axial subgroups. A maximal
abelian subgroup is the whole product. -/
theorem rank_two_axes (axesG : HasAxes G) (axesK : HasAxes K)
    (H : Subgroup (G × K)) (hr : RankTwo H) :
    ∃ a : G, ∃ b : K, PrimitiveAxis a ∧ PrimitiveAxis b ∧
      H ≤ axisProduct a b ∧ (H.subgroupOf (axisProduct a b)).FiniteIndex ∧
        (MaxAbelian H → H=axisProduct a b) := by
  obtain ⟨g,hg,hg1⟩ := nontrivial_member (fst_nontrivial H hr axesK)
  obtain ⟨h,hh,hh1⟩ := nontrivial_member (snd_nontrivial H hr axesG)
  obtain ⟨a,ha,haZ,⟨ea⟩⟩ := fundamental_axis axesG hg1
  obtain ⟨b,hb,hbZ,⟨eb⟩⟩ := fundamental_axis axesK hh1
  have haC : H.map fstG ≤ centerOf g := contained_in_axis (map_abelian (rank_two_abelian H hr) _) hg
  have hbC : H.map sndG ≤ centerOf h := contained_in_axis (map_abelian (rank_two_abelian H hr) _) hh
  have hle : H ≤ axisProduct a b := by
    intro z hz
    change z.1 ∈ Subgroup.zpowers a ∧ z.2 ∈ Subgroup.zpowers b
    rw [← haZ,← hbZ]
    exact ⟨haC ⟨z,hz,rfl⟩,hbC ⟨z,hz,rfl⟩⟩
  have C_two : RankTwo (axisProduct a b) := by
    unfold axisProduct
    rw [← haZ,← hbZ]
    exact ⟨((Subgroup.prodEquiv _ _).trans (ea.prodCongr eb)).trans twoCoords.symm⟩
  exact ⟨a,b,⟨ha,g,hg1,haZ⟩,⟨hb,h,hh1,hbZ⟩,hle,full_rank_finite_index hle hr C_two,
    fun Hmax => Hmax.2 _ hle (axisProduct_abelian a b)⟩

#print axioms rank_two_axes

end GromovEntropy
