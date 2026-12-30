import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.QuotientGroup.Basic

open Set
namespace TSStack
noncomputable section

namespace PeriodQuotient

variable {H : Type*} [AddCommGroup H]

abbrev PeriodGroup (H : Type*) := H × ℤ

def horizontalSubgroup (L : AddSubgroup (PeriodGroup H)) : AddSubgroup H :=
  L.comap (AddMonoidHom.inl H ℤ)

lemma mem_horizontalSubgroup (L : AddSubgroup (PeriodGroup H)) (a : H) :
    a∈horizontalSubgroup L ↔ (a,0)∈L := Iff.rfl

/-- A lift of the positive generator of the vertical projection of
a finite-index period lattice. The horizontal slip is part of the
chosen lift and need not vanish. -/
structure NormalForm (L : AddSubgroup (PeriodGroup H)) where
  height : ℕ
  height_pos : 0<height
  slip : H
  lift_mem : (slip,(height:ℤ))∈L
  vertical_dvd : ∀ z∈L, (height:ℤ) ∣ z.2

theorem normalForm_exists (L : AddSubgroup (PeriodGroup H)) [Finite (PeriodGroup H ⧸ L)] :
    Nonempty (NormalForm L) := by
  let V := L.map (AddMonoidHom.snd H ℤ)
  obtain ⟨a,ha⟩ := Int.subgroup_cyclic V
  have hV : V=AddSubgroup.zmultiples a :=
    ha.trans (AddSubgroup.zmultiples_eq_closure a).symm
  have hane : a≠0 := by
    intro hz
    have hVert (q : PeriodGroup H) (hq : q∈L) : q.2=0 := by
      have hv : q.2∈V := AddSubgroup.mem_map.mpr ⟨q,hq,rfl⟩
      rw [hV,hz,Int.mem_zmultiples_iff,zero_dvd_iff] at hv
      exact hv
    let g (k : ℤ) : PeriodGroup H ⧸ L := ((0,k) : PeriodGroup H)
    have hg : Function.Injective g := by
      intro i j hij
      have hc := QuotientAddGroup.eq_iff_sub_mem.mp hij
      exact sub_eq_zero.mp (hVert _ hc)
    exact (Finite.of_injective g hg).false
  have hV' : V=AddSubgroup.zmultiples (a.natAbs:ℤ) :=
    hV.trans (Int.zmultiples_natAbs a).symm
  have hgen : (a.natAbs:ℤ)∈V := by
    rw [hV',Int.mem_zmultiples_iff]
  obtain ⟨⟨s,z⟩,hs,hz⟩ := AddSubgroup.mem_map.mp hgen
  change z=(a.natAbs:ℤ) at hz
  subst z
  refine ⟨⟨a.natAbs,Int.natAbs_pos.mpr hane,s,hs,?_⟩⟩
  intro q hq
  have he : q.2∈V := AddSubgroup.mem_map.mpr ⟨q,hq,rfl⟩
  rwa [hV',Int.mem_zmultiples_iff] at he

variable {L : AddSubgroup (PeriodGroup H)}

def horizontalLift (L : AddSubgroup (PeriodGroup H)) :
    (H ⧸ horizontalSubgroup L) →+ (PeriodGroup H ⧸ L) :=
  QuotientAddGroup.lift (horizontalSubgroup L)
    ((QuotientAddGroup.mk' L).comp (AddMonoidHom.inl H ℤ)) (by
      intro x hx
      change (((x,0) : PeriodGroup H) : PeriodGroup H ⧸ L)=0
      change (((x,0) : PeriodGroup H) : PeriodGroup H ⧸ L)=((0:PeriodGroup H) : PeriodGroup H ⧸ L)
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa only [sub_zero] using hx)

@[simp] lemma horizontalLift_mk (h : H) :
    horizontalLift L (h : H ⧸ horizontalSubgroup L)=((h,0) : PeriodGroup H) := by
  rw [horizontalLift,QuotientAddGroup.lift_mk]
  rfl

theorem horizontalLift_injective (L : AddSubgroup (PeriodGroup H)) :
    Function.Injective (horizontalLift L) := by
  intro u v
  induction u, v using Quotient.inductionOn₂ with
  | h u v =>
    intro he
    change horizontalLift L (u : H ⧸ horizontalSubgroup L)=horizontalLift L (v : H ⧸ horizontalSubgroup L) at he
    rw [horizontalLift_mk,horizontalLift_mk,QuotientAddGroup.eq_iff_sub_mem] at he
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa only [mem_horizontalSubgroup,
      Prod.mk_sub_mk,sub_zero] using he)

theorem horizontalQuotient_finite (L : AddSubgroup (PeriodGroup H))
    [Finite (PeriodGroup H ⧸ L)] : Finite (H ⧸ horizontalSubgroup L) :=
  Finite.of_injective (horizontalLift L) (horizontalLift_injective L)

def addLayer (F : NormalForm L) (p : Fin F.height × (H ⧸ horizontalSubgroup L)) :
    PeriodGroup H ⧸ L :=
  horizontalLift L p.2 + ((0,(p.1.val:ℤ)) : PeriodGroup H)

lemma addLayer_mk (F : NormalForm L) (i : Fin F.height) (a : H) :
    addLayer F (i,(a:H ⧸ horizontalSubgroup L))=((a,(i.val:ℤ)) : PeriodGroup H) := by
  unfold addLayer
  rw [horizontalLift_mk]
  change (QuotientAddGroup.mk' L) (a,0)+(QuotientAddGroup.mk' L) (0,(i.val:ℤ))=_
  rw [← map_add]
  simp

lemma layer_eq_of_dvd_sub (F : NormalForm L) {i j : Fin F.height}
    (h : (F.height:ℤ) ∣ (i.val:ℤ)-(j.val:ℤ)) : i=j := by
  have hi0 : (0:ℤ)≤i.val := Int.natCast_nonneg _
  have hj0 : (0:ℤ)≤j.val := Int.natCast_nonneg _
  have hi : (i.val:ℤ)<F.height := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ)<F.height := by exact_mod_cast j.isLt
  rcases le_total (i.val:ℤ) (j.val:ℤ) with hle|hle
  · have hv : (F.height:ℤ) ∣ (j.val:ℤ)-(i.val:ℤ) := by
      rw [← neg_sub]; exact dvd_neg.mpr h
    have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hv
    exact Fin.ext (by omega)
  · have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h
    exact Fin.ext (by omega)

theorem addLayer_injective (F : NormalForm L) : Function.Injective (addLayer F) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  induction a, b using Quotient.inductionOn₂ with
  | h a b =>
    change addLayer F (i,(a:H ⧸ horizontalSubgroup L)) =
        addLayer F (j,(b:H ⧸ horizontalSubgroup L)) → _
    rw [addLayer_mk,addLayer_mk,QuotientAddGroup.eq_iff_sub_mem]
    intro h
    have hdiv := F.vertical_dvd _ h
    have hij : i=j := layer_eq_of_dvd_sub F hdiv
    subst j
    have hab : a-b∈horizontalSubgroup L := by
      rw [mem_horizontalSubgroup]
      simpa only [Prod.mk_sub_mk,sub_self] using h
    exact Prod.ext rfl (QuotientAddGroup.eq_iff_sub_mem.mpr hab)

theorem addLayer_surjective (F : NormalForm L) : Function.Surjective (addLayer F) := by
  intro e
  induction e using Quotient.inductionOn with
  | h q =>
    rcases q with ⟨a,z⟩
    let N := (F.height:ℤ)
    have hN : 0<N := by
      change (0:ℤ)<(F.height:ℤ)
      exact_mod_cast F.height_pos
    let i : Fin F.height :=
      ⟨(z % N).toNat,(Int.toNat_lt (Int.emod_nonneg _ hN.ne')).mpr (Int.emod_lt_of_pos _ hN)⟩
    let a' := a-(z/N) • F.slip
    refine ⟨(i,(a':H ⧸ horizontalSubgroup L)),?_⟩
    rw [addLayer_mk,QuotientAddGroup.eq_iff_sub_mem]
    have hi : (i.val:ℤ)=z%N := Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
    have he : ((a', (i.val:ℤ)) : PeriodGroup H)-(a,z)=
        -(z/N) • (F.slip,N) := by
      apply Prod.ext
      · change a-(z/N) • F.slip-a=(-(z/N)) • F.slip
        rw [neg_zsmul]
        abel
      · change (i.val:ℤ)-z=(-(z/N))*N
        rw [hi]
        have hh := Int.emod_add_mul_ediv z N
        linarith only [hh,show N*(z/N)=(z/N)*N by ring]
    rw [he]
    exact L.zsmul_mem F.lift_mem _

/-- Every finite-index lattice of periods has sites indexed by one
finite cyclic vertical layer set and a finite horizontal quotient,
with no assumption that the lattice is rectangular. -/
def layerEquiv (F : NormalForm L) :
    Fin F.height × (H ⧸ horizontalSubgroup L) ≃ PeriodGroup H ⧸ L :=
  Equiv.ofBijective (addLayer F) ⟨addLayer_injective F,addLayer_surjective F⟩

@[simp] lemma layerEquiv_mk (F : NormalForm L) (i : Fin F.height) (a : H) :
    layerEquiv F (i,(a:H ⧸ horizontalSubgroup L))=((a,(i.val:ℤ)) : PeriodGroup H) :=
  addLayer_mk F i a

/-- A horizontal step acts by addition on the finite horizontal
quotient and leaves the vertical coordinate unchanged. -/
theorem layerEquiv_horizontal (F : NormalForm L)
    (i : Fin F.height) (y : H ⧸ horizontalSubgroup L) (h : H) :
    layerEquiv F (i,y+(h:H ⧸ horizontalSubgroup L)) =
      layerEquiv F (i,y) + ((h,0) : PeriodGroup H) := by
  change addLayer F (i,y+(h:H ⧸ horizontalSubgroup L)) =
    addLayer F (i,y) + ((h,0) : PeriodGroup H)
  unfold addLayer
  rw [map_add,horizontalLift_mk]
  abel

/-- Passing the top of the cell subtracts the horizontal slip of
the chosen positive vertical period. -/
def advanceLayer (F : NormalForm L)
    (p : Fin F.height × (H ⧸ horizontalSubgroup L)) :
    Fin F.height × (H ⧸ horizontalSubgroup L) :=
  if h : p.1.val+1<F.height then (⟨p.1.val+1,h⟩,p.2)
  else (⟨0,F.height_pos⟩,p.2-(F.slip:H ⧸ horizontalSubgroup L))

theorem layerEquiv_vertical (F : NormalForm L)
    (i : Fin F.height) (y : H ⧸ horizontalSubgroup L) :
    layerEquiv F (advanceLayer F (i,y)) =
      layerEquiv F (i,y) + ((0,1) : PeriodGroup H) := by
  induction y using Quotient.inductionOn with
  | h a =>
    change layerEquiv F (advanceLayer F (i,(a:H ⧸ horizontalSubgroup L))) =
       layerEquiv F (i,(a:H ⧸ horizontalSubgroup L)) + ((0,1) : PeriodGroup H)
    rw [layerEquiv_mk]
    change _ = (QuotientAddGroup.mk' L) (a,(i.val:ℤ))+(QuotientAddGroup.mk' L) (0,1)
    rw [← map_add]
    by_cases h : i.val+1<F.height
    · rw [advanceLayer,dif_pos h,layerEquiv_mk,QuotientAddGroup.mk'_apply]
      congr 1
      simp
    · rw [advanceLayer,dif_neg h]
      have he : (a:H ⧸ horizontalSubgroup L)-(F.slip:H ⧸ horizontalSubgroup L)=
          ((a-F.slip):H) := by
        change (QuotientAddGroup.mk' (horizontalSubgroup L)) a-
             (QuotientAddGroup.mk' (horizontalSubgroup L)) F.slip =
             (QuotientAddGroup.mk' (horizontalSubgroup L)) (a-F.slip)
        rw [map_sub]
      rw [he,layerEquiv_mk,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_iff_sub_mem]
      have ht : i.val+1=F.height := by have := i.isLt; omega
      have ht' : (i.val:ℤ)+1=F.height := by exact_mod_cast ht
      have hsub : ((a-F.slip,((0:ℕ):ℤ)) : PeriodGroup H)-((a,(i.val:ℤ))+(0,1))=
          -(F.slip,(F.height:ℤ)) := by
        apply Prod.ext
        · change a-F.slip-(a+0)=-F.slip
          abel
        · change (0:ℤ)-((i.val:ℤ)+1)=-(F.height:ℤ)
          rw [ht',zero_sub]
      rw [hsub]
      exact L.neg_mem F.lift_mem

#print axioms normalForm_exists
#print axioms layerEquiv
#print axioms layerEquiv_vertical

end PeriodQuotient
end
end TSStack
