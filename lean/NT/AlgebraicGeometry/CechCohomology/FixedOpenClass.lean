import NT.AlgebraicGeometry.CechCohomology.FixedOpenShift

open Set
open scoped Classical

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

theorem kernelLift_d {U : J → Set X} {A E : Set X} {n : ℕ}
    (v : cochains U (A∩E) n) : δ (kernelLift v)=kernelLift (δ v) := by
  have h : forget U E A (n+2) (δ (kernelLift v))=0 := by
    rw [forget_commutes,kernelLift_forget]
    exact map_zero (dHom U A (n+1))
  apply kernel_reading_injective h (kernelLift_forget _)
  simp [kernel_reading_commutes _ (kernelLift_forget v)]

theorem kernelLift_add {U : J → Set X} {A E : Set X} {n : ℕ}
    (v w : cochains U (A∩E) n) : kernelLift (v+w)=kernelLift v+kernelLift w := by
  apply kernel_reading_injective (kernelLift_forget _)
  · rw [map_add,kernelLift_forget,kernelLift_forget,add_zero]
  · rw [kernelLift_read]
    apply cochain_ext
    intro t x
    rw [kernel_value,Pi.add_apply,LocallyConstant.add_apply]
    exact (congrArg (fun c : cochains U (A∩E) n => c t x)
      (kernelLift_read v)).symm ▸
      ((congrArg (fun c : cochains U (A∩E) n => c t x)
        (kernelLift_read w)).symm ▸ rfl)

theorem kernelLift_zero {U : J → Set X} {A E : Set X} {n : ℕ} :
    kernelLift (U := U) (A := A) (E := E) (n := n) 0=0 := by
  funext t
  unfold kernelLift
  split
  · exact map_zero _
  · rfl

def liftCycles {U : J → Set X} {A E : Set X} (n : ℕ) :
    cycles U (A∩E) (n+1) →+ cycles (added U E) A (n+2) where
  toFun := fun v => ⟨kernelLift v.val,by
    change δ (kernelLift v.val)=0
    rw [kernelLift_d,(show δ v.val=0 from v.property),kernelLift_zero]⟩
  map_zero' := Subtype.ext kernelLift_zero
  map_add' := fun v w => Subtype.ext (kernelLift_add v.val w.val)

theorem lift_bounds {U : J → Set X} {A E : Set X} (n : ℕ) :
    boundaries U (A∩E) n ≤
      ((QuotientAddGroup.mk' (boundaries (added U E) A (n+1))).comp
        (liftCycles (U := U) (A := A) (E := E) n)).ker := by
  intro v hv
  obtain ⟨u,hu⟩ := hv
  apply (QuotientAddGroup.eq_zero_iff ((liftCycles n) v)).mpr
  refine ⟨kernelLift u,?_⟩
  change δ (kernelLift u)=kernelLift v.val
  rw [kernelLift_d,show δ u=v.val from hu]

/-- The canonical shift map is inclusion of the forgetful kernel,
not a choice of generator or a choice of correction primitive. -/
def shiftMap {U : J → Set X} {A E : Set X} (n : ℕ) :
    Hpos U (A∩E) n →+ Hpos (added U E) A (n+1) :=
  QuotientAddGroup.lift (boundaries U (A∩E) n)
    ((QuotientAddGroup.mk' (boundaries (added U E) A (n+1))).comp (liftCycles n))
    (lift_bounds n)

theorem shiftMap_rep {U : J → Set X} {A E : Set X} (n : ℕ) (v : cycles U (A∩E) (n+1)) :
    shiftMap n (QuotientAddGroup.mk' (boundaries U (A∩E) n) v)=
      QuotientAddGroup.mk' (boundaries (added U E) A (n+1)) (liftCycles n v) := rfl

theorem shiftMap_inj {U : J → Set X} {A E : Set X} {n : ℕ} (ha : AllExact U A n) :
    Function.Injective (shiftMap (U := U) (A := A) (E := E) n) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U (A∩E) n) z
  have he : shiftMap (U := U) (A := A) (E := E) n
      (QuotientAddGroup.mk' (boundaries U (A∩E) n) v)=0 := hz
  rw [shiftMap_rep] at he
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
  change δ u=kernelLift v.val at hu
  let p := forgetComplex U E A
  have hP : p.project (n+2) ((normalizedComplex (added U E) A).d (n+1) u)=0 := by
    change forget U E A (n+2) (δ u)=0
    rw [hu,kernelLift_forget]
  obtain ⟨w,hw,hwd⟩ := p.kernel_detects_boundaries n (by exact ha) u hP
  have hw' : forget U E A (n+1) w=0 := hw
  have hwd' : δ w=δ u := hwd
  apply (QuotientAddGroup.eq_zero_iff v).mpr
  refine ⟨kernelReading w,?_⟩
  change δ (kernelReading w)=v.val
  rw [← kernel_reading_commutes _ hw',hwd',hu,kernelLift_read]

theorem shiftMap_surj {U : J → Set X} {A E : Set X} {n : ℕ} (hb : AllExact U A (n+1)) :
    Function.Surjective (shiftMap (U := U) (A := A) (E := E) n) := by
  intro z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries (added U E) A (n+1)) z
  let p := forgetComplex U E A
  obtain ⟨u,hu,hzero⟩ := p.kernel_surjects (n+1) hb c.val c.property
  change cochains (added U E) A (n+1) at u
  let k := c.val-δ u
  have hK : forget U E A (n+2) k=0 := hzero
  have hD : δ k=0 := hu
  let v : cycles U (A∩E) (n+1) := ⟨kernelReading k,by
    change δ (kernelReading k)=0
    rw [← kernel_reading_commutes _ hK,hD]
    rfl⟩
  have hk : kernelLift v.val=k :=
    kernel_reading_injective (kernelLift_forget _) hK (kernelLift_read _)
  refine ⟨QuotientAddGroup.mk' (boundaries U (A∩E) n) v,?_⟩
  rw [shiftMap_rep]
  let t : cycles (added U E) A (n+2) := ⟨δ u,delta_squared _⟩
  have hT : QuotientAddGroup.mk' (boundaries (added U E) A (n+1)) t=0 :=
    (QuotientAddGroup.eq_zero_iff t).mpr ⟨u,rfl⟩
  have hLift : liftCycles n v=c-t := Subtype.ext hk
  rw [hLift,map_sub,hT,sub_zero]

def shiftEquiv {U : J → Set X} {A E : Set X} {n : ℕ}
    (ha : AllExact U A n) (hb : AllExact U A (n+1)) :
    Hpos U (A∩E) n ≃+ Hpos (added U E) A (n+1) :=
  AddEquiv.ofBijective (shiftMap n) ⟨shiftMap_inj ha,shiftMap_surj hb⟩

#print axioms shiftEquiv

end
end SerreFAC.Cech
