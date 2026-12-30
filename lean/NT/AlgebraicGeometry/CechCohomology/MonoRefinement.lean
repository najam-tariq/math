import NT.AlgebraicGeometry.CechCohomology.StageCoordinates

open Set Topology
open scoped Classical

namespace SerreFAC.Cech
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

variable {X J K L : Type*} [TopologicalSpace X]

structure Parent (V : K → Set X) (U : J → Set X) where
  label : K → J
  subset : ∀ k, V k ⊆ U (label k)

def Parent.comp {U : J → Set X} {V : K → Set X} {W : L → Set X}
    (r : Parent V U) (s : Parent W V) : Parent W U :=
  ⟨r.label ∘ s.label,fun l => (s.subset l).trans (r.subset (s.label l))⟩

def Parent.id (U : J → Set X) : Parent U U := ⟨fun x => x,fun _ => subset_rfl⟩

def Parent.liftTop {U : J → Set X} {V : K → Set X} (r : Parent V U) (E : Set X) :
    Parent (added V E) (added U E) where
  label := Option.map r.label
  subset := by
    rintro (_ | j)
    · exact subset_rfl
    · exact r.subset j

variable [LinearOrder J] [LinearOrder K]

def MonoParent (V : K → Set X) (U : J → Set X) :=
  {r : Parent V U // Monotone r.label}

def MonoParent.liftTop {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) (E : Set X) : MonoParent (added V E) (added U E) :=
  ⟨r.val.liftTop E,by
    rintro (_ | j) (_ | k) h
    · exact le_rfl
    · exact ((WithTop.not_top_le_coe k) h).elim
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (r.property (WithTop.coe_le_coe.mp h))⟩

def monoPull {U : J → Set X} {V : K → Set X} (r : MonoParent V U)
    (A : Set X) (n : ℕ) : cochains U A n →+ cochains V A n where
  toFun := fun c t =>
    if h : StrictMono (r.val.label ∘ t.val) then
      pull (show domain V t∩A ⊆ domain U (⟨r.val.label ∘ t.val,h⟩ : Tuple J n)∩A from
        fun _ hx => ⟨fun i => r.val.subset (t.val i) (hx.1 i),hx.2⟩) (c ⟨r.val.label ∘ t.val,h⟩)
    else 0
  map_zero' := by
    funext t
    by_cases h : StrictMono (r.val.label ∘ t.val)
    · rw [dif_pos h]
      apply LocallyConstant.ext
      intro x
      rfl
    · rw [dif_neg h]
      rfl
  map_add' := by
    intro c d
    funext t
    by_cases h : StrictMono (r.val.label ∘ t.val) <;> simp [h]

theorem monoPull_pos {U : J → Set X} {V : K → Set X} (r : MonoParent V U)
    {A : Set X} {n : ℕ} (c : cochains U A n) (t : Tuple K n)
    (h : StrictMono (r.val.label ∘ t.val)) (x : ↥(domain V t∩A)) :
    monoPull r A n c t x = c ⟨r.val.label ∘ t.val,h⟩
      ⟨x.val,fun i => r.val.subset (t.val i) (x.property.1 i),x.property.2⟩ := by
  simp only [monoPull,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_pos h,pull_apply]

theorem monoPull_neg {U : J → Set X} {V : K → Set X} (r : MonoParent V U)
    {A : Set X} {n : ℕ} (c : cochains U A n) (t : Tuple K n)
    (h : ¬StrictMono (r.val.label ∘ t.val)) (x : ↥(domain V t∩A)) :
    monoPull r A n c t x = 0 := by
  simp only [monoPull,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_neg h,LocallyConstant.zero_apply]

/-- The standard normalized pullback lemma for a nondecreasing
parent map: repeatedly indexed simplices contribute zero. Only
its chain-map assertion is needed here; the formula is explicit. -/
structure MonoRules (X : Type) [TopologicalSpace X] where
  commute :
    ∀ {J K : Type} [LinearOrder J] [LinearOrder K]
    {U : J → Set X} {V : K → Set X} (r : MonoParent V U) (A : Set X)
      (n : ℕ) (c : cochains U A n), monoPull r A (n+1) (δ c)=δ (monoPull r A n c)

def monoChain {X J K : Type} [TopologicalSpace X] [LinearOrder J] [LinearOrder K]
    (F : MonoRules X) {U : J → Set X} {V : K → Set X} (r : MonoParent V U)
    (A : Set X) : CochainMap U A V A :=
  ⟨monoPull r A,fun n c => F.commute r A n c⟩

theorem monoPull_restrict {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A B : Set X} (h : A⊆B) {n : ℕ} (c : cochains U B n) :
    restrict h (monoPull r B n c)=monoPull r A n (restrict h c) := by
  apply cochain_ext
  intro t x
  rw [restrict_value]
  by_cases ht : StrictMono (r.val.label ∘ t.val)
  · rw [monoPull_pos _ _ _ ht,monoPull_pos _ _ _ ht,restrict_value]
  · rw [monoPull_neg _ _ _ ht,monoPull_neg _ _ _ ht]

theorem top_forget_pull {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A E : Set X} {n : ℕ} (c : cochains (added U E) A n) :
    forget V E A n (monoPull (r.liftTop E) A n c)=monoPull r A n (forget U E A n c) := by
  apply cochain_ext
  intro t x
  change monoPull (r.liftTop E) A n c (oldTuple t) x = _
  have he : StrictMono ((r.liftTop E).val.label ∘ (oldTuple t).val) ↔
      StrictMono (r.val.label ∘ t.val) := by
    constructor <;> intro h i j hij
    · exact WithTop.coe_lt_coe.mp (h hij)
    · exact WithTop.coe_lt_coe.mpr (h hij)
  by_cases ht : StrictMono (r.val.label ∘ t.val)
  · rw [monoPull_pos _ _ _ (he.mpr ht),monoPull_pos _ _ _ ht]
    rfl
  · rw [monoPull_neg _ _ _ (mt he.mp ht),monoPull_neg _ _ _ ht]

omit [TopologicalSpace X] in
theorem append_strict_iff {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) (E : Set X) {n : ℕ} (t : Tuple K n) :
    StrictMono ((r.liftTop E).val.label ∘ (appendTop t).val) ↔
      StrictMono (r.val.label ∘ t.val) := by
  constructor
  · intro h i j hij
    have hh := h (Fin.castSucc_lt_castSucc_iff.mpr hij)
    simp only [appendTop,Function.comp_apply,Fin.snoc_castSucc] at hh
    exact WithTop.coe_lt_coe.mp hh
  · intro h i j hij
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        simp only [appendTop,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
        exact WithTop.coe_lt_top (r.val.label (t.val i))
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _ ) hij).elim
      | cast i =>
        simp only [appendTop,Function.comp_apply,Fin.snoc_castSucc]
        exact WithTop.coe_lt_coe.mpr (h (Fin.castSucc_lt_castSucc_iff.mp hij))

omit [TopologicalSpace X] in
theorem append_pull_tuple {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) (E : Set X) {n : ℕ} (t : Tuple K n)
    (h : StrictMono (r.val.label ∘ t.val)) :
    (⟨(r.liftTop E).val.label ∘ (appendTop t).val,(append_strict_iff r E t).mpr h⟩ :
      Tuple (WithTop J) (n+1)) = appendTop ⟨r.val.label ∘ t.val,h⟩ := by
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases <;> simp [appendTop,MonoParent.liftTop,Parent.liftTop] <;> rfl

theorem top_read_pull {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A E : Set X} {n : ℕ} (c : cochains (added U E) A (n+1)) :
    kernelReading (monoPull (r.liftTop E) A (n+1) c)=monoPull r (A∩E) n (kernelReading c) := by
  apply cochain_ext
  intro t x
  rw [kernel_value]
  have he := append_strict_iff r E t
  by_cases ht : StrictMono (r.val.label ∘ t.val)
  · rw [monoPull_pos _ _ _ (he.mpr ht),monoPull_pos _ _ _ ht,kernel_value]
    exact eval_tuple_eq c (append_pull_tuple r E t ht) rfl
  · rw [monoPull_neg _ _ _ (mt he.mp ht),monoPull_neg _ _ _ ht]

theorem kernelLift_pull {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A E : Set X} {n : ℕ} (c : cochains U (A∩E) n) :
    monoPull (r.liftTop E) A (n+1) (kernelLift c)=kernelLift (monoPull r (A∩E) n c) := by
  apply kernel_reading_injective
  · rw [top_forget_pull,kernelLift_forget,map_zero]
  · exact kernelLift_forget _
  · rw [top_read_pull,kernelLift_read,kernelLift_read]

theorem shiftMap_pull {X J K : Type} [TopologicalSpace X] [LinearOrder J] [LinearOrder K]
    (F : MonoRules X) {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A E : Set X} (n : ℕ) (z : Hpos U (A∩E) n) :
    (monoChain F (r.liftTop E) A).onH (n+1) (shiftMap n z)=
      shiftMap n ((monoChain F r (A∩E)).onH n z) := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U (A∩E) n) z
  rw [shiftMap_rep,CochainMap.onH_rep,CochainMap.onH_rep,shiftMap_rep]
  congr 1
  exact Subtype.ext (kernelLift_pull r v.val)

#print axioms top_read_pull
#print axioms shiftMap_pull

end
end SerreFAC.Cech
