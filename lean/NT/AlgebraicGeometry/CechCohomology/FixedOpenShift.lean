import NT.AlgebraicGeometry.CechCohomology.FixedOpenKernel

open Set
open scoped Classical

namespace SerreFAC.Cech
noncomputable section

variable {J X : Type*} [LinearOrder J] [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem appendTop_inj {n : ℕ} : Function.Injective (appendTop (J := J) (n := n)) := by
  intro s t h
  apply Subtype.ext
  funext i
  have h' := congrArg (fun z : Tuple (WithTop J) (n+1) => z.val i.castSucc) h
  simp only [appendTop,Fin.snoc_castSucc,WithTop.coe_inj] at h'
  exact h'

def kernelLift {U : J → Set X} {E A : Set X} {n : ℕ}
    (v : cochains U (A∩E) n) : cochains (added U E) A (n+1) := fun t =>
  if h : ∃ s : Tuple J n, t=appendTop s then
    pull (show domain (added U E) t∩A ⊆ domain U (Classical.choose h)∩(A∩E) by
      intro x hx
      have he := (congrArg (domain (added U E)) (Classical.choose_spec h)).trans
        (app_domain U E (Classical.choose h))
      have hxe : x∈domain U (Classical.choose h)∩E := he ▸ hx.1
      exact ⟨hxe.1,hx.2,hxe.2⟩) (v (Classical.choose h))
  else 0

@[simp] theorem kernelLift_forget {U : J → Set X} {E A : Set X} {n : ℕ}
    (v : cochains U (A∩E) n) :
    forget U E A (n+1) (kernelLift v)=0 := by
  apply cochain_ext
  intro t x
  have h : ¬ ∃ s : Tuple J n, oldTuple t=appendTop s := by
    rintro ⟨s,hs⟩
    have H := congrArg (fun z : Tuple (WithTop J) (n+1) => z.val (Fin.last (n+1))) hs
    simp [oldTuple,appendTop] at H
  change kernelLift v (oldTuple t) x=0
  simp [kernelLift,h,LocallyConstant.zero_apply]

@[simp] theorem kernelLift_read {U : J → Set X} {E A : Set X} {n : ℕ}
    (v : cochains U (A∩E) n) : kernelReading (kernelLift v)=v := by
  apply cochain_ext
  intro t x
  have h : ∃ s : Tuple J n, appendTop t = appendTop s := ⟨t,rfl⟩
  have he := appendTop_inj (Classical.choose_spec h).symm
  simp only [kernel_value,kernelLift,dif_pos h,pull_apply]
  exact eval_tuple_eq v he rfl

theorem kernel_reading_surjective {U : J → Set X} {E A : Set X} {n : ℕ}
    (v : cochains U (A∩E) n) :
    ∃ c, forget U E A (n+1) c=0 ∧ kernelReading c=v :=
  ⟨kernelLift v,kernelLift_forget v,kernelLift_read v⟩

/-- Adding a fixed open shifts positive-degree kernel cochains.
When the original cover is exact in the adjacent degrees, this
identifies exactness in degree q with exactness of its restriction
in degree q−1, for q≥2. -/
theorem added_shift_exactness {U : J → Set X} {E A : Set X} {n : ℕ}
    (h₁ : AllExact U A n) (h₂ : AllExact U A (n+1)) :
    AllExact (added U E) A (n+1) ↔ AllExact U (A∩E) n := by
  let p := forgetComplex U E A
  constructor
  · intro h v hv
    obtain ⟨c,hc,hr⟩ := kernel_reading_surjective v
    have hd : forget U E A (n+3) (δ c)=0 := by
      rw [forget_commutes,hc]
      exact map_zero (dHom U A (n+2))
    have hdc : δ c=0 := by
      have h0 : forget U E A (n+3) (0 : cochains (added U E) A (n+3))=0 := map_zero _
      apply kernel_reading_injective (n := n+2) hd h0
      rw [kernel_reading_commutes _ hc,hr,hv]
      rfl
    obtain ⟨u,hu⟩ := h _ hdc
    have hP : p.project (n+2) ((normalizedComplex (added U E) A).d (n+1) u)=0 := by
      change forget U E A (n+2) (δ u)=0
      rwa [hu]
    obtain ⟨w,hw,hwd⟩ := p.kernel_detects_boundaries n h₁ u hP
    have hzero : forget U E A (n+1) w=0 := hw
    have heq : δ w=δ u := hwd
    exact ⟨kernelReading w,by rw [← kernel_reading_commutes _ hzero,heq,hu,hr]⟩
  · intro h c hc
    obtain ⟨u,hu,hzero⟩ := p.kernel_surjects (n+1) h₂ c hc
    change cochains (added U E) A (n+1) at u
    have hz : forget U E A (n+2) (c-δ u)=0 := hzero
    have hδ : δ (c-δ u)=0 := hu
    have hR : δ (kernelReading (c-δ u))=0 := by
      rw [← kernel_reading_commutes _ hz,hδ]
      rfl
    obtain ⟨v,hv⟩ := h _ hR
    obtain ⟨w,hw,hread⟩ := kernel_reading_surjective v
    have hδw : forget U E A (n+2) (δ w)=0 := by
      rw [forget_commutes,hw]
      exact map_zero (dHom U A (n+1))
    have he : δ w=c-δ u := kernel_reading_injective hδw hz (by
      rw [kernel_reading_commutes _ hw,hread,hv])
    refine ⟨w+u,?_⟩
    change (dHom (added U E) A (n+1)) (w+u)=c
    rw [map_add]
    change δ w+δ u=c
    rw [he,sub_add_cancel]

#print axioms added_shift_exactness

end
end SerreFAC.Cech
