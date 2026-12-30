import NT.DynamicalSystems.InformationDimension.PolarChart
import NT.DynamicalSystems.InformationDimension.BakerTrap

open Set Real MeasureTheory
open scoped Topology

namespace FOY
noncomputable section

theorem bijOn_union_disjoint_targets {α β : Type*} {f : α → β} {s t : Set α} {u v : Set β}
    (hs : BijOn f s u) (ht : BijOn f t v) (hd : Disjoint u v) :
    BijOn f (s∪t) (u∪v) := by
  refine hs.union ht ?_
  intro x hx y hy he
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hs.injOn hx hy he
  · exact (Set.disjoint_left.mp hd (hs.mapsTo hx) (he.symm ▸ ht.mapsTo hy)).elim
  · exact (Set.disjoint_left.mp hd (hs.mapsTo hy) (he ▸ ht.mapsTo hx)).elim
  · exact ht.injOn hx hy he

def outerInput : Set ℝ := (Ioo (-1:ℝ) (-1/2) ∪ Ico (-1/2) 0) ∪ Ici 1

def outerOutput (a b c d : ℝ) : Set ℝ := (Ioo (-1:ℝ) a ∪ Ico b c) ∪ Ici d

def outsideRadial (a b c d x : ℝ) : ℝ :=
  if x < -1/2 then (2*(a+1)-1) + (2*(a+1))*x
  else if x < 0 then c + 2*(c-b)*x
  else (d-1)+x

theorem affine_injective (c : ℝ) {s : ℝ} (hs : 0<s) :
    Function.Injective (fun x : ℝ => c+s*x) :=
  fun _ _ h => mul_left_cancel₀ hs.ne' (add_left_cancel h)

theorem affine_Ioo (c a b : ℝ) {s : ℝ} (hs : 0<s) :
    (fun x : ℝ => c+s*x) '' Ioo a b = Ioo (c+s*a) (c+s*b) := by
  rw [show (fun x : ℝ => c+s*x) = (fun y => c+y) ∘ (fun x => s*x) from rfl,
    Set.image_comp,Set.image_mul_left_Ioo hs,Set.image_const_add_Ioo]

theorem affine_Ico (c a b : ℝ) {s : ℝ} (hs : 0<s) :
    (fun x : ℝ => c+s*x) '' Ico a b = Ico (c+s*a) (c+s*b) := by
  rw [show (fun x : ℝ => c+s*x) = (fun y => c+y) ∘ (fun x => s*x) from rfl,
    Set.image_comp,Set.image_mul_left_Ico hs,Set.image_const_add_Ico]

theorem outsideRadial_bijOn {a b c d : ℝ} (ha : -1<a) (hab : a≤b) (hbc : b<c) (hcd : c≤d) :
    BijOn (outsideRadial a b c d) outerInput (outerOutput a b c d) := by
  have h₁ : BijOn (outsideRadial a b c d) (Ioo (-1:ℝ) (-1/2)) (Ioo (-1) a) := by
    let A := 2*(a+1)-1
    let S := 2*(a+1)
    have hS : 0<S := by dsimp [S]; linarith only [ha]
    have he := affine_Ioo A (-1) (-1/2) hS
    have hL : A+S*(-1) = -1 := by dsimp [A,S]; ring
    have hR : A+S*(-1/2) = a := by dsimp [A,S]; ring
    rw [hL,hR] at he
    have h := (affine_injective A hS).injOn.bijOn_image (s := Ioo (-1:ℝ) (-1/2))
    rw [he] at h
    exact h.congr (fun x hx => by simp [outsideRadial,hx.2,A,S])
  have h₂ : BijOn (outsideRadial a b c d) (Ico (-1/2:ℝ) 0) (Ico b c) := by
    let S := 2*(c-b)
    have hS : 0<S := by dsimp [S]; linarith only [hbc]
    have he := affine_Ico c (-1/2) 0 hS
    have hL : c+S*(-1/2)=b := by dsimp [S]; ring
    have hR : c+S*0=c := by ring
    rw [hL,hR] at he
    have h := (affine_injective c hS).injOn.bijOn_image (s := Ico (-1/2:ℝ) 0)
    rw [he] at h
    exact h.congr (fun x hx => by simp [outsideRadial,not_lt_of_ge hx.1,hx.2,S])
  have h₃ : BijOn (outsideRadial a b c d) (Ici (1:ℝ)) (Ici d) := by
    have ht := Set.image_const_add_Ici (d-1) (1:ℝ)
    rw [show d-1+1=d by ring] at ht
    have hi : Function.Injective (fun x : ℝ => (d-1)+x) := fun _ _ h => add_left_cancel h
    have h := hi.injOn.bijOn_image (s := Ici (1:ℝ))
    rw [ht] at h
    exact h.congr (fun x hx => by
      change 1≤x at hx
      simp [outsideRadial,show ¬x<(-1/2:ℝ) by linarith only [hx],
        show ¬x<0 by linarith only [hx]])
  have h12 : Disjoint (Ioo (-1:ℝ) a) (Ico b c) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge (hab.trans hy.1)) hx.2)
  have h123 : Disjoint (Ioo (-1:ℝ) a ∪ Ico b c) (Ici d) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with h|h
    · exact (not_lt_of_ge (hab.trans (hbc.le.trans (hcd.trans hy)))) h.2
    · exact (not_lt_of_ge (hcd.trans hy)) h.2
  exact bijOn_union_disjoint_targets (bijOn_union_disjoint_targets h₁ h₂ h12) h₃ h123

theorem radial_input_cover :
    Ico (0:ℝ) 1 ∪ outerInput = Ioi (-1:ℝ) := by
  ext x
  simp only [outerInput,mem_union,mem_Ico,mem_Ioo,mem_Ici,mem_Ioi]
  constructor
  · rintro (h|((h|h)|h))
    · linarith only [h.1]
    · exact h.1
    · linarith only [h.1]
    · linarith only [h]
  · intro h
    by_cases hl : x < -1/2
    · exact Or.inr (Or.inl (Or.inl ⟨h,hl⟩))
    by_cases hm : x < 0
    · exact Or.inr (Or.inl (Or.inr ⟨le_of_not_gt hl,hm⟩))
    by_cases hn : x<1
    · exact Or.inl ⟨le_of_not_gt hm,hn⟩
    · exact Or.inr (Or.inr (le_of_not_gt hn))

theorem radial_output_cover {a b c d : ℝ}
    (ha : -1<a) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    (Ico a b ∪ Ico c d) ∪ outerOutput a b c d = Ioi (-1:ℝ) := by
  ext x
  simp only [outerOutput,mem_union,mem_Ico,mem_Ioo,mem_Ici,mem_Ioi]
  constructor
  · rintro ((h|h)|((h|h)|h))
    · exact ha.trans_le h.1
    · exact (ha.trans (hab.trans hbc)).trans_le h.1
    · exact h.1
    · exact (ha.trans hab).trans_le h.1
    · exact (ha.trans (hab.trans (hbc.trans hcd))).trans_le h
  · intro h
    by_cases h₁ : x<a
    · exact Or.inr (Or.inl (Or.inl ⟨h,h₁⟩))
    by_cases h₂ : x<b
    · exact Or.inl (Or.inl ⟨le_of_not_gt h₁,h₂⟩)
    by_cases h₃ : x<c
    · exact Or.inr (Or.inl (Or.inr ⟨le_of_not_gt h₂,h₃⟩))
    by_cases h₄ : x<d
    · exact Or.inl (Or.inr ⟨le_of_not_gt h₃,h₄⟩)
    · exact Or.inr (Or.inr (le_of_not_gt h₄))

theorem radial_output_disjoint {a b c d : ℝ}
    (hab : a<b) (hbc : b<c) (hcd : c<d) :
    Disjoint (Ico a b ∪ Ico c d) (outerOutput a b c d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hl|hr <;> rcases hy with (hy|hy)|hy
  · exact (not_lt_of_ge hl.1) hy.2
  · exact (not_lt_of_ge hy.1) hl.2
  · exact (not_lt_of_ge ((hbc.trans hcd).le.trans hy)) hl.2
  · exact (not_lt_of_ge ((hab.trans hbc).le.trans hr.1)) hy.2
  · exact (not_lt_of_ge hr.1) hy.2
  · exact (not_lt_of_ge hy) hr.2

#print axioms outsideRadial_bijOn

end
end FOY
