import NT.MathematicalPhysics.KitaevSquares.Hamiltonian

namespace LocalSquares

open Finset

noncomputable section

def cageSet (k : ℕ) : Config := univ.image (embedded k)

theorem embedded_mem_cage (k : ℕ) (v : V (width k)) :
    embedded k v∈cageSet k := mem_image.mpr ⟨v,mem_univ v,rfl⟩

theorem mem_cage {k : ℕ} {x : Site} : x∈cageSet k ↔ ∃ v : V (width k), embedded k v=x := by
  simp [cageSet]

theorem spinOn_reset_same (F : Config) (k : ℕ) : spinOn (F\cageSet k) k=zeroSpin := by
  funext v
  exact decide_eq_false (fun h=>(mem_sdiff.mp h).2 (embedded_mem_cage k v))

theorem spinOn_reset_other (F : Config) {k l : ℕ} (h : k≠l) :
    spinOn (F\cageSet k) l=spinOn F l := by
  funext v
  unfold spinOn
  apply decide_eq_decide.mpr
  have hn : embedded l v∉cageSet k := by
    intro he
    obtain ⟨w,hw⟩ := mem_cage.mp he
    exact distinct_squares h w v hw
  simp [hn]

theorem spinOn_reset_exterior (F : Config) {x : Site} (h : ¬OnCage x) (k : ℕ) :
    spinOn (F\{x}) k=spinOn F k := by
  funext v
  unfold spinOn
  apply decide_eq_decide.mpr
  have hn : embedded k v≠x := fun he=>h ⟨k,v,he⟩
  simp [hn]

theorem coupling_mono {B F : Config} (h : B⊆F) :
    (∑ x∈B, ∑ y∈B, extraCoupling x y)≤∑ x∈F, ∑ y∈F, extraCoupling x y := by
  calc
    _ ≤ ∑ x∈B, ∑ y∈F, extraCoupling x y :=
      sum_le_sum (fun x _=>sum_le_sum_of_subset_of_nonneg h (fun y _ _=>extra_nonneg x y))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h
      (fun x _ _=>sum_nonneg (fun y _=>extra_nonneg x y))

theorem exterior_mono {B F : Config} (h : B⊆F) :
    (∑ x∈B, exterior x)≤∑ x∈F, exterior x :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _=>exterior_nonneg x)

theorem reset_cage_gain (F : Config) (k : ℕ) :
    energy (F\cageSet k)+cageCost F k≤energy F := by
  have hsc : (∑' l, cageCost (F\cageSet k) l)+cageCost F k=∑' l, cageCost F l := by
    have hOne : HasSum (fun l : ℕ=>if l=k then cageCost F k else 0) (cageCost F k) :=
      hasSum_ite_eq _ _
    have hEq := (cageCost_summable (F\cageSet k)).hasSum.add hOne
    have he (l : ℕ) : cageCost (F\cageSet k) l+(if l=k then cageCost F k else 0)=cageCost F l := by
      split
      · rename_i hl
        subst l
        have hz : cageCost (F\cageSet k) k=0 := by
          rw [cageCost,spinOn_reset_same]
          exact constant_perimeter_energy _ false
        rw [hz,zero_add]
      · rename_i hl
        simp only [add_zero,cageCost,spinOn_reset_other _ (Ne.symm hl)]
    simp only [he] at hEq
    exact hEq.tsum_eq.symm
  have he := exterior_mono (sdiff_subset (s:=F) (t:=cageSet k))
  have he' := coupling_mono (sdiff_subset (s:=F) (t:=cageSet k))
  unfold energy
  linarith only [he,he',hsc]

theorem reset_exterior_gain (F : Config) {x : Site} (h : ¬OnCage x) :
    energy (F\{x})+(if x∈F then 1 else 0)≤energy F := by
  classical
  have hs : (∑' l, cageCost (F\{x}) l)=∑' l, cageCost F l := by
    simp only [cageCost,spinOn_reset_exterior F h]
  have hCouple := coupling_mono (sdiff_subset (s:=F) (t:={x}))
  have he : exterior x=1 := if_neg h
  by_cases hx : x∈F
  · have hsum := sum_erase_add F exterior hx
    rw [he] at hsum
    have heq : F\{x}=F.erase x := by ext y; simp [eq_comm,and_comm]
    rw [if_pos hx]
    unfold energy
    rw [hs,heq]
    rw [heq] at hCouple
    linarith
  · have hEq : F\{x}=F := by
      ext y
      simp only [mem_sdiff,mem_singleton]
      exact ⟨And.left,fun hy=>⟨hy,fun he=>hx (he ▸ hy)⟩⟩
    rw [hEq,if_neg hx,add_zero]

theorem cage_positive_of_mem {F : Config} {k : ℕ} {v : V (width k)} (h : embedded k v∈F) :
    1≤cageCost F k := by
  rcases perimeter_gap (width_pos k) (spinOn F k) with hh|hh
  · have he := congrFun hh.1 v
    change decide (embedded k v∈F)=false at he
    simp [h] at he
  · exact hh

/-- Local density entries on finite spin algebras. The diagonal and Schwarz
conditions are the positivity conditions needed by the reset argument;
site coherence is the singleton marginal of the finite density matrix. -/
structure LocalDensities where
  entry : Config → Config → Config → ℂ
  diag_nonneg : ∀ D F, F⊆D → 0≤(entry D F F).re
  trace_one : ∀ D, (∑ F∈D.powerset, (entry D F F).re)=1
  schwarz : ∀ D F G, F⊆D → G⊆D →
    ‖entry D F G‖^2≤(entry D F F).re*(entry D G G).re
  imaginary_diagonal : ∀ D F, F⊆D → (entry D F F).im=0
  site_coherence : ∀ D x, x∈D →
    (∑ F∈D.powerset.filter (fun F=>x∈F), (entry D F F).re)=
      (entry {x} {x} {x}).re

/-- Nondecrease under resetting a whole perimeter or one exterior site.
The finite marginal can be taken on the block and all interaction neighbors. -/
def ResetStable (S : LocalDensities) : Prop :=
  ∀ B, ((∃ k, B=cageSet k) ∨ ∃ x, ¬OnCage x ∧ B={x}) →
    ∃ D : Config, B⊆D ∧
      ∑ F∈D.powerset, (S.entry D F F).re*(energy F-energy (F\B)) ≤ 0

theorem reset_empty_site (S : LocalDensities) (hS : ResetStable S) (x : Site) :
    (S.entry {x} {x} {x}).re=0 := by
  classical
  by_cases h : OnCage x
  · obtain ⟨k,v,hev⟩ := h
    obtain ⟨D,hD,hreset⟩ := hS (cageSet k) (Or.inl ⟨k,rfl⟩)
    have hx : x∈D := hD (hev ▸ embedded_mem_cage k v)
    have he (F : Config) (hF : F∈D.powerset) :
        0≤(S.entry D F F).re*(energy F-energy (F\cageSet k)) := by
      exact mul_nonneg (S.diag_nonneg _ _ (mem_powerset.mp hF))
        (by linarith [reset_cage_gain F k,cageCost_nonneg F k])
    have hdiag (F : Config) (hF : F∈D.powerset.filter (fun G=>x∈G)) :
        (S.entry D F F).re ≤ (S.entry D F F).re*(energy F-energy (F\cageSet k)) := by
      have hf := (mem_filter.mp hF)
      have hc := cage_positive_of_mem (v:=v) (hev ▸ hf.2)
      have hs := reset_cage_gain F k
      exact le_mul_of_one_le_right (S.diag_nonneg _ _ (mem_powerset.mp hf.1)) (by linarith)
    have hh := (sum_le_sum hdiag).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun F hF _=>he F hF))
    rw [S.site_coherence D x hx] at hh
    exact le_antisymm (hh.trans hreset) (S.diag_nonneg _ _ (subset_refl _))
  · obtain ⟨D,hD,hreset⟩ := hS {x} (Or.inr ⟨x,h,rfl⟩)
    have hx : x∈D := hD (mem_singleton_self _)
    have he (F : Config) (hF : F∈D.powerset) :
        0≤(S.entry D F F).re*(energy F-energy (F\{x})) := by
      have hs := reset_exterior_gain F h
      have hg : 0≤(if x∈F then (1:ℝ) else 0) := by split <;> norm_num
      exact mul_nonneg (S.diag_nonneg _ _ (mem_powerset.mp hF)) (by linarith)
    have hdiag (F : Config) (hF : F∈D.powerset.filter (fun G=>x∈G)) :
        (S.entry D F F).re ≤ (S.entry D F F).re*(energy F-energy (F\{x})) := by
      have hf := mem_filter.mp hF
      have hs := reset_exterior_gain F h
      rw [if_pos hf.2] at hs
      exact le_mul_of_one_le_right (S.diag_nonneg _ _ (mem_powerset.mp hf.1)) (by linarith)
    have hh := (sum_le_sum hdiag).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun F hF _=>he F hF))
    rw [S.site_coherence D x hx] at hh
    exact le_antisymm (hh.trans hreset) (S.diag_nonneg _ _ (subset_refl _))

theorem reset_diagonal_zero (S : LocalDensities) (hS : ResetStable S)
    {D F : Config} (hF : F⊆D) (hne : F≠∅) : (S.entry D F F).re=0 := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hl : (S.entry D F F).re≤∑ G∈D.powerset.filter (fun G=>x∈G), (S.entry D G G).re :=
    single_le_sum (fun G hG=>S.diag_nonneg _ _ (mem_powerset.mp (mem_filter.mp hG).1))
      (mem_filter.mpr ⟨mem_powerset.mpr hF,hx⟩)
  rw [S.site_coherence D x (hF hx),reset_empty_site S hS x] at hl
  exact le_antisymm hl (S.diag_nonneg D F hF)

theorem reset_unique_product (S : LocalDensities) (hS : ResetStable S)
    {D F G : Config} (hF : F⊆D) (hG : G⊆D) :
    S.entry D F G = if F=∅ ∧ G=∅ then 1 else 0 := by
  classical
  by_cases h : F=∅ ∧ G=∅
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos ⟨rfl,rfl⟩]
    have hd := S.trace_one D
    have he : (∑ J∈D.powerset, (S.entry D J J).re)=(S.entry D ∅ ∅).re :=
      sum_eq_single_of_mem _ (mem_powerset.mpr (empty_subset _))
        (fun J hJ he=>reset_diagonal_zero S hS (mem_powerset.mp hJ) he)
    rw [he] at hd
    apply Complex.ext hd
    exact S.imaginary_diagonal D ∅ hF
  · rw [if_neg h]
    have hs := S.schwarz D F G hF hG
    push Not at h
    by_cases h₀ : F=∅
    · rw [reset_diagonal_zero S hS hG (nonempty_iff_ne_empty.mp (h h₀)),mul_zero] at hs
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S.entry D F G)])
    · rw [reset_diagonal_zero S hS hF h₀,zero_mul] at hs
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (S.entry D F G)])

#print axioms reset_cage_gain
#print axioms reset_exterior_gain
#print axioms reset_unique_product
end
end LocalSquares
