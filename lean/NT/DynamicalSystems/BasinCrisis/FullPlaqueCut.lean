import NT.DynamicalSystems.BasinCrisis.PlaqueDensity

namespace BasinCrisis

open Real Function Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

/-- Endpoints of a nondegenerate horizontal seed. -/
structure SeedInterval where
  left : ℝ
  right : ℝ
  proper : left < right

def SeedInterval.unit : SeedInterval := ⟨0,1,zero_lt_one⟩

def SeedInterval.width (W : SeedInterval) : ℝ := W.right-W.left

theorem SeedInterval.width_pos (W : SeedInterval) : 0<W.width := sub_pos.mpr W.proper

def completePlaqueIndices (f : ℝ→ℝ) (W : SeedInterval := .unit) : Finset ℤ :=
  Finset.Ico ⌈f W.left⌉ ⌊f W.right⌋

/-- Adjacent full images are half open, so the corresponding
initial intervals are literally disjoint. Both trimmed end pieces
together have length at most two divided by the lower expansion. -/
theorem complete_plaque_cut_on (f : ℝ→ℝ) (hf : Differentiable ℝ f)
    {R : ℝ} (hR : 1 ≤ R) (hD : ∀ t, R ≤ deriv f t) (W : SeedInterval) (hWide : 2 ≤ f W.right-f W.left) :
    ∃ a b : ℝ, ∃ inv : ℝ→ℝ,
      W.left ≤ a ∧ a < b ∧ b ≤ W.right ∧ f a=(⌈f W.left⌉:ℤ) ∧ f b=(⌊f W.right⌋:ℤ) ∧
      (∀ t, f (inv t)=t) ∧
      (∀ j∈completePlaqueIndices f W,
        W.left ≤ inv (j:ℝ) ∧ inv (j:ℝ) < inv ((j:ℝ)+1) ∧ inv ((j:ℝ)+1) ≤ W.right) ∧
      (Ioc a b=⋃ j ∈ (completePlaqueIndices f W : Set ℤ), Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1))) ∧
      (completePlaqueIndices f W : Set ℤ).PairwiseDisjoint
        (fun j => Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1))) ∧
      (volume : Measure ℝ) (Ioc W.left W.right \ Ioc a b) ≤ ENNReal.ofReal (2/R) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hPos (t : ℝ) : 0 < deriv f t := hRp.trans_le (hD t)
  have hM : StrictMono f := strictMono_of_deriv_pos hPos
  have hS := surjective_of_uniform_deriv_lower f hf (fun t => hR.trans (hD t))
  let inv := fun t => (hS t).choose
  have hInv (t : ℝ) : f (inv t)=t := (hS t).choose_spec
  have hInv' (t : ℝ) : inv (f t)=t := hM.injective (hInv _)
  have hMono : StrictMono inv := fun x y h => hM.lt_iff_lt.mp (by rwa [hInv,hInv])
  let c : ℤ := ⌈f W.left⌉
  let d : ℤ := ⌊f W.right⌋
  have hc := Int.le_ceil (f W.left)
  have hc' := Int.ceil_lt_add_one (f W.left)
  have hd := Int.floor_le (f W.right)
  have hd' := Int.lt_floor_add_one (f W.right)
  have hcd₀ : (c:ℝ) < (d:ℝ) := by dsimp only [c,d]; linarith only [hc',hd',hWide]
  have hcd : c < d := by exact_mod_cast hcd₀
  let a := inv (c:ℝ)
  let b := inv (d:ℝ)
  have ha : W.left ≤ a := by rw [←hInv' W.left]; exact hMono.monotone hc
  have hb : b ≤ W.right := by rw [←hInv' W.right]; exact hMono.monotone hd
  have hab : a < b := hMono hcd₀
  have hI (j : ℤ) (hj : j∈completePlaqueIndices f W) : c ≤ j ∧ j+1 ≤ d := by
    have hj' := Finset.mem_Ico.mp hj
    exact ⟨hj'.1,by omega⟩
  have hCut : Ioc a b=⋃ j ∈ (completePlaqueIndices f W : Set ℤ), Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1)) := by
    ext t
    constructor
    · intro ht
      let j := ⌈f t⌉-1
      have ht₁ : (c:ℝ) < f t := by simpa only [a,hInv] using hM ht.1
      have ht₂ : f t ≤ (d:ℝ) := by simpa only [b,hInv] using hM.monotone ht.2
      have hj₁ : c ≤ j := by have H := Int.lt_ceil.mpr ht₁; dsimp [j]; omega
      have hj₂ : j < d := by have H := Int.ceil_le.mpr ht₂; dsimp [j]; omega
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hj₁,hj₂⟩,?_⟩⟩
      refine ⟨hM.lt_iff_lt.mp ?_,hM.le_iff_le.mp ?_⟩
      · rw [hInv]
        dsimp [j]
        push_cast
        linarith only [Int.ceil_lt_add_one (f t)]
      · rw [hInv]
        dsimp [j]
        push_cast
        linarith only [Int.le_ceil (f t)]
    · intro ht
      obtain ⟨j,ht⟩ := mem_iUnion.mp ht
      obtain ⟨hj,ht⟩ := mem_iUnion.mp ht
      have h := hI j hj
      exact ⟨(hMono.monotone (by exact_mod_cast h.1 : (c:ℝ) ≤ j)).trans_lt ht.1,
        ht.2.trans (hMono.monotone (by exact_mod_cast h.2 : (j:ℝ)+1 ≤ d))⟩
  refine ⟨a,b,inv,ha,hab,hb,hInv _,hInv _,hInv,?_,hCut,?_,?_⟩
  · intro j hj
    have h := hI j hj
    exact ⟨ha.trans (hMono.monotone (by exact_mod_cast h.1 : (c:ℝ) ≤ j)),
      hMono (by linarith), (hMono.monotone (by exact_mod_cast h.2 : (j:ℝ)+1 ≤ d)).trans hb⟩
  · intro j hj l hl hne
    have hSep {p q : ℤ} (h : p < q) :
        Disjoint (Ioc (inv (p:ℝ)) (inv ((p:ℝ)+1))) (Ioc (inv (q:ℝ)) (inv ((q:ℝ)+1))) := by
      have hp : p+1 ≤ q := by omega
      have h' : (p:ℝ)+1 ≤ q := by exact_mod_cast hp
      exact disjoint_left.mpr (fun s hs ht => ht.1.not_ge (hs.2.trans (hMono.monotone h')))
    rcases hne.lt_or_gt with H|H
    · exact hSep H
    · exact (hSep H).symm
  · have haW := mul_sub_le_image_sub_of_le_deriv hf hD ha
    have hbW := mul_sub_le_image_sub_of_le_deriv hf hD hb
    have hEq₁ : f a=(c:ℝ) := hInv _
    have hEq₂ : f b=(d:ℝ) := hInv _
    rw [hEq₁] at haW
    rw [hEq₂] at hbW
    have hW : (a-W.left)+(W.right-b) ≤ 2/R := by
      apply (le_div_iff₀ hRp).mpr
      dsimp only [c,d] at haW hbW
      nlinarith only [haW,hbW,hc',hd']
    have hDiff : Ioc W.left W.right \ Ioc a b ⊆ Ioc W.left a ∪ Ioc b W.right := by
      intro x hx
      rcases le_or_gt x a with H|H
      · exact Or.inl ⟨hx.1.1,H⟩
      · exact Or.inr ⟨lt_of_not_ge (fun hn => hx.2 ⟨H,hn⟩),hx.1.2⟩
    calc
      _ ≤ volume (Ioc W.left a ∪ Ioc b W.right) := measure_mono hDiff
      _ ≤ volume (Ioc W.left a)+volume (Ioc b W.right) := measure_union_le _ _
      _ = ENNReal.ofReal ((a-W.left)+(W.right-b)) := by
        rw [Real.volume_Ioc,Real.volume_Ioc,ENNReal.ofReal_add (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hW

theorem complete_plaque_cut (f : ℝ→ℝ) (hf : Differentiable ℝ f)
    {R : ℝ} (hR : 1 ≤ R) (hD : ∀ t, R ≤ deriv f t) (hWide : 2 ≤ f 1-f 0) :
    ∃ a b : ℝ, ∃ inv : ℝ→ℝ,
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ f a=(⌈f 0⌉:ℤ) ∧ f b=(⌊f 1⌋:ℤ) ∧
      (∀ t, f (inv t)=t) ∧
      (∀ j∈completePlaqueIndices f,
        0 ≤ inv (j:ℝ) ∧ inv (j:ℝ) < inv ((j:ℝ)+1) ∧ inv ((j:ℝ)+1) ≤ 1) ∧
      (Ioc a b=⋃ j ∈ (completePlaqueIndices f : Set ℤ), Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1))) ∧
      (completePlaqueIndices f : Set ℤ).PairwiseDisjoint
        (fun j => Ioc (inv (j:ℝ)) (inv ((j:ℝ)+1))) ∧
      (volume : Measure ℝ) (Ioc 0 1 \ Ioc a b) ≤ ENNReal.ofReal (2/R) :=
  complete_plaque_cut_on f hf hR hD SeedInterval.unit hWide

/-- The fraction of the original horizontal line lost to the two
incomplete pieces tends to zero at the geometric expansion rate. -/
theorem complete_plaque_cut_eventually (g : ℕ→ℝ→ℝ) {Λ : ℝ}
    (hΛ : 1 < Λ) (hg : ∀ n, Differentiable ℝ (g n)) (hD : ∀ n t, Λ^n ≤ deriv (g n) t) :
    ∀ᶠ n in atTop, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      g n a=(⌈g n 0⌉:ℤ) ∧ g n b=(⌊g n 1⌋:ℤ) ∧
      (volume : Measure ℝ) (Ioc 0 1 \ Ioc a b) ≤ ENNReal.ofReal (2/Λ^n) := by
  have hEventually : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ Λ^n :=
    (tendsto_pow_atTop_atTop_of_one_lt hΛ).eventually_ge_atTop 2
  filter_upwards [hEventually] with n hn
  have hW := mul_sub_le_image_sub_of_le_deriv (hg n) (hD n) (show (0:ℝ) ≤ 1 by norm_num)
  rw [sub_zero,mul_one] at hW
  obtain ⟨a,b,inv,ha,hab,hb,hA,hB,hInv,hP,hCut,hDis,hM⟩ :=
    complete_plaque_cut (g n) (hg n) ((by norm_num : (1:ℝ)≤2).trans hn) (hD n) (hn.trans hW)
  exact ⟨a,b,ha,hab,hb,hA,hB,hM⟩

#print axioms complete_plaque_cut
#print axioms complete_plaque_cut_on
#print axioms complete_plaque_cut_eventually

end
end BasinCrisis
