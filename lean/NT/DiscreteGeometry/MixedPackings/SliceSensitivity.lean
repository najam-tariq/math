import NT.DiscreteGeometry.MixedPackings.Stack

open Set Finset Real

namespace TSStack
noncomputable section

/-- The cross-section volume with the constant lattice density and
unit three-ball volume factored out. -/
def slice (R y : ℝ) : ℝ := (sqrt (max 0 (R^2-y^2)))^3

theorem slice_antitone_pos {R y z : ℝ} (hy : 0≤y) (hz : y≤z) :
    slice R z ≤ slice R y := by
  unfold slice
  exact pow_le_pow_left₀ (sqrt_nonneg _)
    (sqrt_le_sqrt (max_le_max le_rfl (sub_le_sub_left (pow_le_pow_left₀ hy hz 2) _))) 3

/-- On the inner positive band one gap switch changes a single
cross-section by at least its displacement times R²/4. This follows
by factoring the difference of two cubes and needs no derivative. -/
theorem slice_decrease {R y z : ℝ} (hR : 0≤R) (hy : R/4≤y) (hz : y≤z)
    (hz' : z≤3*R/4) :
    (z-y)*R^2/4 ≤ slice R y-slice R z := by
  have hy₀ : 0≤y := by linarith only [hR,hy]
  have hz₂ : z^2≤(3*R/4)^2 := pow_le_pow_left₀ (hy₀.trans hz) hz' 2
  have hy₂ : y^2≤z^2 := pow_le_pow_left₀ hy₀ hz 2
  have hs₂ : 0≤R^2-z^2 := by nlinarith only [hz₂,sq_nonneg R]
  have hs₁ : 0≤R^2-y^2 := by linarith only [hy₂,hs₂]
  let u := sqrt (R^2-y^2)
  let v := sqrt (R^2-z^2)
  have hu : u^2=R^2-y^2 := sq_sqrt hs₁
  have hv : v^2=R^2-z^2 := sq_sqrt hs₂
  have huv : v≤u := sqrt_le_sqrt (sub_le_sub_left hy₂ _)
  have hrad : R/2≤v := by
    apply (le_sqrt (by linarith only [hR]) hs₂).mpr
    nlinarith only [hz₂,sq_nonneg R]
  have hD : (z-y)*(R/2)≤u^2-v^2 := by
    have hzy : R/2≤z+y := by linarith only [hy,hz]
    have hh := mul_le_mul_of_nonneg_left hzy (sub_nonneg.mpr hz)
    nlinarith only [hh,hu,hv]
  have hD₀ : 0≤u^2-v^2 := (mul_nonneg (sub_nonneg.mpr hz) (by positivity)).trans hD
  have ha : v*(u^2-v^2)≤u^3-v^3 := by
    have hh := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr huv)
    nlinarith only [hh]
  rw [slice,slice,max_eq_right hs₁,max_eq_right hs₂]
  change _ ≤ u^3-v^3
  calc
    _ = (R/2)*((z-y)*(R/2)) := by ring
    _ ≤ (R/2)*(u^2-v^2) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ v*(u^2-v^2) := mul_le_mul_of_nonneg_right hrad hD₀
    _ ≤ _ := ha

namespace Stacking

variable (S : Stacking)

def maxHeight : ℝ := sqrt 5/2

theorem maxHeight_pos : 0 < maxHeight := by unfold maxHeight; positivity

theorem vertical_upper_run (i : ℤ) (n : ℕ) :
    S.vertical (i+(n:ℤ)) ≤ S.vertical i + (n:ℝ)*maxHeight := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,S.vertical_succ]
    calc
      _ ≤ (S.vertical i+(n:ℝ)*maxHeight)+maxHeight :=
        add_le_add ih (S.mark (i+(n:ℤ))).height_bounds.2
      _ = _ := by ring

/-- A deterministic band of at least R/(16H) layers above a gap whose
lower endpoint is at height at most R/4. This only needs the uniform
upper bound H on all gaps. -/
theorem count_layers_in_band {R : ℝ} (hR : 16*maxHeight≤R) {i : ℤ}
    (hi : S.vertical i≤R/4) :
    ∃ J : Finset ℤ, (J.card:ℝ) ≥ R/(16*maxHeight) ∧
      ∀ j∈J, i<j ∧ R/4≤S.vertical j ∧ S.vertical j≤R/2 := by
  obtain ⟨k,hk,hk'⟩ := S.height_bracket (R/4)
  have hIk : i < k+1 := by
    by_contra! h
    exact (not_le_of_gt hk') ((S.vertical_strictMono.monotone h).trans hi)
  have hStart : S.vertical (k+1)≤R/4+maxHeight := by
    rw [S.vertical_succ]
    exact add_le_add hk (S.mark k).height_bounds.2
  let M := ⌊R/(8*maxHeight)⌋₊
  let J := (Finset.range M).image (fun n : ℕ => (k+1)+(n:ℤ))
  have hH : 0 < maxHeight := maxHeight_pos
  have h8 : 0<8*maxHeight := by positivity
  have h16 : 0<16*maxHeight := by positivity
  have hR₀ : 0≤R := (by positivity : 0≤16*maxHeight).trans hR
  have hfloor : (M:ℝ)≤R/(8*maxHeight) := Nat.floor_le (div_nonneg hR₀ h8.le)
  have hfloor' : R/(8*maxHeight)<(M:ℝ)+1 := Nat.lt_floor_add_one _
  have hmul : (M:ℝ)*maxHeight≤R/8 := by
    have h := (le_div_iff₀ h8).mp hfloor
    linarith only [h]
  have hmul' : R/(16*maxHeight)≤(M:ℝ) := by
    apply (div_le_iff₀ h16).mpr
    have h := (div_lt_iff₀ h8).mp hfloor'
    linarith only [h,hR]
  refine ⟨J,?_,?_⟩
  · have inj : Function.Injective (fun n : ℕ => (k+1)+(n:ℤ)) := by
      intro a b h
      push_cast at h
      omega
    simpa [J,Finset.card_image_of_injective _ inj] using hmul'
  · intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    have hnc : (n:ℝ)≤M := by exact_mod_cast (Finset.mem_range.mp hn).le
    have hnp : k+1≤(k+1)+(n:ℤ) := by omega
    have hb := S.vertical_upper_run (k+1) n
    refine ⟨hIk.trans_le hnp, hk'.le.trans (S.vertical_strictMono.monotone hnp),?_⟩
    have hm := mul_le_mul_of_nonneg_right hnc hH.le
    linarith only [hb,hStart,hm,hmul,hR,hR₀]

/-- Deterministic contribution of switching one positive gap. All
subsequent heights move by the same δ, previous heights do not move,
and no other slice can cancel the band contribution. The finite sum
may be over any window containing the band. -/
theorem one_gap_slice_mass_response {R δ : ℝ} (hR : 16*maxHeight≤R)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤R/4) {i : ℤ}
    (hi₀ : 0≤S.vertical i) (hi₁ : S.vertical i≤R/4) (shifted : ℤ → ℝ)
    (hMove : ∀ j, shifted j = S.vertical j + if i<j then δ else 0) :
    ∃ J : Finset ℤ, ∀ F : Finset ℤ, J⊆F →
      δ*R^3/(64*maxHeight) ≤
        (∑ j ∈ F, slice R (S.vertical j))-(∑ j ∈ F, slice R (shifted j)) := by
  obtain ⟨J,hJ,hB⟩ := S.count_layers_in_band hR hi₁
  have hH := maxHeight_pos
  have hR₀ : 0≤R := (by positivity : 0≤16*maxHeight).trans hR
  refine ⟨J,fun F hf => ?_⟩
  rw [← Finset.sum_sub_distrib]
  let Q := δ*R^2/4
  have hQ₀ : 0≤Q := by dsimp [Q]; positivity
  have ht (j : ℤ) :
      (if j∈J then Q else 0) ≤ slice R (S.vertical j)-slice R (shifted j) := by
    by_cases hj : j∈J
    · obtain ⟨h₁,h₂,h₃⟩ := hB j hj
      rw [if_pos hj,hMove,if_pos h₁]
      have hh := slice_decrease hR₀ h₂
        (le_add_of_nonneg_right hδ₀ : S.vertical j≤S.vertical j+δ)
        (by linarith only [h₃,hδ₁] : S.vertical j+δ≤3*R/4)
      simpa [Q] using hh
    · rw [if_neg hj,hMove]
      by_cases hij : i<j
      · rw [if_pos hij,sub_nonneg]
        exact slice_antitone_pos (hi₀.trans (S.vertical_strictMono.monotone hij.le))
          (le_add_of_nonneg_right hδ₀)
      · simp [hij]
  have hb := Finset.sum_le_sum (s := F) (fun j _ => ht j)
  rw [← Finset.sum_filter] at hb
  have hF : F.filter (·∈J) = J := by
    ext j
    simp only [Finset.mem_filter,and_iff_right_iff_imp]
    exact fun hj => hf hj
  rw [hF,Finset.sum_const,nsmul_eq_mul] at hb
  have hC := mul_le_mul_of_nonneg_right hJ hQ₀
  have he : δ*R^3/(64*maxHeight) = R/(16*maxHeight)*Q := by
    dsimp [Q]
    field_simp [hH.ne']
    <;> ring
  rw [he]
  exact hC.trans hb

end Stacking

#print axioms slice_decrease
#print axioms Stacking.one_gap_slice_mass_response

end
end TSStack
