import NT.DiscreteGeometry.MixedPackings.GapSwitch
import NT.DiscreteGeometry.MixedPackings.FairGapProjection

open Set Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

namespace Stacking

def forwardStack (S : Stacking) (x : ℕ→Bool) : Stacking where
  mark := fun i =>
    if 0 ≤ i then cond (x i.toNat) Gap.tetra Gap.ortho else S.mark i
  horizontalOrigin := S.horizontalOrigin
  verticalOrigin := S.verticalOrigin

theorem forwardStack_zero (S : Stacking) (x : ℕ→Bool) :
    (S.forwardStack x).vertical 0 = S.verticalOrigin := by
  simp [vertical,twoSidedSum_zero,forwardStack]

theorem forwardStack_mark (S : Stacking) (x : ℕ→Bool) (k : ℕ) :
    (S.forwardStack x).mark (k:ℤ) = cond (x k) Gap.tetra Gap.ortho := by
  simp [forwardStack]

theorem forwardStack_flip (S : Stacking) (x : ℕ→Bool) (k : ℕ) (hx : x k=false) :
    S.forwardStack (flipGap k x) = (S.forwardStack x).increaseGap (k:ℤ) := by
  suffices he : (S.forwardStack (flipGap k x)).mark = ((S.forwardStack x).increaseGap (k:ℤ)).mark by
    simpa only [forwardStack,increaseGap] using congrArg
      (fun f => Stacking.mk f S.horizontalOrigin S.verticalOrigin) he
  funext j
  by_cases hj : j=(k:ℤ)
  · subst j
    simp [forwardStack,increaseGap,flipGap,hx]
  · rw [show ((S.forwardStack x).increaseGap (k:ℤ)).mark j =
      (S.forwardStack x).mark j from Function.update_of_ne hj _ _]
    unfold forwardStack
    simp only
    split_ifs with h
    · have hn : j.toNat ≠ k := by
        intro he
        exact hj (by rw [← he,Int.toNat_of_nonneg h])
      simp [flipGap,hn]
    · rfl

theorem forwardHeight_measurable (S : Stacking) (i : ℤ) :
    Measurable (fun x : ℕ→Bool => (S.forwardStack x).vertical i) := by
  have h (j : ℤ) : Measurable (fun x : ℕ→Bool => ((S.forwardStack x).mark j).height) := by
    by_cases hj : 0 ≤ j
    · have he (x : ℕ→Bool) :
        ((S.forwardStack x).mark j).height = (cond (x j.toNat) Gap.tetra Gap.ortho).height := by
        simp [forwardStack,hj]
      simp_rw [he]
      exact (Measurable.of_discrete : Measurable
        (fun b : Bool => (cond b Gap.tetra Gap.ortho).height)).comp (measurable_pi_apply _)
    · simpa [forwardStack,hj] using (measurable_const :
        Measurable (fun _ : ℕ→Bool => (S.mark j).height))
  cases i with
  | ofNat n =>
    change Measurable (fun x : ℕ→Bool => S.verticalOrigin+
      (∑ j ∈ Finset.range n, ((S.forwardStack x).mark (.ofNat j)).height))
    exact measurable_const.add (Finset.measurable_sum _ (fun j _ => h (.ofNat j)))
  | negSucc n =>
    change Measurable (fun x : ℕ→Bool => S.verticalOrigin+
      -(∑ j ∈ Finset.range (n+1), ((S.forwardStack x).mark (.negSucc j)).height))
    exact measurable_const.add (Finset.measurable_sum _ (fun j _ => h (.negSucc j))).neg

def sliceWindow (R : ℝ) : Finset ℤ := Finset.Icc (-⌈R+maxHeight⌉) ⌈R+maxHeight⌉

def forwardSlices (S : Stacking) (R : ℝ) (x : ℕ→Bool) : ℝ :=
  ∑ j ∈ sliceWindow R, slice R ((S.forwardStack x).vertical j)

theorem band_in_sliceWindow {T : Stacking} {R : ℝ}
    (hR : 0 ≤ R) (h0 : 0 ≤ T.vertical 0) (hH : T.vertical 0 ≤ maxHeight)
    {j : ℤ} (hj : R/4 ≤ T.vertical j) (hj' : T.vertical j ≤ R/2) :
    j∈sliceWindow R := by
  have hceil := Int.le_ceil (R+maxHeight)
  have hH₀ := maxHeight_pos.le
  apply Finset.mem_Icc.mpr
  by_cases h : 0 ≤ j
  · have hh := T.vertical_lag_mono h
    change T.vertical 0-(0:ℤ) ≤ T.vertical j-(j:ℝ) at hh
    norm_num at hh
    have hU : (j:ℝ) ≤ (⌈R+maxHeight⌉:ℤ) := by linarith only [hceil,hR,hH₀,hh,h0,hj']
    have hL : -(⌈R+maxHeight⌉:ℤ) ≤ j := by
      have hp : (0:ℝ) ≤ (⌈R+maxHeight⌉:ℤ) := by linarith only [hceil,hR,hH₀]
      have hp' : (0:ℤ) ≤ ⌈R+maxHeight⌉ := by exact_mod_cast hp
      omega
    exact ⟨hL,by exact_mod_cast hU⟩
  · have hh := T.vertical_lag_mono (le_of_not_ge h)
    change T.vertical j-(j:ℝ) ≤ T.vertical 0-(0:ℤ) at hh
    norm_num at hh
    have hL : -((⌈R+maxHeight⌉:ℤ):ℝ) ≤ (j:ℝ) := by linarith only [hceil,hR,hh,hH,hj]
    have hU : j ≤ (⌈R+maxHeight⌉:ℤ) := by
      have hp : (0:ℝ) ≤ (⌈R+maxHeight⌉:ℤ) := by linarith only [hceil,hR,hH₀]
      have hp' : (0:ℤ) ≤ ⌈R+maxHeight⌉ := by exact_mod_cast hp
      omega
    exact ⟨by exact_mod_cast hL,hU⟩

theorem forwardSlices_L2 (S : Stacking) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (S.forwardSlices R) 2 (fairLaw ℕ) := by
  have hc : Continuous (fun y : ℝ => slice R y) := by unfold slice; fun_prop
  have hm : Measurable (S.forwardSlices R) :=
    Finset.measurable_sum _ (fun j _ => hc.measurable.comp (S.forwardHeight_measurable j))
  apply MemLp.of_bound hm.aestronglyMeasurable ((sliceWindow R).card*R^3)
  apply Filter.Eventually.of_forall
  intro x
  have hp (y : ℝ) : 0 ≤ slice R y := by unfold slice; positivity
  change ‖∑ j ∈ sliceWindow R, slice R ((S.forwardStack x).vertical j)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun j _ => hp _)]
  calc
    _ ≤ ∑ _j ∈ sliceWindow R, R^3 := by
      apply Finset.sum_le_sum
      intro j hj
      unfold slice
      rw [← show (sqrt (R^2))^3=R^3 by rw [sqrt_sq hR]]
      apply pow_le_pow_left₀ (sqrt_nonneg _)
      apply sqrt_le_sqrt
      exact max_le (sq_nonneg R) (sub_le_self _ (sq_nonneg _))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem slice_zero_outside_window {T : Stacking} {R : ℝ} (hR : 0 ≤ R)
    (h₀ : 0 ≤ T.vertical 0) (h₁ : T.vertical 0 ≤ maxHeight)
    {j : ℤ} (hj : j∉sliceWindow R) : slice R (T.vertical j)=0 := by
  have hH := maxHeight_pos
  have hn : R ≤ |T.vertical j| := by
    by_contra! hb
    obtain ⟨hl,hu⟩ := abs_lt.mp hb
    apply hj
    apply Finset.mem_Icc.mpr
    have hce := Int.le_ceil (R+maxHeight)
    have hC : (0:ℝ) ≤ (⌈R+maxHeight⌉:ℤ) := by linarith only [hce,hR,hH]
    have hC' : (0:ℤ) ≤ ⌈R+maxHeight⌉ := by exact_mod_cast hC
    by_cases h : 0 ≤ j
    · have hh := T.vertical_lag_mono h
      change T.vertical 0-(0:ℤ) ≤ T.vertical j-(j:ℝ) at hh
      norm_num at hh
      constructor
      · omega
      · exact_mod_cast (show (j:ℝ) ≤ (⌈R+maxHeight⌉:ℤ) by linarith only [hh,hu,h₀,hH,hce])
    · have hh := T.vertical_lag_mono (le_of_not_ge h)
      change T.vertical j-(j:ℝ) ≤ T.vertical 0-(0:ℤ) at hh
      norm_num at hh
      constructor
      · exact_mod_cast (show -((⌈R+maxHeight⌉:ℤ):ℝ) ≤ (j:ℝ) by linarith only [hh,hl,h₁,hce])
      · omega
  unfold slice
  have hh := pow_le_pow_left₀ hR hn 2
  rw [sq_abs] at hh
  rw [max_eq_left (sub_nonpos.mpr hh),sqrt_zero]
  norm_num

theorem forwardSlices_eq_full_sum (S : Stacking) {R : ℝ} (hR : 0 ≤ R)
    (h₀ : 0 ≤ S.verticalOrigin) (h₁ : S.verticalOrigin ≤ maxHeight) (x : ℕ→Bool) :
    S.forwardSlices R x = ∑' j : ℤ, slice R ((S.forwardStack x).vertical j) := by
  symm
  apply tsum_eq_sum
  intro j hj
  exact slice_zero_outside_window hR (S.forwardStack_zero x ▸ h₀)
    (S.forwardStack_zero x ▸ h₁) hj

def varianceCoeff : ℝ := gapIncrease^2/(16*maxHeight*(128*maxHeight)^2)

theorem varianceCoeff_pos : 0 < varianceCoeff := by
  unfold varianceCoeff
  have hH := maxHeight_pos
  have hδ := gapIncrease_pos
  positivity

/-- An R⁷ variance lower bound for the exact slice sum as a function of
the fair future renewal gaps, uniformly in the fixed earlier gaps and
the location of the first positive layer. The horizontal point-count
averaging and the stationary suspension are separate constructions. -/
theorem forward_slice_variance_explicit (S : Stacking) (h₀ : 0 ≤ S.verticalOrigin) (h₁ : S.verticalOrigin ≤ maxHeight) :
    ∀ R : ℝ, 16*maxHeight ≤ R →
        varianceCoeff*R^7 ≤ Var[S.forwardSlices R;fairLaw ℕ] := by
  let c := varianceCoeff
  have hH := maxHeight_pos
  have hδ := gapIncrease_pos
  intro R hR
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) maxHeight_pos.le).trans hR
  let M := ⌊R/(8*maxHeight)⌋₊
  let J := Finset.range M
  let D := gapIncrease*R^3/(64*maxHeight)
  have h8 : 0 < 8*maxHeight := by positivity
  have h16 : 0 < 16*maxHeight := by positivity
  have hfloor : (M:ℝ) ≤ R/(8*maxHeight) := Nat.floor_le (div_nonneg hR₀ h8.le)
  have hfloor' : R/(8*maxHeight) < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : R/(16*maxHeight) ≤ (M:ℝ) := by
    apply (div_le_iff₀ h16).mpr
    have h := (div_lt_iff₀ h8).mp hfloor'
    linarith only [h,hR]
  have hflip (k : ℕ) (hk : k∈J) (x : ℕ→Bool) (hx : x k=false) :
      D ≤ S.forwardSlices R x-S.forwardSlices R (flipGap k x) := by
    let T := S.forwardStack x
    have hz : T.vertical 0=S.verticalOrigin := S.forwardStack_zero x
    have ho : T.mark k=Gap.ortho := by rw [S.forwardStack_mark,hx]; rfl
    have hkk : (k:ℝ) ≤ (M:ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hkm : (k:ℝ)*maxHeight ≤ R/8 := by
      have hm := (le_div_iff₀ h8).mp hfloor
      have hk' := mul_le_mul_of_nonneg_right hkk hH.le
      linarith only [hm,hk']
    have hka : 0 ≤ T.vertical k :=
      (hz.symm ▸ h₀).trans (T.vertical_strictMono.monotone (Int.natCast_nonneg _))
    have hkb : T.vertical k ≤ R/4 := by
      have h := T.vertical_upper_run 0 k
      rw [zero_add,hz] at h
      linarith only [h,hkm,h₁,hR,hR₀]
    obtain ⟨F,hF⟩ := T.actual_gap_switch_slice_response hR (Int.natCast_nonneg k) ho hka hkb
    -- The common window contains every nonzero difference, so it also dominates any witness window.
    have hnon (j : ℤ) : 0 ≤ slice R (T.vertical j)-slice R ((T.increaseGap k).vertical j) := by
      rw [T.vertical_increaseGap (Int.natCast_nonneg k) ho]
      by_cases hj : (k:ℤ) < j
      · rw [if_pos hj,sub_nonneg]
        exact slice_antitone_pos (hka.trans (T.vertical_strictMono.monotone hj.le))
          (le_add_of_nonneg_right hδ.le)
      · simp [hj]
    have hout (j : ℤ) (hj : j∉sliceWindow R) :
        slice R (T.vertical j)-slice R ((T.increaseGap k).vertical j)=0 := by
      have hzero : slice R (T.vertical j)=0 :=
        slice_zero_outside_window hR₀ (hz.symm ▸ h₀) (hz.symm ▸ h₁) hj
      have hh := hnon j
      have hp : 0 ≤ slice R ((T.increaseGap k).vertical j) := by unfold slice; positivity
      linarith only [hzero,hh,hp]
    have hResponse := hF (F∪sliceWindow R) Finset.subset_union_left
    change D ≤ (∑ j ∈ sliceWindow R, slice R (T.vertical j)) -
      (∑ j ∈ sliceWindow R, slice R ((S.forwardStack (flipGap k x)).vertical j))
    rw [← Finset.sum_sub_distrib] at hResponse ⊢
    have he : (∑ j ∈ F∪sliceWindow R, (slice R (T.vertical j)-
        slice R ((T.increaseGap k).vertical j))) =
        ∑ j ∈ sliceWindow R, (slice R (T.vertical j)-slice R ((T.increaseGap k).vertical j)) := by
      symm
      exact Finset.sum_subset Finset.subset_union_right (fun j _ hj => hout j hj)
    rw [he] at hResponse
    rw [S.forwardStack_flip x k hx]
    exact hResponse
  have hV := fair_gap_variance_lower (S.forwardSlices_L2 hR₀) J
    (show 0 ≤ D by dsimp [D]; positivity) hflip
  apply le_trans _ hV
  have hJ : R/(16*maxHeight) ≤ (J.card:ℝ) := by simpa [J] using hM
  have hv := mul_le_mul_of_nonneg_right hJ (sq_nonneg (D/2))
  convert hv using 1
  dsimp [D,c,varianceCoeff]
  field_simp [hH.ne']
  <;> ring

theorem forward_slice_variance (S : Stacking) (h₀ : 0 ≤ S.verticalOrigin)
    (h₁ : S.verticalOrigin ≤ maxHeight) :
    ∃ c>0, ∀ R : ℝ, 16*maxHeight ≤ R → c*R^7 ≤ Var[S.forwardSlices R;fairLaw ℕ] :=
  ⟨varianceCoeff,varianceCoeff_pos,S.forward_slice_variance_explicit h₀ h₁⟩

theorem forward_full_slice_variance (S : Stacking)
    (h₀ : 0 ≤ S.verticalOrigin) (h₁ : S.verticalOrigin ≤ maxHeight) :
    ∃ c>0, ∀ R : ℝ, 16*maxHeight ≤ R →
      c*R^7 ≤ Var[fun x => ∑' j : ℤ, slice R ((S.forwardStack x).vertical j); fairLaw ℕ] := by
  obtain ⟨c,hc,h⟩ := S.forward_slice_variance h₀ h₁
  refine ⟨c,hc,fun R hR => ?_⟩
  have hR₀ : 0 ≤ R := (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) maxHeight_pos.le).trans hR
  have he : S.forwardSlices R = fun x => ∑' j : ℤ, slice R ((S.forwardStack x).vertical j) :=
    funext (S.forwardSlices_eq_full_sum hR₀ h₀ h₁)
  simpa only [he] using h R hR

end Stacking
end

#print axioms Stacking.forward_slice_variance
#print axioms Stacking.forward_full_slice_variance

end TSStack
