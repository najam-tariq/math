import Witness.LanfordActualSmoothPrefix
import Witness.LanfordReturnTimeHessian

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

def oldNormalizedTimeJet (H : ℝ×ℝ→ℝ)
    (hs : ContDiff ℝ shapeSmoothOrder H) (he : ∀ t, Function.Even (fun x => H (t,x)))
    (hz : ∀ t, H (t,0)=1) (j : ℕ) (t : ℝ) : oldSmoothEvenDirections :=
  timeJetDirection (fun p => H p-1) (hs.sub contDiff_const)
    (fun s x => congrArg (·-(1:ℝ)) (he s x))
    (fun s => sub_eq_zero.mpr (hz s)) j t

theorem oldNormalizedTimeJet_pos_apply (H : ℝ×ℝ→ℝ)
    (hs : ContDiff ℝ shapeSmoothOrder H) (he : ∀ t, Function.Even (fun x => H (t,x)))
    (hz : ∀ t, H (t,0)=1) {j : ℕ} (hj : j≠0) (t x : ℝ) :
    (oldNormalizedTimeJet H hs he hz j t).val x=iteratedDeriv j (fun s => H (s,x)) t := by
  change iteratedDeriv j ((fun s => H (s,x))-(fun _ => (1:ℝ))) t=_
  have h₁ : ContDiff ℝ (j:WithTop ℕ∞) (fun s => H (s,x)) :=
    (hs.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_sub h₁.contDiffAt contDiffAt_const,iteratedDeriv_const,if_neg hj,sub_zero]

/-- The exact smooth representatives satisfy the first and second
time-variation recurrences. In the second recurrence the remaining
term is quadratic in the first variation, with a uniform weak bound. -/
theorem LanfordBranchSetup.real_smooth_prefix_variations
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν) :
    ∃ L≥0, ∀ (H : ℕ→ℝ×ℝ→ℝ) (hS : ∀ i, ContDiff ℝ shapeSmoothOrder (H i))
      (hEven : ∀ i t, Function.Even (fun x => H i (t,x))) (hTip : ∀ i t, H i (t,0)=1)
      (g : ℕ→ oldSmoothEvenDirections) (t : ℝ) (n : ℕ),
      (∀ i x, H i (t,x)=F x+(g i).val x) →
      (∀ i, oldDirectionJetNorm 4 (g i)≤(1:ℝ)/100) →
      (∀ i<n, ∀ᶠ s in 𝓝 t, ∀ x, H (i+1) (s,x)=normalizedRealReturn (fun y => H i (s,y)) x) →
      let v := fun i => oldNormalizedTimeJet (H i) (hS i) (hEven i) (hTip i) 1 t
      let z := fun i => oldNormalizedTimeJet (H i) (hS i) (hEven i) (hTip i) 2 t
      ∃ (T : ℕ→ oldSmoothEvenDirections →ₗ[ℝ] oldSmoothEvenDirections)
        (f : ℕ→ oldSmoothEvenDirections),
        (∀ i h, (T i h).val=normalizedRealReturnTangent (F+(g i).val) h.val) ∧
        ∀ i<n, v (i+1)=T i (v i) ∧ z (i+1)=T i (z i)+f i ∧
          oldDirectionJetNorm 0 (f i)≤L*(oldDirectionJetNorm 4 (v i))^2 := by
  let I := Icc (-1:ℝ) 1
  obtain ⟨M,hM,hFj⟩ := exists_finite_jet_bound B.branch.smoothF 2 (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let L := 4*(218+29*(M+1/100))
  have hMp : 0≤M := zero_le_one.trans hM
  have hL : 0≤L := by dsimp only [L]; positivity
  refine ⟨L,hL,?_⟩
  intro H hS hEven hTip g t n hEq hg hNext v z
  let G := fun i => F+(g i).val
  have hGe (i : ℕ) : Function.Even (G i) := fun x => by
    simp only [G,Pi.add_apply,B.chart.evenF x,(g i).property.2.1 x]
  have hG₀ (i : ℕ) : G i 0=1 := by
    simp only [G,Pi.add_apply,B.branch.critical_value,(g i).property.2.2,add_zero]
  have hG₁ (i : ℕ) : (1:ℝ)/4≤|G i 1| := by
    have h1 : (1:ℝ)∈I := by norm_num [I]
    have hd := (oldDirectionJetNorm_bound 4 (g i) 0 (by norm_num) 1 h1).trans (hg i)
    rw [iteratedDeriv_zero] at hd
    change (1:ℝ)/4≤|F 1+(g i).val 1|
    rw [B.branch.right_endpoint,abs_of_neg (by linarith only [(abs_le.mp hd).2,B.scale_interval.1])]
    linarith only [(abs_le.mp hd).2,B.scale_interval.1]
  have hNz (i : ℕ) : G i 1≠0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) (hG₁ i))
  have hGs (i : ℕ) : ContDiff ℝ shapeSmoothOrder (G i) := B.branch.smoothF.add (g i).property.1
  let T := fun i => normalizedRealTangentOnDirections (hGs i) (hGe i) (hG₀ i) (hNz i)
  let f := fun i => z (i+1)-T i (z i)
  have hV (i : ℕ) (x : ℝ) : (v i).val x=deriv (fun s => H i (s,x)) t := by
    change (oldNormalizedTimeJet (H i) (hS i) (hEven i) (hTip i) 1 t).val x=_
    rw [oldNormalizedTimeJet_pos_apply _ _ _ _ (by decide : (1:ℕ)≠0),iteratedDeriv_one]
  have hZ (i : ℕ) (x : ℝ) : (z i).val x=deriv (deriv (fun s => H i (s,x))) t := by
    change (oldNormalizedTimeJet (H i) (hS i) (hEven i) (hTip i) 2 t).val x=_
    rw [oldNormalizedTimeJet_pos_apply _ _ _ _ (by decide : (2:ℕ)≠0)]
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  refine ⟨T,f,fun _ _ => rfl,?_⟩
  intro i hi
  have hAg (x : ℝ) : (fun s => H (i+1) (s,x)) =ᶠ[𝓝 t]
      fun s => normalizedRealReturn (fun y => H i (s,y)) x :=
    (hNext i hi).mono (fun s hs => hs x)
  have hGi : (fun x => H i (t,x))=G i := funext (hEq i)
  have hs : H i (t,1)≠0 := by rw [hEq i 1]; exact hNz i
  have hvEq : (fun y => deriv (fun s => H i (s,y)) t)=(v i).val := funext (fun y => (hV i y).symm)
  have hzEq : (fun y => deriv (deriv (fun s => H i (s,y))) t)=(z i).val :=
    funext (fun y => (hZ i y).symm)
  have hvStep : v (i+1)=T i (v i) := by
    apply Subtype.ext
    funext x
    rw [hV,(hAg x).deriv_eq]
    have hTime := normalizedRealReturn_first_time (hS i) t x hs
    dsimp only at hTime
    rw [hGi,hvEq] at hTime
    exact hTime
  have hfVal (x : ℝ) : (f i).val x=normalizedRealReturnCurvature (G i) (v i).val x := by
    change (z (i+1)).val x-normalizedRealReturnTangent (G i) (z i).val x=_
    rw [hZ,(hAg x).deriv.deriv_eq]
    have hTime := normalizedRealReturn_second_time (hS i) t x hs
    dsimp only at hTime
    rw [hGi,hvEq,hzEq] at hTime
    rw [hTime]
    ring
  refine ⟨hvStep,by dsimp only [f]; abel,?_⟩
  have hMap : MapsTo (G i) I I := B.small_even_perturbation_maps_old (g i)
    ⟨oldDirectionJetNorm_nonneg _ _,(hg i).trans (by norm_num)⟩
    ((oldDirectionJetNorm_bound 4 (g i)).weaken (by decide : 2≤4) le_rfl)
  have hSlope (x : ℝ) (hx : x∈I) : |deriv (G i) x|≤4 := by
    have hF := (B.slope_abs_upper HB (abs_le.mpr hx)).trans
      (mul_le_of_le_one_right (by norm_num) (abs_le.mpr hx))
    have hw : |deriv (g i).val x|≤(1:ℝ)/100 := by
      simpa only [iteratedDeriv_one] using
        (oldDirectionJetNorm_bound 4 (g i) 1 (by norm_num) x hx).trans (hg i)
    change |deriv (fun y => F y+(g i).val y) x|≤_
    rw [deriv_fun_add (B.branch.smoothF.differentiable (by simp [shapeSmoothOrder]) x)
      ((g i).property.1.differentiable (by simp [shapeSmoothOrder]) x)]
    exact (abs_add_le _ _).trans ((add_le_add hF hw).trans (by norm_num))
  have hF₂ (x : ℝ) (hx : x∈I) : |deriv (deriv (G i)) x|≤M+1/100 := by
    rw [←iteratedDeriv_one (f:=G i),←iteratedDeriv_succ]
    exact (FiniteJetBound.add B.branch.smoothF (g i).property.1
      (show FiniteJetBound 2 F I M from hFj)
      ((oldDirectionJetNorm_bound 4 (g i)).weaken (by decide : 2≤4) (hg i))) 2 le_rfl x hx
  apply (oldRealFullJet_norm_iff 0 (f i).val (f i).property.1 (mul_nonneg hL (sq_nonneg _))).2
  intro j hj x hx
  rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero,hfVal]
  exact normalizedRealReturnCurvature_bound (by positivity) (oldDirectionJetNorm_nonneg _ _) (hG₁ i)
    hMap hSlope hF₂ ((oldDirectionJetNorm_bound 4 (v i)).weaken (by decide : 1≤4) le_rfl) x hx

#print axioms LanfordBranchSetup.real_smooth_prefix_variations

end
end FeigenbaumTangency
