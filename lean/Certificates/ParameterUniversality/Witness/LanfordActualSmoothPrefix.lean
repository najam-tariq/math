import Witness.LanfordSmoothReturnGerm
import Witness.LanfordCompletedTimeCurve
import Witness.LanfordActualScaledLocalOrbit

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A global smooth family lifting an old-interval time germ. -/
structure OldSmoothReturnLift (P : ℝ×ℝ→ℝ) (U : ℝ→ℝ→ℝ) (t : ℝ) : Prop where
  smooth : ContDiff ℝ shapeSmoothOrder P
  even : ∀ s, Function.Even (fun x => P (s,x))
  tip : ∀ s, P (s,0)=1
  agrees : ∀ᶠ s in 𝓝 t, EqOn (fun x => P (s,x)) (U s) (Icc (-1:ℝ) 1)

private theorem old_lift_displacement_continuous {P : ℝ×ℝ→ℝ} {F : ℝ→ℝ}
    (hP : ContDiff ℝ shapeSmoothOrder P) (hPe : ∀ s, Function.Even (fun x => P (s,x)))
    (hP₀ : ∀ s, P (s,0)=1) (hF : ContDiff ℝ shapeSmoothOrder F)
    (hFe : Function.Even F) (hF₀ : F 0=1) (m : ℕ) :
    ∃ f : ℝ→ oldSmoothEvenDirections,
      (∀ s x, (f s).val x=P (s,x)-F x) ∧ Continuous (fun s => oldDirectionJetNorm m (f s)) := by
  let H := fun z : ℝ×ℝ => P z-F z.2
  have hH : ContDiff ℝ shapeSmoothOrder H := hP.sub (hF.comp contDiff_snd)
  have he (s : ℝ) : Function.Even (fun x => H (s,x)) := by
    intro x
    change P (s,-x)-F (-x)=_
    rw [show P (s,-x)=P (s,x) from hPe s x,hFe x]
  have hz (s : ℝ) : H (s,0)=0 := by simp only [H,hP₀,hF₀,sub_self]
  let f := timeJetDirection H hH he hz 0
  refine ⟨f,fun _ _ => rfl,?_⟩
  exact (completed_timeJet_smooth hH he hz m 0).continuous.norm

/-- Joint smooth lifts of every actual iterate in a finite local prefix.
The lift of each next slice is the exact real return near the center
time. The old-interval comparison uses the invariant domain. -/
theorem LanfordBranchSetup.real_actual_smooth_prefix
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U₀ : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U₀ q)
    {U : ℝ→ℝ→ℝ} {P : ℝ×ℝ→ℝ} {t : ℝ}
    (hP : OldSmoothReturnLift P U t) (g : ℕ→ oldSmoothEvenDirections) (n : ℕ)
    (hg : ∀ k≤n, EqOn ((normalizedRealReturn^[k]) (U t)) (F+(g k).val) (Icc (-1:ℝ) 1) ∧
      oldDirectionJetNorm 4 (g k)≤(1:ℝ)/100) :
    ∃ H : ℕ→ℝ×ℝ→ℝ, H 0=P ∧
      (∀ k≤n, OldSmoothReturnLift (H k) (fun s => (normalizedRealReturn^[k]) (U s)) t) ∧
      ∀ k<n, ∀ᶠ s in 𝓝 t, ∀ x, H (k+1) (s,x)=normalizedRealReturn (fun y => H k (s,y)) x := by
  classical
  let I := Icc (-1:ℝ) 1
  induction n with
  | zero =>
    exact ⟨fun _ => P,rfl,fun k hk => by
      have he : k=0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact hP, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨H,hH₀,hH,hSteps⟩ := ih (fun k hk => hg k (hk.trans (Nat.le_succ n)))
    let K := H n
    have hK := hH n le_rfl
    obtain ⟨d,hd,hDC⟩ := old_lift_displacement_continuous hK.smooth hK.even hK.tip
      B.branch.smoothF B.chart.evenF B.branch.critical_value 4
    have hEq : EqOn (d t).val (g n).val I := by
      intro x hx
      have h₁ := hK.agrees.self_of_nhds hx
      have h₂ := (hg n (Nat.le_succ n)).1 hx
      change K (t,x)=(normalizedRealReturn^[n]) (U t) x at h₁
      change (normalizedRealReturn^[n]) (U t) x=F x+(g n).val x at h₂
      rw [hd]
      change K (t,x)-F x=(g n).val x
      rw [h₁,h₂]
      ring
    have hNorm : oldDirectionJetNorm 4 (d t)≤(1:ℝ)/100 := by
      change ‖oldRealJetDense 4 (d t)‖≤_
      rw [oldRealJetDense_eq_of_eqOn 4 _ _ hEq]
      exact (hg n (Nat.le_succ n)).2
    have hGood : ∀ᶠ s in 𝓝 t, oldDirectionJetNorm 4 (d s)<(1:ℝ)/10 :=
      hDC.continuousAt.eventually (Iio_mem_nhds (hNorm.trans_lt (by norm_num)))
    have hS : K (t,1)≠0 := by
      have hv := (oldDirectionJetNorm_bound 4 (d t) 0 (by norm_num) 1 (by norm_num [I])).trans hNorm
      rw [iteratedDeriv_zero,hd,B.branch.right_endpoint] at hv
      exact ne_of_lt (by linarith only [(abs_le.mp hv).2,B.scale_interval.1])
    obtain ⟨L,hL,hLe,hLtip,hLnext⟩ :=
      exists_smooth_real_return_germ hK.smooth hK.even hK.tip t hS
    have hLactual : OldSmoothReturnLift L (fun s => (normalizedRealReturn^[n+1]) (U s)) t := by
      refine ⟨hL,hLe,hLtip,?_⟩
      filter_upwards [hLnext,hK.agrees,hGood] with s hs hMatch hSm
      have hMap : MapsTo (F+(d s).val) I I := B.small_even_perturbation_maps_old (d s)
        ⟨oldDirectionJetNorm_nonneg _ _,hSm.le⟩
        ((oldDirectionJetNorm_bound 4 (d s)).weaken (by decide : 2≤4) le_rfl)
      have hWhole : (fun y => K (s,y))=F+(d s).val := by
        funext y
        change K (s,y)=F y+(d s).val y
        rw [hd]
        ring
      rw [←hWhole] at hMap
      have hScale : MapsTo (fun x => K (s,1)*x) I I := by
        intro x hx
        apply abs_le.mp
        rw [abs_mul]
        exact mul_le_one₀ (abs_le.mpr (hMap (by norm_num [I]))) (abs_nonneg _) (abs_le.mpr hx)
      have hh := normalizedRealReturn_eqOn_preserved (by norm_num [I] : (1:ℝ)∈I)
        hScale hMap hMatch.symm
      intro x hx
      change L (s,x)=((normalizedRealReturn^[n+1]) (U s)) x
      rw [iterate_succ_apply',hs]
      exact (hh hx).symm
    let U' := fun k => if k=n+1 then L else H k
    refine ⟨U',by simp [U',hH₀],?_,?_⟩
    · intro k hk
      by_cases he : k=n+1
      · subst k
        simpa only [U',if_pos rfl] using hLactual
      · simpa only [U',if_neg he] using hH k (by omega)
    · intro k hk
      by_cases he : k=n
      · subst k
        simpa only [U',if_pos rfl,if_neg (Nat.ne_of_lt (Nat.lt_succ_self n))] using hLnext
      · have hk' : k<n := by omega
        simpa only [U',if_neg (show k+1≠n+1 by omega),if_neg (show k≠n+1 by omega)] using hSteps k hk'

#print axioms LanfordBranchSetup.real_actual_smooth_prefix

end
end FeigenbaumTangency
