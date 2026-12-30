import Witness.LanfordJetCompositionRemainder

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- Uniform first- and second-order control when both factors of a real
composition move. Only one additional jet of the outer perturbation is used. -/
theorem exists_finiteJet_perturbed_comp_bound {f g : ℝ→ℝ} (n : ℕ) {I J : Set ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hI : IsCompact I) (hJc : IsCompact J) (hJ : Convex ℝ J) (hgm : MapsTo g I J) :
    ∃ C≥1, ∀ (h k : ℝ→ℝ), ContDiff ℝ shapeSmoothOrder h → ContDiff ℝ shapeSmoothOrder k →
      MapsTo k I J → ∀ E∈Icc (0:ℝ) 1,
        FiniteJetBound (n+1) h J E → FiniteJetBound n (k-g) I E →
        FiniteJetBound n (((f+h) ∘ k)-(f ∘ g)) I (C*E) ∧
        FiniteJetBound n (fun x => (f+h) (k x)-f (g x)-h (g x)-deriv f (g x)*(k x-g x))
          I (C*E^2) := by
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hfd' := (contDiff_infty_iff_deriv.mp hfd).2
  obtain ⟨U,hU,hUj⟩ := exists_finite_jet_bound hg n hI
  obtain ⟨P,hP,hPj⟩ := exists_finite_jet_bound hfd n hJc
  obtain ⟨Q,hQ,hQj⟩ := exists_finite_jet_bound hfd' n hJc
  let D := U+1
  let S := (n.factorial:ℝ)*D^n
  let R := (2:ℝ)^n
  let C := max 1 (max (R*(S*P)+S) (R^2*(S*Q)+R*S))
  have hD : 1≤D := by dsimp [D]; linarith only [hU]
  refine ⟨C,le_max_left _ _,fun h k hh hk hkm E hE hhj hkδ => ?_⟩
  have hgD : FiniteJetBound n g I D := FiniteJetBound.weaken hUj le_rfl (show U≤D by dsimp [D]; linarith)
  have hkD : FiniteJetBound n k I D := (FiniteJetBound.of_sub_left hk hg hkδ hUj).weaken le_rfl
    (show E+U≤D by dsimp [D]; linarith only [hE.2])
  have hδf := finiteJet_comp_difference hf hg hk hJ hgm hkm (by linarith only [hP]) hD hE.1
    hPj hgD hkD hkδ
  have hhk := FiniteJetBound.comp_fixed hh hk hkm hE.1 hD
    (hhj.weaken (Nat.le_succ _) le_rfl) hkD
  have hFirst := FiniteJetBound.add ((hf.comp hk).sub (hf.comp hg)) (hh.comp hk) hδf hhk
  have hδF := finiteJet_comp_linear_remainder hf hg hk hJ hgm hkm (by linarith only [hQ]) hD hE.1
    hQj hgD hkD hkδ
  have hδh := finiteJet_comp_difference hh hg hk hJ hgm hkm hE.1 hD hE.1 hhj.derivative hgD hkD hkδ
  have hRemS : ContDiff ℝ shapeSmoothOrder
      (fun x => f (k x)-f (g x)-deriv f (g x)*(k x-g x)) :=
    ((hf.comp hk).sub (hf.comp hg)).sub ((hfd.comp hg).mul (hk.sub hg))
  have hSecond := FiniteJetBound.add hRemS ((hh.comp hk).sub (hh.comp hg)) hδF hδh
  constructor
  · have he : (fun x => (f ∘ k) x-(f ∘ g) x+(h ∘ k) x) = ((f+h) ∘ k)-(f ∘ g) := by
      funext x
      change f (k x)-f (g x)+h (k x)=f (k x)+h (k x)-f (g x)
      ring
    rw [he] at hFirst
    refine hFirst.weaken le_rfl ?_
    change (R*(S*P))*E+S*E≤C*E
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE.1
  · have he :
        (fun x => (f (k x)-f (g x)-deriv f (g x)*(k x-g x))+((h ∘ k) x-(h ∘ g) x)) =
        (fun x => (f+h) (k x)-f (g x)-h (g x)-deriv f (g x)*(k x-g x)) := by
      funext x
      change f (k x)-f (g x)-deriv f (g x)*(k x-g x)+(h (k x)-h (g x)) =
        f (k x)+h (k x)-f (g x)-h (g x)-deriv f (g x)*(k x-g x)
      ring
    rw [he] at hSecond
    refine hSecond.weaken le_rfl ?_
    change R^2*(S*Q)*E^2+R*(S*E)*E≤C*E^2
    calc
      _ = (R^2*(S*Q)+R*S)*E^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)

theorem finiteJet_bound_scaled_id {m : ℕ} {c : ℝ} :
    FiniteJetBound m (fun x : ℝ => c*x) (Icc (-1:ℝ) 1) |c| := by
  have hid : FiniteJetBound m (fun x : ℝ => x) (Icc (-1:ℝ) 1) 1 := by
    intro j _ x hx
    cases j with
    | zero => simpa only [iteratedDeriv_zero] using abs_le.mpr hx
    | succ j =>
      rw [iteratedDeriv_succ']
      change |iteratedDeriv j (deriv (id : ℝ→ℝ)) x| ≤ 1
      rw [show deriv (id : ℝ→ℝ) = fun _ => 1 from funext deriv_id]
      cases j with
      | zero => norm_num
      | succ j =>
        rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 from
          funext fun y => deriv_const y 1]
        simp
  simpa only [mul_one] using hid.const_mul_real c

/-- The certified base slope at the tip gives a uniform invariant old
interval even for perturbations whose value at the tip is exactly zero. -/
theorem LanfordBranchSetup.small_even_perturbation_maps_old
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (h : oldSmoothEvenDirections) {E : ℝ}
    (hE : E∈Icc (0:ℝ) (1/10)) (hJ : FiniteJetBound 2 h.val (Icc (-1:ℝ) 1) E) :
    MapsTo (F+h.val) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  have hh := h.property.1
  have hd := (contDiff_infty_iff_deriv.mp hh).2
  have h0d : deriv h.val 0=0 := by
    have hA := even_derivative_odd h.property.2.1 (0:ℝ)
    rw [neg_zero] at hA
    linarith only [hA]
  have h2 (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : ‖deriv (deriv h.val) x‖≤E := by
    rw [Real.norm_eq_abs]
    have h := hJ 2 le_rfl x ⟨by linarith only [hx.1],hx.2⟩
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at h
    exact h
  have hOneDeriv (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : |deriv h.val x| ≤ E*x := by
    have hB := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hd.differentiable (by simp) s)
      h2 (convex_Icc (0:ℝ) 1) (by norm_num : (0:ℝ)∈Icc 0 1) hx
    simpa only [h0d,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] using hB
  have hG := B.branch.smoothF.add hh
  have hAnti : AntitoneOn (F+h.val) (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hG.continuous.continuousOn
      (hG.differentiable (by simp [shapeSmoothOrder])).differentiableOn
    intro x hx
    have hx' := interior_subset hx
    rw [deriv_fun_add (B.branch.smoothF.differentiable (by simp [shapeSmoothOrder]) x)
      (hh.differentiable (by simp [shapeSmoothOrder]) x)]
    have hbd := (le_abs_self _).trans (hOneDeriv x hx')
    nlinarith only [hbd,B.slope x hx',hE.2,hx'.1]
  have hMin : -1 ≤ (F+h.val) 1 := by
    have hh1 : |h.val 1|≤E := by
      simpa only [iteratedDeriv_zero] using hJ 0 (by norm_num) 1 (by norm_num)
    change -1≤F 1+h.val 1
    rw [B.branch.right_endpoint]
    linarith only [(abs_le.mp hh1).1,B.scale_interval.2,hE.2]
  have hMax : (F+h.val) 0=1 := by
    change F 0+h.val 0=1
    rw [B.branch.critical_value,h.property.2.2,add_zero]
  have hEven : Function.Even (F+h.val) := by
    intro x
    simp only [Pi.add_apply,B.chart.evenF x,h.property.2.1 x]
  intro x hx
  have hAbs : |x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr hx⟩
  have hX : (F+h.val) x=(F+h.val) |x| := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),hEven]
  rw [hX]
  exact ⟨hMin.trans (hAnti hAbs (by norm_num) hAbs.2),
    (hAnti (by norm_num) hAbs hAbs.1).trans_eq hMax⟩

#print axioms exists_finiteJet_perturbed_comp_bound
#print axioms LanfordBranchSetup.small_even_perturbation_maps_old
end
end FeigenbaumTangency
