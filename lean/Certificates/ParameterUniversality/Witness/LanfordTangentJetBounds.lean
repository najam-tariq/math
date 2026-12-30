import Witness.LanfordAffineReturnJetLimit
import Witness.LanfordAdaptedPairStep

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem normalizedReturn_smooth {G : ℝ→ℝ} (hG : ContDiff ℝ shapeSmoothOrder G) :
    ContDiff ℝ shapeSmoothOrder (normalizedRealReturn G) :=
  (hG.comp (hG.comp (contDiff_const.mul contDiff_id))).div_const _

private theorem oldDirectionJetNorm_scaled (i : ℕ) (t : ℝ) (h : oldSmoothEvenDirections) :
    oldDirectionJetNorm i (t • h)=|t| * oldDirectionJetNorm i h := by
  change ‖oldRealJetDense i (t • h)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  rfl

private theorem affine_dir_val (F : ℝ→ℝ) (g h : oldSmoothEvenDirections) (t : ℝ) :
    F+(g+t • h).val = fun x => (F+g.val) x+t*h.val x := by
  funext x
  change F x+(g.val x+t*h.val x)=F x+g.val x+t*h.val x
  ring

private theorem mul_inv_bound_of_abs {t a c : ℝ} (ht : 0<t) (h : |a|≤ t*c) :
    |t⁻¹*a|≤ c := by
  rw [abs_mul,abs_inv,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq
    (by rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])

/-- The first variation at a nearby map satisfies the mixed third-jet
defect and the contractive top fourth-jet estimate. The pointwise spatial
jet limits turn the already checked finite secants into tangent estimates. -/
theorem LanfordBranchSetup.real_nearby_tangent_jet_bounds
    {u : ℝ} {ν : ℕ → ℝ} {F ψ W U : ℝ → ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {J : ℝ} (hJ : 0≤ J) :
    ∃ η>0, ∃ K≥0, ∃ C≥0, ∀ (g h : oldSmoothEvenDirections) (E : ℝ),
      0<E → E≤η → oldDirectionJetNorm 4 g≤ E/2 →
      (∀ x∈Icc (-1:ℝ) 1, |iteratedDeriv 5 (F+g.val) x|≤ J) →
      ∃ d : oldSmoothEvenDirections, d.val=normalizedRealReturnTangent (F+g.val) h.val ∧
        ‖oldRealJetDense 3 d-B.realJetLinearReturn 3 (oldRealJetDense 3 h)‖≤
          K*E*oldDirectionJetNorm 4 h ∧
        oldDirectionJetNorm 4 d≤ max (oldDirectionJetNorm 3 d)
          ((7:ℝ)/10*oldDirectionJetNorm 4 h+C*oldDirectionJetNorm 3 h) := by
  obtain ⟨ε,hε,K,hK,hW⟩ := B.real_return_two_input_remainder 3
  obtain ⟨C,hC,hTop⟩ := B.real_nonlinear_top_fourth_secant_bound HB hJ
  let η := min ε (1/100)
  refine ⟨η,lt_min hε (by norm_num),K,hK,C,hC,?_⟩
  intro g h E hE hη hg hj₅
  let I := Icc (-1:ℝ) 1
  let G := F+g.val
  have hEε := hη.trans (min_le_left _ _)
  have hE₀ := hη.trans (min_le_right _ _)
  have hgE : oldDirectionJetNorm 4 g≤ E := hg.trans (by linarith only [hE])
  have hG := B.branch.smoothF.add g.property.1
  have hGe : Function.Even G := fun x => by simp only [G,Pi.add_apply,B.chart.evenF x,g.property.2.1 x]
  have hG₀ : G 0=1 := by simp only [G,Pi.add_apply,B.branch.critical_value,g.property.2.2,add_zero]
  have hS : G 1≠0 := by
    have h1 : (1:ℝ)∈I := by norm_num [I]
    have hd := (oldDirectionJetNorm_bound 4 g 0 (by norm_num) 1 h1).trans (hgE.trans hE₀)
    rw [iteratedDeriv_zero] at hd
    apply ne_of_lt
    change F 1+g.val 1<0
    rw [B.branch.right_endpoint]
    linarith only [B.scale_interval.1,(abs_le.mp hd).2,hE₀]
  let d := normalizedRealTangentOnDirections hG hGe hG₀ hS h
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let N := oldDirectionJetNorm 4 h
  let δ := E/(2*(N+1))
  have hN : 0≤ N := oldDirectionJetNorm_nonneg _ _
  have hN₁ : 0<2*(N+1) := by linarith only [hN]
  have hδ : 0<δ := div_pos hE hN₁
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t∈Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have hJg : FiniteJetBound 4 g.val I (E/2) :=
    (oldDirectionJetNorm_bound 4 g).weaken le_rfl hg
  have hJtg (t : ℝ) (ht : t∈Ioo 0 δ) : FiniteJetBound 4 (g+t • h).val I E := by
    have hp : |t| * N≤ E/2 := by
      rw [abs_of_pos ht.1]
      have h' := (lt_div_iff₀ hN₁).1 ht.2
      nlinarith only [h',ht.1]
    have hhs : ContDiff ℝ shapeSmoothOrder h.val := h.property.1
    have hJ := FiniteJetBound.add g.property.1 (contDiff_const.mul hhs) hJg
      ((oldDirectionJetNorm_bound 4 h).const_mul_real t)
    exact hJ.weaken le_rfl (by linarith only [hp])
  have hDiff (t : ℝ) : (g+t • h).val-g.val=fun x => t*h.val x := by
    funext x
    change g.val x+t*h.val x-g.val x=_
    ring
  let R := fun t : ℝ => normalizedRealReturn (F+(g+t • h).val)
  have hR (t : ℝ) : ContDiff ℝ shapeSmoothOrder (R t) :=
    normalizedReturn_smooth (B.branch.smoothF.add (g+t • h).property.1)
  have hR₀ : R 0=normalizedRealReturn G := by simp only [R,zero_smul,add_zero,G]
  have hLim (i : ℕ) (x : ℝ) : Tendsto
      (fun t => t⁻¹*(iteratedDeriv i (R t) x-iteratedDeriv i (R 0) x))
      (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv i d.val x)) := by
    rw [hR₀]
    simp_rw [R,affine_dir_val F g h]
    exact normalizedRealReturn_affine_jet_limit hG h.property.1 hGe h.property.2.1 hG₀ h.property.2.2 hS i x
  have hSupp (i : ℕ) (hi : i≤3) (x : ℝ) (hx : x∈I) :
      |iteratedDeriv i (d-A h).val x|≤ K*E*N := by
    have hX : iteratedDeriv i (d-A h).val x =
        iteratedDeriv i d.val x-iteratedDeriv i (A h).val x := by
      change iteratedDeriv i (d.val-(A h).val) x=_
      rw [iteratedDeriv_sub (d.property.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        ((A h).property.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    rw [hX]
    apply le_of_tendsto ((hLim i x).sub_const (iteratedDeriv i (A h).val x)).abs
    filter_upwards [hSmall] with t ht
    have hJ₂ : FiniteJetBound 4 ((g+t • h).val-g.val) I (|t| * N) := by
      rw [hDiff]
      exact (oldDirectionJetNorm_bound 4 h).const_mul_real t
    have H := hW g (g+t • h) E (|t| * N) ⟨hE.le,hEε⟩
      (mul_nonneg (abs_nonneg _) hN)
      (hJg.weaken (by decide : max 2 (3+1)≤4) (by linarith only [hE]))
      ((hJtg t ht).weaken (by decide : max 2 (3+1)≤4) le_rfl) hJ₂ i hi x hx
    have he : normalizedRealReturnTangent F ((g+t • h).val-g.val)
        = fun y => t*(A h).val y := by
      rw [hDiff]
      change normalizedRealReturnTangent F (t • h.val)=t • normalizedRealReturnTangent F h.val
      exact map_smul _ _ _
    change |iteratedDeriv i (fun y => R t y-normalizedRealReturn G y-
      normalizedRealReturnTangent F ((g+t • h).val-g.val) y) x|≤_ at H
    rw [←hR₀] at H
    change |iteratedDeriv i (R t-R 0-normalizedRealReturnTangent F ((g+t • h).val-g.val)) x|≤_ at H
    have hn : (i:WithTop ℕ∞)≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
    have hD : ContDiff ℝ shapeSmoothOrder (R t-R 0) := (hR t).sub (hR 0)
    have hMul : ContDiff ℝ shapeSmoothOrder (fun y => t*(A h).val y) :=
      contDiff_const.mul (show ContDiff ℝ shapeSmoothOrder (A h).val from (A h).property.1)
    rw [he,iteratedDeriv_sub (hD.of_le hn).contDiffAt (hMul.of_le hn).contDiffAt,
      iteratedDeriv_sub ((hR t).of_le hn).contDiffAt ((hR 0).of_le hn).contDiffAt,
      iteratedDeriv_const_mul_field,abs_of_pos ht.1] at H
    have hb := mul_inv_bound_of_abs ht.1 (show
      |iteratedDeriv i (R t) x-iteratedDeriv i (R 0) x-t*iteratedDeriv i (A h).val x|
        ≤ t*(K*E*N) from H.trans_eq (by ring))
    convert hb using 2
    field_simp [ht.1.ne']
  have hFourth (x : ℝ) (hx : x∈I) :
      |iteratedDeriv 4 d.val x|≤(7:ℝ)/10*N+C*oldDirectionJetNorm 3 h := by
    apply le_of_tendsto (hLim 4 x).abs
    filter_upwards [hSmall] with t ht
    have hh₄ : oldDirectionJetNorm 4 (g+t • h)≤ E :=
      (oldRealFullJet_norm_iff 4 (g+t • h).val (g+t • h).property.1 hE.le).2 (hJtg t ht)
    have H := hTop g (g+t • h) (hgE.trans hE₀) (hh₄.trans hE₀) hj₅ x hx
    change |iteratedDeriv 4 (R t-normalizedRealReturn G) x|≤_ at H
    rw [←hR₀] at H
    rw [iteratedDeriv_sub ((hR t).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((hR 0).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      add_sub_cancel_left,oldDirectionJetNorm_scaled,oldDirectionJetNorm_scaled,abs_of_pos ht.1] at H
    exact mul_inv_bound_of_abs ht.1 (H.trans_eq (by ring))
  refine ⟨d,rfl,?_,?_⟩
  · rw [B.realJetLinearReturn_dense]
    change ‖oldRealFullJetLinear 3 d-oldRealFullJetLinear 3 (A h)‖≤_
    rw [←(oldRealFullJetLinear 3).map_sub]
    exact (oldRealFullJet_norm_iff 3 (d-A h).val (d-A h).property.1
      (mul_nonneg (mul_nonneg hK hE.le) hN)).2 hSupp
  · apply (oldRealFullJet_norm_iff 4 d.val d.property.1
      ((oldDirectionJetNorm_nonneg 3 d).trans (le_max_left _ _))).2
    intro j hj x hx
    by_cases hl : j≤3
    · exact (oldDirectionJetNorm_bound 3 d j hl x hx).trans (le_max_left _ _)
    · have hp : j=4 := by omega
      rw [hp]
      exact (hFourth x hx).trans (le_max_right _ _)

#print axioms LanfordBranchSetup.real_nearby_tangent_jet_bounds

end
end FeigenbaumTangency
