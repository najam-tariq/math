import NT.DynamicalSystems.BasinCrisis.LiftedSecantWidths

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

theorem expansion_width_sum {d : ℕ→ℝ} {Λ : ℝ}
    (hΛ : 1<Λ) (h₀ : 0≤d 0) (hStep : ∀ j, Λ*d j≤d (j+1)) (n : ℕ) :
    (∑ j ∈ range n, d j)≤d n/(Λ-1) := by
  have h (n : ℕ) : (Λ-1)*(∑ j ∈ range n, d j)+d 0≤d n := by
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,mul_add]
      linarith only [ih,hStep j]
  exact (le_div_iff₀ (sub_pos.mpr hΛ)).mpr (by rw [mul_comm]; linarith only [h n,h₀])

private theorem coneBand_secant_jet_bound {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ} (hJet : HorizontalConeJetBounds L S Λ A B H)
    {p p' q q' : LiftState} (hp : p∈S) (hp' : p'∈S) (hq : q∈S) (hq' : q'∈S) :
    ‖averagedLiftDerivative L p p'-averagedLiftDerivative L q q'‖
      ≤H*(‖p'-p‖+‖q'-q‖+‖p-q‖) := by
  let U := averagedLiftDerivative L p p'
  let V := averagedLiftDerivative L q q'
  let D := fderiv ℝ L p
  let E := fderiv ℝ L q
  have hD' : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
  have hh := hS.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hD' y)
    (fun y hy => hJet.hessian y hy) hq hp
  change ‖U-V‖≤_
  have hTri : ‖U-V‖≤‖U-D‖+‖D-E‖+‖V-E‖ := by
    rw [show U-V=(U-D)+(D-E)-(V-E) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hP := (averagedLiftDerivative_cone hL hS hJet hp hp').2
  have hQ := (averagedLiftDerivative_cone hL hS hJet hq hq').2
  rw [mul_add,mul_add]
  exact hTri.trans (by dsimp [U,V,D,E]; linarith only [hP,hQ,hh])

set_option maxHeartbeats 1900000 in
/-- A finite interval-width comparison using exact averaged
secants. It needs only the endpoint cone and tracking
bounds, and does not assume differentiability of either curve. -/
theorem paired_secant_log_widths {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H) (hRoom : 2*(A+B)≤Λ)
    (p p' q q' : LiftState)
    (hp : ∀ j : ℕ, ((L^[j]) p)∈S) (hp' : ∀ j : ℕ, ((L^[j]) p')∈S)
    (hq : ∀ j : ℕ, ((L^[j]) q)∈S) (hq' : ∀ j : ℕ, ((L^[j]) q')∈S)
    (hP : 0<p'.1-p.1) (hP' : ‖p'.2-p.2‖≤p'.1-p.1)
    (hQ : 0<q'.1-q.1) (hQ' : ‖q'.2-q.2‖≤q'.1-q.1)
    {C : ℝ} (n : ℕ) (hTrack : (∑ j ∈ range n, ‖(L^[j]) p-(L^[j]) q‖)≤C) :
    let d := liftOrbitWidth L p p'
    let e := liftOrbitWidth L q q'
    let M := H*((d n+e n)/(Λ-1)+C)
    |(log (d n)-log (e n))-(log (d 0)-log (e 0))|≤(A*(4+(4/Λ)*M)+M)/Λ := by
  dsimp only
  let d := liftOrbitWidth L p p'
  let e := liftOrbitWidth L q q'
  let U := orbitSecantJet L p p'
  let V := orbitSecantJet L q q'
  let u j := normalizedSecant (liftOrbitGap L p p' j)
  let v j := normalizedSecant (liftOrbitGap L q q' j)
  have hΛ := zero_lt_one.trans hJet.expander
  have hD := positive_orbit_secants hL hS hJet p p' hp hp' hP hP'
  have hE := positive_orbit_secants hL hS hJet q q' hq hq' hQ hQ'
  have hu (j : ℕ) : ‖u j‖≤1 := normalizedSecant_norm (hD j).1 (hD j).2
  have hv (j : ℕ) : ‖v j‖≤1 := normalizedSecant_norm (hE j).1 (hE j).2
  have hU (j : ℕ) : LiftedConeOperator (U j) Λ A B :=
    (averagedLiftDerivative_cone hL hS hJet (hp j) (hp' j)).1
  have hV (j : ℕ) : LiftedConeOperator (V j) Λ A B :=
    (averagedLiftDerivative_cone hL hS hJet (hq j) (hq' j)).1
  have hConst (j : ℕ) : ‖U j-V j‖≤H*(d j+e j+‖(L^[j]) p-(L^[j]) q‖) := by
    have h := coneBand_secant_jet_bound hL hS hJet (hp j) (hp' j) (hq j) (hq' j)
    change ‖U j-V j‖≤H*(‖liftOrbitGap L p p' j‖+‖liftOrbitGap L q q' j‖+
      ‖(L^[j]) p-(L^[j]) q‖) at h
    rw [norm_liftOrbitGap_of_cone (hD j),norm_liftOrbitGap_of_cone (hE j)] at h
    exact h
  have hSD (j : ℕ) := secant_expansion_and_slope hL j (hD j).1
  have hSE (j : ℕ) := secant_expansion_and_slope hL j (hE j).1
  have hUD (j : ℕ) : Λ*d j≤d (j+1) := by
    change Λ*d j≤liftOrbitWidth L p p' (j+1)
    rw [(hSD j).1,mul_comm Λ]
    exact mul_le_mul_of_nonneg_left ((hU j).1 _ (hu j)).1 (hD j).1.le
  have hVE (j : ℕ) : Λ*e j≤e (j+1) := by
    change Λ*e j≤liftOrbitWidth L q q' (j+1)
    rw [(hSE j).1,mul_comm Λ]
    exact mul_le_mul_of_nonneg_left ((hV j).1 _ (hv j)).1 (hE j).1.le
  have hSum : (∑ j ∈ range n, ‖U j-V j‖)≤H*((d n+e n)/(Λ-1)+C) := by
    apply (sum_le_sum (fun j _ => hConst j)).trans
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hJet.hessian_nonneg
    simp only [Finset.sum_add_distrib,add_div]
    linarith only [expansion_width_sum hJet.expander (hD 0).1.le hUD n,
      expansion_width_sum hJet.expander (hE 0).1.le hVE n,hTrack]
  have hCompare := paired_horizontal_log_product_at U V u v hΛ hJet.horizontalCross_nonneg hRoom
    hu hv (fun j => ((hU j).1 _ (hu j)).1) (fun j => ((hV j).1 _ (hv j)).1)
    (fun j => ((hV j).1 _ (hv j)).2) (fun j z => ((hU j).2 z).1) (fun j z => ((hU j).2 z).2)
    (fun j => (hSD j).2) (fun j => (hSE j).2) n hSum
  have hProD : 0<(∏ j ∈ range n, (U j (1,u j)).1) :=
    Finset.prod_pos (fun j _ => hΛ.trans_le ((hU j).1 _ (hu j)).1)
  have hProE : 0<(∏ j ∈ range n, (V j (1,v j)).1) :=
    Finset.prod_pos (fun j _ => hΛ.trans_le ((hV j).1 _ (hv j)).1)
  have hDP : d n=d 0*(∏ j ∈ range n, (U j (1,u j)).1) := liftOrbitWidth_product hL (fun j => (hD j).1) n
  have hEP : e n=e 0*(∏ j ∈ range n, (V j (1,v j)).1) := liftOrbitWidth_product hL (fun j => (hE j).1) n
  have hChange : (log (d n)-log (e n))-(log (d 0)-log (e 0)) =
      log (∏ j ∈ range n, (U j (1,u j)).1)-log (∏ j ∈ range n, (V j (1,v j)).1) := by
    rw [hDP,hEP,log_mul (hD 0).1.ne' hProD.ne',log_mul (hE 0).1.ne' hProE.ne']
    ring
  change |(log (d n)-log (e n))-(log (d 0)-log (e 0))|≤_
  rw [hChange]
  exact hCompare

#print axioms expansion_width_sum
#print axioms paired_secant_log_widths

end
end BasinCrisis
