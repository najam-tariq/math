import NT.DynamicalSystems.BasinCrisis.CoupledEscapeDistortion

namespace BasinCrisis

open Set Function Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Bounds on the actual derivatives of a coupled lift. The cone
is expressed by its unit horizontal component and a center slope
of norm at most one. Both cross blocks may be nonzero. -/
structure HorizontalConeJetBounds (F : ℝ×Z→ℝ×Z) (K : Set (ℝ×Z))
    (Λ A B H : ℝ) : Prop where
  expander : 1 < Λ
  horizontalCross_nonneg : 0 ≤ A
  centerBlock_nonneg : 0 ≤ B
  hessian_nonneg : 0 ≤ H
  curvature_room : A+B < Λ^2
  expansion : ∀ y∈K, ∀ v : Z, ‖v‖≤1 → Λ≤(fderiv ℝ F y (1,v)).1
  cone : ∀ y∈K, ∀ v : Z, ‖v‖≤1 → ‖(fderiv ℝ F y (1,v)).2‖≤(fderiv ℝ F y (1,v)).1
  horizontalCross : ∀ y∈K, ∀ v : Z, |(fderiv ℝ F y (0,v)).1|≤A*‖v‖
  centerBlock : ∀ y∈K, ∀ v : Z, ‖(fderiv ℝ F y (0,v)).2‖≤B*‖v‖
  hessian : ∀ y∈K, ‖fderiv ℝ (fderiv ℝ F) y‖≤H

private def liftedOrbit (F : ℝ×Z→ℝ×Z) (z : Z) (n : ℕ) (t : ℝ) : ℝ×Z :=
  (F^[n]) (t,z)

private def graphSlope (F : ℝ×Z→ℝ×Z) (z : Z) : ℕ→ℝ→Z
  | 0 => fun _ => 0
  | n+1 => fun t =>
    let V := fderiv ℝ F (liftedOrbit F z n t) (1,graphSlope F z n t)
    V.1⁻¹ • V.2

private def graphDirectional (F : ℝ×Z→ℝ×Z) (z : Z) (n : ℕ) (t : ℝ) : ℝ×Z :=
  fderiv ℝ F (liftedOrbit F z n t) (1,graphSlope F z n t)

private def horizontalCoordinate (F : ℝ×Z→ℝ×Z) (z : Z) (n : ℕ) (t : ℝ) : ℝ :=
  (liftedOrbit F z n t).1

private def graphJacobian (F : ℝ×Z→ℝ×Z) (z : Z) (n : ℕ) (t : ℝ) : ℝ :=
  (graphDirectional F z n t).1

private theorem scalar_fst_hasDerivAt {γ : ℝ→ℝ×Z} {v : ℝ×Z} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun r => (γ r).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ Z).hasFDerivAt.comp_hasDerivAt t h

private theorem scalar_snd_hasDerivAt {γ : ℝ→ℝ×Z} {v : ℝ×Z} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun r => (γ r).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ Z).hasFDerivAt.comp_hasDerivAt t h

/-- Differentiating the directional derivative along the lifted
curve gives the Hessian term plus the normalized curvature term. -/
private theorem directional_hasDerivAt (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {γ : ℝ→ℝ×Z} {v : ℝ→Z} {t d : ℝ} {κ : Z}
    (hγ : HasDerivAt γ (d • (1,v t)) t) (hv : HasDerivAt v (d • κ) t) :
    HasDerivAt (fun u => fderiv ℝ F (γ u) (1,v u))
      (d • (fderiv ℝ (fderiv ℝ F) (γ t) (1,v t) (1,v t)+fderiv ℝ F (γ t) (0,κ))) t := by
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
  have h₁ := (hD (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have h₂ : HasDerivAt (fun u => ((1:ℝ),v u)) (d • ((0:ℝ),κ)) t := by
    have he := (hasDerivAt_const t (1:ℝ)).prodMk hv
    simpa only [Prod.smul_mk,smul_eq_mul,mul_zero] using he
  have h := h₁.clm_apply h₂
  simpa only [Function.comp_def,map_smul,ContinuousLinearMap.smul_apply,smul_add] using h

private theorem norm_direction (v : Z) (hv : ‖v‖≤1) : ‖((1:ℝ),v)‖=1 := by
  change max ‖(1:ℝ)‖ ‖v‖=1
  rw [norm_one,max_eq_left hv]

set_option maxHeartbeats 900000 in
private theorem lifted_graph_jet (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H C : ℝ}
    (D : HorizontalConeJetBounds F K Λ A B H) (hC : 0≤C)
    (hCurv : 2*H+(A+B)*C≤Λ^2*C) (z : Z)
    (hK : ∀ n t, liftedOrbit F z n t∈K) :
    ∀ n t, let d := deriv (horizontalCoordinate F z n) t
      let v := graphSlope F z n t
      Λ^n≤d ∧ ‖v‖≤1 ∧ HasDerivAt (liftedOrbit F z n) (d • (1,v)) t ∧
        ∃ κ : Z, ‖κ‖≤C ∧ HasDerivAt (graphSlope F z n) (d • κ) t := by
  have hΛ : 0<Λ := zero_lt_one.trans D.expander
  have hDf : Differentiable ℝ F := hF.differentiable (by norm_num)
  intro n
  induction n with
  | zero =>
    intro t
    have h₁ : HasDerivAt (fun u : ℝ => (u,z)) ((1:ℝ),(0:Z)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hd : deriv (horizontalCoordinate F z 0) t=1 := (scalar_fst_hasDerivAt h₁).deriv
    have he : graphSlope F z 0=fun _ => 0 := rfl
    refine ⟨by simp only [hd,pow_zero,le_refl],by simp only [graphSlope,norm_zero,zero_le_one],
      ?_,0,by simpa only [norm_zero] using hC,?_⟩
    · simpa only [hd,graphSlope,one_smul] using h₁
    · simpa only [he,smul_zero] using hasDerivAt_const t (0:Z)
  | succ n ih =>
    intro t
    dsimp only
    let γ := liftedOrbit F z n
    let v := graphSlope F z n
    let d := deriv (horizontalCoordinate F z n) t
    let V := graphDirectional F z n
    let J := graphJacobian F z n t
    let Y := (V t).2
    let s := graphSlope F z (n+1) t
    obtain ⟨hd,hv,hγ,κ,hκ,hv'⟩ := ih t
    have hdt : 0<d := (pow_pos hΛ n).trans_le hd
    have hJ : Λ≤J := D.expansion _ (hK n t) _ hv
    have hp : 0<J := hΛ.trans_le hJ
    have hY : ‖Y‖≤J := D.cone _ (hK n t) _ hv
    have hs : s=J⁻¹ • Y := rfl
    have hsNorm : ‖s‖≤1 := by
      rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel₀ hp.ne')
    have hγEq : liftedOrbit F z (n+1)=F ∘ γ := by
      funext x
      exact iterate_succ_apply' F n (x,z)
    have hLift : HasDerivAt (liftedOrbit F z (n+1)) (d • V t) t := by
      rw [hγEq]
      simpa only [map_smul] using ((hDf (γ t)).hasFDerivAt.comp_hasDerivAt t hγ)
    have hNext : deriv (horizontalCoordinate F z (n+1)) t=d*J := (scalar_fst_hasDerivAt hLift).deriv
    refine ⟨?_,hsNorm,?_,?_⟩
    · rw [hNext,pow_succ]
      exact mul_le_mul hd hJ hΛ.le hdt.le
    · rw [hNext]
      have he : d • V t=(d*J) • ((1:ℝ),s) := by
        apply Prod.ext
        · change d*J=d*J*1
          ring
        · change d • Y=(d*J) • s
          rw [hs,smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
      rwa [he] at hLift
    · let Q := fderiv ℝ (fderiv ℝ F) (γ t) (1,v t) (1,v t)
      let Aκ := fderiv ℝ F (γ t) (0,κ)
      let T := Q+Aκ
      let κ' := (J^2)⁻¹ • (T.2-T.1 • s)
      have hV : HasDerivAt V (d • T) t := directional_hasDerivAt F hF hγ hv'
      have hJ' : HasDerivAt (graphJacobian F z n) (d*T.1) t := scalar_fst_hasDerivAt hV
      have hY' : HasDerivAt (fun u => (V u).2) (d • T.2) t := scalar_snd_hasDerivAt hV
      have hProd := (hJ'.inv hp.ne').smul hY'
      have hEq :
        J⁻¹ • (d • T.2)+(-(d*T.1)/J^2) • Y=(d*J) • κ' := by
        dsimp only [κ']
        rw [hs,smul_sub]
        simp only [smul_smul,smul_sub]
        rw [show d*J*((J^2)⁻¹*(T.1*J⁻¹))=d*T.1/J^2 by field_simp [hp.ne'] <;> ring,
          show d*J*(J^2)⁻¹=J⁻¹*d by field_simp [hp.ne']]
        rw [show -(d*T.1)/J^2=-(d*T.1/J^2) by ring,neg_smul,sub_eq_add_neg]
      have hκ' : ‖κ'‖≤C := by
        have hQ : ‖Q‖≤H := by
          have hn : ‖((1:ℝ),v t)‖=1 := norm_direction _ hv
          have hq := (fderiv ℝ (fderiv ℝ F) (γ t) (1,v t)).le_opNorm (1,v t)
          have hb := (fderiv ℝ (fderiv ℝ F) (γ t)).le_opNorm (1,v t)
          rw [hn,mul_one] at hq hb
          exact hq.trans (hb.trans (D.hessian _ (hK n t)))
        have hAκ : |Aκ.1|≤A*C :=
          (D.horizontalCross _ (hK n t) κ).trans (mul_le_mul_of_nonneg_left hκ D.horizontalCross_nonneg)
        have hBκ : ‖Aκ.2‖≤B*C :=
          (D.centerBlock _ (hK n t) κ).trans (mul_le_mul_of_nonneg_left hκ D.centerBlock_nonneg)
        have hT₁ : |T.1|≤H+A*C :=
          (abs_add_le _ _).trans (add_le_add ((norm_fst_le Q).trans hQ) hAκ)
        have hT₂ : ‖T.2‖≤H+B*C :=
          (norm_add_le _ _).trans (add_le_add ((norm_snd_le Q).trans hQ) hBκ)
        have hs' : ‖T.1 • s‖≤H+A*C := by
          rw [norm_smul,Real.norm_eq_abs]
          simpa only [mul_one] using mul_le_mul hT₁ hsNorm (norm_nonneg _)
            (add_nonneg D.hessian_nonneg (mul_nonneg D.horizontalCross_nonneg hC))
        have ht : ‖T.2-T.1 • s‖≤2*H+(A+B)*C := by
          have h := (norm_sub_le _ _).trans (add_le_add hT₂ hs')
          linarith only [h]
        have hJ₂ : Λ^2≤J^2 := pow_le_pow_left₀ hΛ.le hJ 2
        have hBnd : ‖T.2-T.1 • s‖≤J^2*C :=
          (ht.trans hCurv).trans (mul_le_mul_of_nonneg_right hJ₂ hC)
        dsimp only [κ']
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hBnd (by positivity)).trans_eq
          (by rw [←mul_assoc,inv_mul_cancel₀ (pow_pos hp 2).ne',one_mul])
      refine ⟨κ',hκ',?_⟩
      rw [hNext,←hEq]
      exact hProd

set_option maxHeartbeats 650000 in
/-- Only the horizontal Hessian contributes to variation of the
one-step horizontal Jacobian. The full Hessian still controls
the curvature of the center graph. -/
theorem lifted_horizontal_jacobian_sharp (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    {Hₓ : ℝ} (hHₓ : 0≤Hₓ)
    (hHorizontal : ∀ y∈K, ∀ v : Z, ‖v‖≤1 →
      |(fderiv ℝ (fderiv ℝ F) y (1,v) (1,v)).1|≤Hₓ)
    (z : Z) (hK : ∀ n t, (F^[n]) (t,z)∈K) :
    let g (n : ℕ) (t : ℝ) := (((F^[n]) (t,z))).1
    let L := (Hₓ+A*(2*H/(Λ^2-A-B)))/Λ
    ∃ (J : ℕ→ℝ→ℝ), g 0=id ∧ (∀ n, Differentiable ℝ (g n)) ∧
      (∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x) ∧ (∀ n x, Λ≤J n x) ∧
      ∀ n u v, |log (J n u)-log (J n v)|≤L*|g n u-g n v| := by
  dsimp only
  let g := horizontalCoordinate F z
  let J := graphJacobian F z
  let C := 2*H/(Λ^2-A-B)
  let L := (Hₓ+A*C)/Λ
  have hΛ : 0<Λ := zero_lt_one.trans D.expander
  have hRoom : 0<Λ^2-A-B := by linarith only [D.curvature_room]
  have hC : 0≤C := div_nonneg (by have := D.hessian_nonneg; positivity) hRoom.le
  have hCurv : 2*H+(A+B)*C≤Λ^2*C := by
    have hh : (Λ^2-A-B)*C=2*H := by
      dsimp only [C]
      field_simp [hRoom.ne']
    linarith only [hh]
  have hv := lifted_graph_jet F hF D hC hCurv z hK
  have hDiff (n : ℕ) : Differentiable ℝ (g n) := by
    intro t
    exact (scalar_fst_hasDerivAt (hv n t).2.2.1).differentiableAt
  have hStep (n : ℕ) (x : ℝ) : deriv (g (n+1)) x=J n x*deriv (g n) x := by
    have hh := (scalar_fst_hasDerivAt ((hF.differentiable (by norm_num) (liftedOrbit F z n x)).hasFDerivAt.comp_hasDerivAt
      x (hv n x).2.2.1)).deriv
    change deriv (g (n+1)) x=_
    have he : liftedOrbit F z (n+1)=F ∘ liftedOrbit F z n := by
      funext t
      exact iterate_succ_apply' F n (t,z)
    have he' : g (n+1)=fun t => (F (liftedOrbit F z n t)).1 := by
      funext t
      change (liftedOrbit F z (n+1) t).1=_
      exact congrArg Prod.fst (congrFun he t)
    rw [he']
    simpa only [J,graphJacobian,graphDirectional,g,Function.comp_apply,map_smul,
      Prod.smul_fst,smul_eq_mul,mul_comm] using hh
  have hJ (n : ℕ) (x : ℝ) : Λ≤J n x := D.expansion _ (hK n x) _ (hv n x).2.1
  refine ⟨J,rfl,hDiff,hStep,hJ,?_⟩
  intro n u v
  have hLogDeriv (t : ℝ) : ∃ a, HasDerivAt (fun x => log (J n x)) a t ∧ |a|≤L*deriv (g n) t := by
    let γ := liftedOrbit F z n
    let s := graphSlope F z n
    let d := deriv (g n) t
    obtain ⟨hd,hSlope,hγ,κ,hκ,hS⟩ := hv n t
    have hd₀ : 0<d := (pow_pos hΛ n).trans_le hd
    let Q := fderiv ℝ (fderiv ℝ F) (γ t) (1,s t) (1,s t)
    let V := fderiv ℝ F (γ t) (0,κ)
    have ht := scalar_fst_hasDerivAt (directional_hasDerivAt F hF hγ hS)
    have hD' : HasDerivAt (J n) (d*(Q+V).1) t := ht
    have hp : 0<J n t := hΛ.trans_le (hJ n t)
    refine ⟨_,hD'.log hp.ne',?_⟩
    have hQ : |Q.1|≤Hₓ := hHorizontal _ (hK n t) _ hSlope
    have hV : |V.1|≤A*C :=
      (D.horizontalCross _ (hK n t) κ).trans (mul_le_mul_of_nonneg_left hκ D.horizontalCross_nonneg)
    have hT : |(Q+V).1|≤Hₓ+A*C :=
      (abs_add_le _ _).trans (add_le_add hQ hV)
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos hd₀]
    calc
      _ ≤ (d*(Hₓ+A*C))/(J n t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hd₀.le) hp.le
      _ ≤ (d*(Hₓ+A*C))/Λ := div_le_div_of_nonneg_left
        (by have := D.horizontalCross_nonneg; positivity) hΛ (hJ n t)
      _ = _ := by dsimp only [L,d]; ring
  let a (t : ℝ) := log (J n t)
  have hAd : Differentiable ℝ a := fun t => (hLogDeriv t).choose_spec.1.differentiableAt
  have hAbs (t : ℝ) : |deriv a t|≤L*deriv (g n) t := by
    rw [((hLogDeriv t).choose_spec.1).deriv]
    exact (hLogDeriv t).choose_spec.2
  have hUpper : Monotone (fun t => L*g n t-a t) := by
    have hv (t : ℝ) := (((hDiff n) t).hasDerivAt.const_mul L).sub ((hAd t).hasDerivAt)
    apply monotone_of_deriv_nonneg (fun t => (hv t).differentiableAt)
    intro t
    rw [(hv t).deriv,sub_nonneg]
    exact (le_abs_self _).trans (hAbs t)
  have hLower : Monotone (fun t => L*g n t+a t) := by
    have hv (t : ℝ) := (((hDiff n) t).hasDerivAt.const_mul L).add ((hAd t).hasDerivAt)
    apply monotone_of_deriv_nonneg (fun t => (hv t).differentiableAt)
    intro t
    rw [(hv t).deriv]
    linarith only [(abs_le.mp (hAbs t)).1]
  have hMono : StrictMono (g n) := strictMono_of_deriv_pos fun t =>
    (pow_pos hΛ n).trans_le (hv n t).1
  change |a u-a v|≤L*|g n u-g n v|
  rcases le_total u v with huv|hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (hMono.monotone huv))]
    exact abs_le.mpr ⟨by linarith only [hUpper huv],by linarith only [hLower huv]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hMono.monotone hvu))]
    exact abs_le.mpr ⟨by linarith only [hLower hvu],by linarith only [hUpper hvu]⟩

/-- Uniform curvature yields the one-step logarithmic Jacobian
variation required by the distortion and escape theorem. -/
theorem lifted_horizontal_jacobian (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    (z : Z) (hK : ∀ n t, (F^[n]) (t,z)∈K) :
    let g (n : ℕ) (t : ℝ) := (((F^[n]) (t,z))).1
    ∃ (J : ℕ→ℝ→ℝ) (L : ℝ), 0≤L ∧ g 0=id ∧ (∀ n, Differentiable ℝ (g n)) ∧
      (∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x) ∧ (∀ n x, Λ≤J n x) ∧
      ∀ n u v, |log (J n u)-log (J n v)|≤L*|g n u-g n v| := by
  have hH (y : ℝ×Z) (hy : y∈K) (v : Z) (hv : ‖v‖≤1) :
      |(fderiv ℝ (fderiv ℝ F) y (1,v) (1,v)).1|≤H := by
    have hn := norm_direction v hv
    have h₁ := (fderiv ℝ (fderiv ℝ F) y (1,v)).le_opNorm (1,v)
    have h₂ := (fderiv ℝ (fderiv ℝ F) y).le_opNorm (1,v)
    rw [hn,mul_one] at h₁ h₂
    exact (norm_fst_le _).trans (h₁.trans (h₂.trans (D.hessian _ hy)))
  obtain ⟨J,h0,hDiff,hStep,hJ,hLog⟩ :=
    lifted_horizontal_jacobian_sharp F hF D D.hessian_nonneg hH z hK
  let L := (H+A*(2*H/(Λ^2-A-B)))/Λ
  have hL : 0≤L := div_nonneg
    (add_nonneg D.hessian_nonneg (mul_nonneg D.horizontalCross_nonneg
      (div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) (by linarith only [D.curvature_room]))))
    (zero_lt_one.trans D.expander).le
  exact ⟨J,L,hL,h0,hDiff,hStep,hJ,hLog⟩

/-- The length of an actual lifted image arc is bounded by its
horizontal width: the derivative has the expanding component
times a vector in the unit-slope cone, in the product max norm. -/
theorem lifted_orbit_distance_le_horizontal [CompleteSpace Z] (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    (z : Z) (hK : ∀ n t, (F^[n]) (t,z)∈K) (n : ℕ) (u v : ℝ) :
    dist ((F^[n]) (u,z)) ((F^[n]) (v,z)) ≤
      |((F^[n]) (u,z)).1-((F^[n]) (v,z)).1| := by
  let C := 2*H/(Λ^2-A-B)
  have hRoom : 0<Λ^2-A-B := by linarith only [D.curvature_room]
  have hC : 0≤C := div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) hRoom.le
  have hCurv : 2*H+(A+B)*C≤Λ^2*C := by
    have h : (Λ^2-A-B)*C=2*H := by dsimp only [C]; field_simp [hRoom.ne']
    linarith only [h]
  let γ := liftedOrbit F z n
  let g := horizontalCoordinate F z n
  have hI (j : ℕ) : ContDiff ℝ 2 (F^[j]) := by
    induction j with
    | zero => exact contDiff_id
    | succ j ih =>
      rw [iterate_succ']
      exact hF.comp ih
  have hγ : ContDiff ℝ 2 γ :=
    (hI n).comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ 2 g := contDiff_fst.comp hγ
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hL (t : ℝ) : ‖deriv γ t‖=deriv g t := by
    obtain ⟨hexp,hv,hcurve,_⟩ := lifted_graph_jet F hF D hC hCurv z hK n t
    have hpos := (pow_pos (zero_lt_one.trans D.expander) n).le.trans hexp
    rw [hcurve.deriv,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,norm_direction _ hv,mul_one]
  have hDiff (a b : ℝ) (hab : a≤b) : dist (γ b) (γ a) ≤ |g b-g a| := by
    have hγInt := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hγ.differentiable (by norm_num) t)) (hγ'.intervalIntegrable a b)
    have hgInt := intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hg.differentiable (by norm_num) t)) (hg'.intervalIntegrable a b)
    have hN := intervalIntegral.norm_integral_le_integral_norm
      (f:=deriv γ) (μ:=volume) hab
    have hEq : (fun t => ‖deriv γ t‖)=deriv g := funext hL
    rw [hEq,hγInt,hgInt] at hN
    exact (by simpa only [dist_eq_norm] using hN.trans (le_abs_self (g b-g a)))
  change dist (γ u) (γ v) ≤ |g u-g v|
  rcases le_total u v with hn|hn
  · rw [dist_comm,abs_sub_comm]
    exact hDiff u v hn
  · exact hDiff v u hn

set_option maxHeartbeats 600000 in
/-- A sharper cone bound on one center observation propagates
along the actual images of the horizontal line without
changing the bounds on the other center directions. -/
theorem lifted_center_observable_width (F : ℝ×Z→ℝ×Z) (hF : ContDiff ℝ 2 F)
    {K : Set (ℝ×Z)} {Λ A B H : ℝ} (D : HorizontalConeJetBounds F K Λ A B H)
    (ψ : Z→L[ℝ] ℝ) {S : ℝ} (hS : 0≤S)
    (hStep : ∀ y∈K, ∀ v : Z, ‖v‖≤1 → |ψ v|≤S →
      |ψ ((fderiv ℝ F y (1,v)).2)|≤S*((fderiv ℝ F y (1,v)).1))
    (z : Z) (hK : ∀ n t, (F^[n]) (t,z)∈K) (n : ℕ) (u v : ℝ) :
    |ψ (((F^[n]) (u,z)).2)-ψ (((F^[n]) (v,z)).2)|≤
      S*|((F^[n]) (u,z)).1-((F^[n]) (v,z)).1| := by
  let C := 2*H/(Λ^2-A-B)
  have hRoom : 0 < Λ^2-A-B := by linarith only [D.curvature_room]
  have hC : 0≤C := div_nonneg (mul_nonneg (by norm_num) D.hessian_nonneg) hRoom.le
  have hCurv : 2*H+(A+B)*C≤Λ^2*C := by
    have h : (Λ^2-A-B)*C=2*H := by dsimp only [C]; field_simp [hRoom.ne']
    linarith only [h]
  have hΛ : 0 < Λ := zero_lt_one.trans D.expander
  have hJet := lifted_graph_jet F hF D hC hCurv z hK
  have hObs (m : ℕ) (t : ℝ) : |ψ (graphSlope F z m t)|≤S := by
    induction m with
    | zero => simpa only [graphSlope,map_zero,abs_zero] using hS
    | succ m ih =>
      let y := liftedOrbit F z m t
      let w := graphSlope F z m t
      let V := fderiv ℝ F y (1,w)
      have hw := (hJet m t).2.1
      have hJ : 0 < V.1 := hΛ.trans_le (D.expansion _ (hK m t) _ hw)
      change |ψ (V.1⁻¹ • V.2)|≤S
      rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hJ.le)]
      calc
        _ ≤ V.1⁻¹*(S*V.1) :=
          mul_le_mul_of_nonneg_left (hStep _ (hK m t) _ hw ih) (inv_nonneg.mpr hJ.le)
        _ = S := by field_simp [hJ.ne']
  let g := horizontalCoordinate F z n
  let f (t : ℝ) := ψ ((liftedOrbit F z n t).2)
  have hg (t : ℝ) : DifferentiableAt ℝ g t := (scalar_fst_hasDerivAt (hJet n t).2.2.1).differentiableAt
  have hf (t : ℝ) : HasDerivAt f (deriv g t*ψ (graphSlope F z n t)) t := by
    have hd := scalar_snd_hasDerivAt (hJet n t).2.2.1
    simpa only [Prod.smul_snd,map_smul,smul_eq_mul] using ψ.hasFDerivAt.comp_hasDerivAt t hd
  have hGDP (t : ℝ) : 0 < deriv g t := (pow_pos hΛ n).trans_le (hJet n t).1
  have hD (t : ℝ) : |deriv f t|≤S*deriv g t := by
    rw [(hf t).deriv,abs_mul,abs_of_pos (hGDP t),mul_comm S]
    exact mul_le_mul_of_nonneg_left (hObs n t) (hGDP t).le
  have hMinus : Monotone (fun t => S*g t-f t) := by
    apply monotone_of_deriv_nonneg
      (fun t => (((hg t).hasDerivAt.const_mul S).sub (hf t)).differentiableAt)
    intro t
    rw [(((hg t).hasDerivAt.const_mul S).sub (hf t)).deriv,sub_nonneg,←(hf t).deriv]
    exact (le_abs_self _).trans (hD t)
  have hPlus : Monotone (fun t => S*g t+f t) := by
    apply monotone_of_deriv_nonneg
      (fun t => (((hg t).hasDerivAt.const_mul S).add (hf t)).differentiableAt)
    intro t
    rw [(((hg t).hasDerivAt.const_mul S).add (hf t)).deriv,←(hf t).deriv]
    linarith only [(abs_le.mp (hD t)).1]
  have hM := (strictMono_of_deriv_pos hGDP).monotone
  change |f u-f v|≤S*|g u-g v|
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hM h))]
    exact abs_le.mpr ⟨by linarith only [hMinus h],by linarith only [hPlus h]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hM h))]
    exact abs_le.mpr ⟨by linarith only [hPlus h],by linarith only [hMinus h]⟩

#print axioms lifted_horizontal_jacobian_sharp
#print axioms lifted_horizontal_jacobian
#print axioms lifted_orbit_distance_le_horizontal
#print axioms lifted_center_observable_width

end
end BasinCrisis
