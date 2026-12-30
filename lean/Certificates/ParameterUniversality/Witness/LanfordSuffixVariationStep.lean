import Witness.LanfordHigherSuffix

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- Keep the third map jet and second velocity jet for the multiplier
calculation, in addition to the uniform time acceleration bound. -/
structure OldReturnTimeBudget (H : ℝ×ℝ→ℝ) (t M : ℝ) : Prop where
  map : FiniteJetBound 3 (fun x => H (t,x)) (Icc (-1:ℝ) 1) M
  velocity : FiniteJetBound 2 (fun x => deriv (fun s => H (s,x)) t) (Icc (-1:ℝ) 1) M
  acceleration : FiniteJetBound 0 (fun x => deriv (deriv (fun s => H (s,x))) t) (Icc (-1:ℝ) 1) M

/-- One exact return transfers all three time-variation budgets with a
constant depending only on the entry budget and the denominator margin. -/
theorem OldReturnTimeBudget.normalizedRealReturn
    {b M : ℝ} (hb : 0<b) (hM : 1≤M) :
    ∃ C≥1, ∀ (H K : ℝ×ℝ→ℝ) (t : ℝ),
      ContDiff ℝ shapeSmoothOrder H →
      OldReturnTimeBudget H t M →
      b≤|H (t,1)| →
      MapsTo (fun x => H (t,1)*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) →
      MapsTo (fun x => H (t,H (t,1)*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) →
      (∀ᶠ s in 𝓝 t, ∀ x, K (s,x)=FeigenbaumTangency.normalizedRealReturn (fun y => H (s,y)) x) →
      OldReturnTimeBudget K t C := by
  obtain ⟨S,hS,hHigh⟩ := higher_suffix_jets hb hM
  let T := b⁻¹*(M+2*M^2+(4*M^3+b⁻¹*M^2))
  let W := b⁻¹*(1+M+M^2+M/b)
  let Q := b⁻¹*(2*(1+M)+M*(1+M)^2+M*(2+M)+2*T)
  let C := max S (W*M+Q*M^2)
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hC : 1≤C := hS.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro H K t hH hB hs hU hV hEq
  let F := fun x => H (t,x)
  let v := fun x => deriv (fun s => H (s,x)) t
  let z := fun x => deriv (deriv (fun s => H (s,x))) t
  have hF : ContDiff ℝ shapeSmoothOrder F := hH.comp (contDiff_const.prodMk contDiff_id)
  have hv : ContDiff ℝ shapeSmoothOrder v := by
    have h := timeSlice_deriv_smooth_in_space hH 1 t
    simpa only [iteratedDeriv_one] using h
  have hnz : H (t,1)≠0 := abs_pos.mp (hb.trans_le hs)
  have hMapEq : (fun x => K (t,x))=FeigenbaumTangency.normalizedRealReturn F :=
    funext hEq.self_of_nhds
  have hVelEq : (fun x => deriv (fun s => K (s,x)) t)=normalizedRealReturnTangent F v := by
    funext x
    have he : (fun s => K (s,x)) =ᶠ[𝓝 t]
        fun s => FeigenbaumTangency.normalizedRealReturn (fun y => H (s,y)) x :=
      hEq.mono (fun s hs => hs x)
    rw [he.deriv_eq]
    exact normalizedRealReturn_first_time hH t x hnz
  have hAccEq (x : ℝ) : deriv (deriv (fun s => K (s,x))) t=
      normalizedRealReturnTangent F z x+normalizedRealReturnCurvature F v x := by
    have he : (fun s => K (s,x)) =ᶠ[𝓝 t]
        fun s => FeigenbaumTangency.normalizedRealReturn (fun y => H (s,y)) x :=
      hEq.mono (fun s hs => hs x)
    rw [he.deriv.deriv_eq]
    exact normalizedRealReturn_second_time hH t x hnz
  obtain ⟨jS,jT⟩ := hHigh F v hF hv hs hU hV hB.map hB.velocity
  have hMap₂ := hB.map.weaken (by decide : 2≤3) le_rfl
  have hVel₁ := hB.velocity.weaken (by decide : 1≤2) le_rfl
  have jW : FiniteJetBound 0 (normalizedRealReturnTangent F z) (Icc (-1:ℝ) 1) (W*M) :=
    normalizedRealReturnTangent_uniform_spatial_zero hb hM hM₀ hs hU hV hMap₂ hB.acceleration
  have jQ : FiniteJetBound 0 (normalizedRealReturnCurvature F v) (Icc (-1:ℝ) 1) (Q*M^2) :=
    normalizedRealReturnCurvature_uniform_weak hF hv hb hM hM₀ hs hU hV hMap₂ hVel₁
  refine ⟨?_,?_,?_⟩
  · rw [hMapEq]
    exact jS.weaken le_rfl (le_max_left _ _)
  · rw [hVelEq]
    exact jT.weaken le_rfl (le_max_left _ _)
  · intro i hi x hx
    rw [Nat.eq_zero_of_le_zero hi,iteratedDeriv_zero,hAccEq]
    have hW := jW 0 le_rfl x hx
    have hQ := jQ 0 le_rfl x hx
    rw [iteratedDeriv_zero] at hW hQ
    exact ((abs_add_le _ _).trans (add_le_add hW hQ)).trans
      (le_max_right _ _)

#print axioms OldReturnTimeBudget.normalizedRealReturn

/-- Changing the parameter by a linear factor of magnitude at most one
preserves the three entry budgets. -/
theorem OldReturnTimeBudget.rescale {H : ℝ×ℝ→ℝ} {c t M : ℝ}
    (hH : ContDiff ℝ shapeSmoothOrder H) (hc : |c|≤1) (hM : 0≤M)
    (h : OldReturnTimeBudget H (c*t) M) :
    OldReturnTimeBudget (fun p => H (c*p.1,p.2)) t M := by
  have hD (j : ℕ) (x : ℝ) :
      iteratedDeriv j (fun s => H (c*s,x)) t=c^j*iteratedDeriv j (fun s => H (s,x)) (c*t) := by
    have hh : ContDiff ℝ (j:WithTop ℕ∞) (fun s => H (s,x)) :=
      (hH.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact congrFun (iteratedDeriv_comp_const_mul hh c) t
  have hV : (fun x => deriv (fun s => H (c*s,x)) t) =
      fun x => c*deriv (fun s => H (s,x)) (c*t) := by
    funext x
    simpa only [iteratedDeriv_one,pow_one] using hD 1 x
  have hZ : (fun x => deriv (deriv (fun s => H (c*s,x))) t) =
      fun x => c^2*deriv (deriv (fun s => H (s,x))) (c*t) := by
    funext x
    simpa only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] using hD 2 x
  refine ⟨h.map,?_,?_⟩
  · change FiniteJetBound 2 (fun x => deriv (fun s => H (c*s,x)) t) _ _
    rw [hV]
    exact (h.velocity.const_mul_real c).weaken le_rfl (mul_le_of_le_one_left hM hc)
  · change FiniteJetBound 0 (fun x => deriv (deriv (fun s => H (c*s,x))) t) _ _
    rw [hZ]
    apply (h.acceleration.const_mul_real (c^2)).weaken le_rfl
    rw [abs_pow]
    exact mul_le_of_le_one_left hM (pow_le_one₀ (abs_nonneg _) hc)

#print axioms OldReturnTimeBudget.rescale

end
end FeigenbaumTangency
