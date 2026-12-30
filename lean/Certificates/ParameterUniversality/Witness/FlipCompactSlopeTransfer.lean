import Witness.LanfordFlipUniformSlopes

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter
open scoped Topology

/-- A common curvature bound on the approximants suffices. The limiting
derivative only needs joint continuity on the larger compact rectangle. -/
theorem uniform_slopes_of_compact_reference
    {I : Set ℝ} (hI : IsCompact I) {a b u v C : ℝ} (ha : a≤u) (hb : v<b) (hC : 0≤C)
    {F : ℕ→ℝ→ℝ→ℝ} {G : ℝ→ℝ→ℝ}
    (hV : ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Icc a b, |F n s x-G s x|≤ε)
    (hD : ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Icc a b, DifferentiableAt ℝ (F n s) x ∧
      DifferentiableAt ℝ (deriv (F n s)) x ∧ |deriv (deriv (F n s)) x|≤C)
    (hG : ∀ s∈I, ∀ x∈Icc a b, DifferentiableAt ℝ (G s) x)
    (hG' : ContinuousOn (fun z : ℝ×ℝ => deriv (G z.1) z.2) (I ×ˢ Icc a b)) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ s∈I, ∀ x∈Icc u v, |deriv (F n s) x-deriv (G s) x|≤ε := by
  intro ε hε
  obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuousOn_iff.mp
    ((hI.prod isCompact_Icc).uniformContinuousOn_of_continuous hG') (ε/3) (by positivity)
  let d := min δ (min (b-v) (ε/(3*(C+1))))
  have hd : 0<d := lt_min hδ (lt_min (sub_pos.mpr hb) (by positivity))
  have hδ' : d≤δ := min_le_left _ _
  have hdb : d≤b-v := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d≤ε/(3*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hCd : C*d≤ε/3 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<3*(C+1))).mp hde
    nlinarith only [h,hd]
  filter_upwards [hV (ε*d/6) (by positivity),hD] with n hval hdif s hs x hx
  have hsub : Icc x (x+d)⊆Icc a b := fun y hy =>
    ⟨ha.trans (hx.1.trans hy.1),by linarith only [hdb,hx.2,hy.2]⟩
  have hlt : x<x+d := lt_add_of_pos_right _ hd
  have hx' := hsub (left_mem_Icc.mpr hlt.le)
  let E := F n s - G s
  have hE (t : ℝ) (ht : t∈Icc x (x+d)) : DifferentiableAt ℝ E t :=
    (hdif s hs t (hsub ht)).1.sub (hG s hs t (hsub ht))
  obtain ⟨y,hy,hsl⟩ := exists_deriv_eq_slope E hlt
    (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hE t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hy' := hsub (Ioo_subset_Icc_self hy)
  have hmid : |deriv (F n s) y-deriv (G s) y|≤ε/3 := by
    rw [←deriv_sub (hdif s hs y hy').1 (hG s hs y hy'),hsl,add_sub_cancel_left,abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have h1 : |E x|≤ε*d/6 := hval s hs x hx'
    have h2 : |E (x+d)|≤ε*d/6 := hval s hs _ (hsub (right_mem_Icc.mpr hlt.le))
    exact (abs_sub _ _).trans (by linarith only [h1,h2])
  have hsmall : dist (s,y) (s,x)<δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
    exact max_lt hδ (by linarith only [hy.2,hδ'])
  have hlim : |deriv (G s) y-deriv (G s) x|<ε/3 := by
    simpa only [Real.dist_eq] using hUC (s,y) ⟨hs,hy'⟩ (s,x) ⟨hs,hx'⟩ hsmall
  have hDer (t : ℝ) (ht : t∈Icc x y) := (hdif s hs t (hsub
    (Icc_subset_Icc_right hy.2.le ht))).2.1
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (deriv (F n s)) hy.1
    (fun t ht => (hDer t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hDer t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  have hsep := sub_pos.mpr hy.1
  have hlocal : |deriv (F n s) x-deriv (F n s) y|≤C*d := by
    rw [abs_sub_comm,←(eq_div_iff hsep.ne').mp hz',abs_mul,abs_of_pos hsep]
    exact mul_le_mul (hdif s hs z (hsub ⟨hz.1.le,hz.2.le.trans hy.2.le⟩)).2.2
      (by linarith only [hy.2]) hsep.le hC
  exact (abs_sub_le _ (deriv (F n s) y) _).trans (by
    linarith only [hlocal,hCd,hmid,hlim,abs_sub_le (deriv (F n s) y) (deriv (G s) y) (deriv (G s) x)])

#print axioms uniform_slopes_of_compact_reference
end FeigenbaumTangency.LanfordFlipBox
