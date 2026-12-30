import NT.DynamicalSystems.BasinCrisis.SheetChartMapCloseness

namespace BasinCrisis

open Function
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compare a map after changes of both input and output coordinates.
Only the reference derivatives are needed globally. The three
errors are read at the actual input, shifted input, and output. -/
theorem two_sided_chart_jet_error_at
    {f ref a b : E→E} {B w σ v : ℝ} (hB : 1 ≤ B) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hσ : 0 ≤ σ) (hv : 0 ≤ v) (x : E)
    (hF : ContDiff ℝ 2 f) (hR : ContDiff ℝ 3 ref) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hr : UniformChartPositiveJets ref 3 B)
    (hA : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j a x‖ ≤ w)
    (hE : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (f-ref) (x+a x)‖ ≤ σ)
    (hC : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j b (f (x+a x))‖ ≤ v) :
    ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (((id+b)∘f∘(id+a))-ref) x‖ ≤
        5*B*w+8*σ+2*v*(8*(B+σ))^2 := by
  let J : E → E := id+a
  let H : E → E := f∘J
  let e : E → E := f-ref
  let h : E → E := ref∘J-ref
  have hR₂ : ContDiff ℝ 2 ref := hR.of_le (by norm_num)
  have hJ : ContDiff ℝ 2 J := contDiff_id.add ha
  have hH : ContDiff ℝ 2 H := hF.comp hJ
  have he : ContDiff ℝ 2 e := hF.sub hR₂
  have hh : ContDiff ℝ 2 h := (hR₂.comp hJ).sub hR₂
  have hJb := chart_shift_positive_jets_at hw₁ ha x hA
  have hFb (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j f (J x)‖ ≤ B+σ := by
    have e' : f=e+ref := (sub_add_cancel _ _).symm
    have ht : (j:WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    rw [e',iteratedFDeriv_add (he.of_le ht) (hR₂.of_le ht),Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm B σ]
    exact add_le_add (hE j hj) (hr (J x) j hj₁ (by omega))
  have hHb (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j H x‖ ≤ 8*(B+σ) := by
    have hh := chart_positive_jet2_comp_at (show 0 ≤ B+σ by linarith) (by norm_num : (1:ℝ)≤2)
      hF hJ x hFb hJb j hj₁ hj
    exact hh.trans_eq (by ring)
  have h1 := chart_comp_shift_jet_error_at (show 0 ≤ B by linarith) hw hw₁ hR hr ha x hA
  have h2 := chart_jet2_comp_at hσ (by norm_num : (1:ℝ)≤2) he hJ x hE hJb
  have h3 := chart_jet2_comp_at hv (show 1 ≤ 8*(B+σ) by linarith) hb hH x hC hHb
  have e' : ((id+b)∘f∘(id+a))-ref = (h+(e∘J))+(b∘H) := by
    funext p
    change f (J p)+b (f (J p))-ref p=ref (J p)-ref p+(f (J p)-ref (J p))+b (f (J p))
    abel
  intro j hj
  have ht : (j:WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  have hC₁ : ContDiff ℝ 2 (h+e∘J) := hh.add (he.comp hJ)
  rw [e',iteratedFDeriv_add (hC₁.of_le ht) ((hb.comp hH).of_le ht),
    iteratedFDeriv_add (hh.of_le ht) ((he.comp hJ).of_le ht),Pi.add_apply,Pi.add_apply]
  have hh₂ := (h2 j hj).trans_eq (by ring : 2*σ*2^2=8*σ)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h1 j hj) hh₂)) (h3 j hj))

#print axioms two_sided_chart_jet_error_at

end
end BasinCrisis
