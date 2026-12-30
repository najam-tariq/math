import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds

namespace BasinCrisis

open Function
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem chart_jet2_comp_at {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) (ha : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ A)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (f∘g) x‖ ≤ 2*A*B^2 := by
  intro j hj
  have hh := norm_iteratedFDeriv_comp_le hf hg
    (show (j:WithTop ℕ∞) ≤ 2 by exact_mod_cast hj) x
    (fun i hi => ha i (hi.trans hj))
    (fun i hi₁ hi =>
      (hb i hi₁ (hi.trans hj)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi₁))
  have hfac : (j.factorial:ℝ) ≤ 2 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 2)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) (pow_le_pow_right₀ hB hj)
    (by positivity) (by positivity))

theorem chart_jet2_comp {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : UniformChartJets f 2 A) (hb : UniformChartPositiveJets g 2 B) :
    UniformChartJets (f∘g) 2 (2*A*B^2) :=
  fun x => chart_jet2_comp_at hA hB hf hg x (ha (g x)) (hb x)

private theorem chart_iteratedFDeriv_sub_const {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {h : V→W} (hc : ContDiff ℝ 2 h) (c : W) (v : V) (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ 2) :
    iteratedFDeriv ℝ i (h-fun _ => c) v=iteratedFDeriv ℝ i h v := by
  rw [iteratedFDeriv_sub (hc.of_le (by exact_mod_cast hi)) contDiff_const,
    iteratedFDeriv_const_of_ne (by omega),Pi.sub_apply,Pi.zero_apply,sub_zero]

/-- Only the positive outer derivatives enter the corresponding
estimate for a lift that is unbounded in value. -/
theorem chart_positive_jet2_comp_at {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ A)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (f∘g) x‖ ≤ 2*A*B^2 := by
  intro j hj₁ hj
  let f₀ : F→G := f-fun _ => f (g x)
  have hf₀ : ContDiff ℝ 2 f₀ := hf.sub contDiff_const
  have hfac : (j.factorial:ℝ) ≤ 2 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ 2)
  have hh := norm_iteratedFDeriv_comp_le hf₀ hg
    (show (j:WithTop ℕ∞) ≤ 2 by exact_mod_cast hj) x (C:=A) (D:=B)
    (fun i hi => by
      by_cases hi₀ : i=0
      · subst i
        rw [norm_iteratedFDeriv_zero]
        simpa only [f₀,Pi.sub_apply,sub_self,norm_zero] using hA
      · rw [show f₀ = f-fun _ => f (g x) from rfl,chart_iteratedFDeriv_sub_const hf _ _ i (by omega) (hi.trans hj)]
        exact ha i (by omega) (hi.trans hj))
    (fun i hi₁ hi =>
      (hb i hi₁ (hi.trans hj)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hi₁))
  change ‖iteratedFDeriv ℝ j ((f∘g)-fun _ => f (g x)) x‖ ≤ _ at hh
  rw [chart_iteratedFDeriv_sub_const (hf.comp hg) _ _ j hj₁ hj] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hA) (pow_le_pow_right₀ hB hj)
    (by positivity) (by positivity))

theorem chart_positive_jet2_comp {f : F→G} {g : E→F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : UniformChartPositiveJets f 2 A) (hb : UniformChartPositiveJets g 2 B) :
    UniformChartPositiveJets (f∘g) 2 (2*A*B^2) :=
  fun x => chart_positive_jet2_comp_at hA hB hf hg x (ha (g x)) (hb x)

/-- First straighten an actual sheet by the horizontal graph
correction. This bounds the entire conjugated map in the original
lift coordinates, before separately normalizing phase and height. -/
theorem chart_conjugation_jet_error
    {f ref a : E→E} {B w σ : ℝ} (hB : 1 ≤ B) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hσ : 0 ≤ σ)
    (hf : ContDiff ℝ 2 f) (hRef : ContDiff ℝ 3 ref) (ha : ContDiff ℝ 2 a)
    (hF : UniformChartJets (f-ref) 2 σ) (hR : UniformChartPositiveJets ref 3 B)
    (hA : UniformChartJets a 2 w) :
    UniformChartJets (((id-a)∘f∘(id+a))-ref) 2
      (5*B*w+8*σ+2*w*(8*(B+σ))^2) := by
  let J : E→E := id+a
  let H : E→E := f∘J
  let e : E→E := f-ref
  let h : E→E := ref∘J-ref
  have hRef2 : ContDiff ℝ 2 ref := hRef.of_le (by norm_num)
  have hJ : ContDiff ℝ 2 J := contDiff_id.add ha
  have hc : ContDiff ℝ 2 H := hf.comp hJ
  have he : ContDiff ℝ 2 e := hf.sub hRef2
  have hh : ContDiff ℝ 2 h := (hRef2.comp hJ).sub hRef2
  have hJb : UniformChartPositiveJets J 2 2 := chart_shift_positive_jets hw₁ ha hA
  have hFb : UniformChartPositiveJets f 2 (B+σ) := by
    intro p j hj₁ hj
    have eqn : f=e+ref := (sub_add_cancel _ _).symm
    have hRj : ContDiff ℝ j ref := hRef2.of_le (by exact_mod_cast hj)
    have hej : ContDiff ℝ j e := he.of_le (by exact_mod_cast hj)
    rw [eqn,iteratedFDeriv_add hej hRj,Pi.add_apply]
    exact (norm_add_le _ _).trans (by
      rw [add_comm B σ]
      exact add_le_add (hF p j hj) (hR p j hj₁ (by omega)))
  have hHb : UniformChartPositiveJets H 2 (8*(B+σ)) := by
    have hh := chart_positive_jet2_comp (show 0 ≤ B+σ by linarith) (by norm_num : (1:ℝ)≤2)
      hf hJ hFb hJb
    convert hh using 1; ring
  have h1 : UniformChartJets h 2 (5*B*w) :=
    chart_comp_shift_jet_error (by linarith) hw hw₁ hRef hR ha hA
  have h2 : UniformChartJets (e∘J) 2 (8*σ) := by
    have hh := chart_jet2_comp hσ (by norm_num : (1:ℝ)≤2) he hJ hF hJb
    convert hh using 1; ring
  have h3 : UniformChartJets (a∘H) 2 (2*w*(8*(B+σ))^2) :=
    chart_jet2_comp hw (by linarith) ha hc hA hHb
  have eqn : ((id-a)∘f∘(id+a))-ref = (h+(e∘J))-(a∘H) := by
    funext p
    change f (J p)-a (f (J p))-ref p =
      ref (J p)-ref p+(f (J p)-ref (J p))-a (f (J p))
    abel
  intro p j hj
  have hcj (g : E→E) (hg : ContDiff ℝ 2 g) : ContDiff ℝ j g :=
    hg.of_le (by exact_mod_cast hj)
  have hpos : ContDiff ℝ j (h+(e∘J)) := hcj _ (hh.add (he.comp hJ))
  have hneg := hcj _ (ha.comp hc)
  rw [eqn,iteratedFDeriv_sub hpos hneg,iteratedFDeriv_add (hcj _ hh) (hcj _ (he.comp hJ)),
    Pi.sub_apply,Pi.add_apply]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h1 p j hj) (h2 p j hj)))
    (h3 p j hj))

#print axioms chart_positive_jet2_comp
#print axioms chart_conjugation_jet_error

end
end BasinCrisis
