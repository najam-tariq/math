import Witness.LanfordRealPerturbedComposition

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- A mixed size/separation estimate at a common base. The
quadratic inner remainder is evaluated at the smaller of the
separation and twice the size, preserving the separation factor. -/
theorem exists_finiteJet_comp_two_input_bound
    {f g : ℝ → ℝ} {I J : Set ℝ} (n : ℕ)
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hI : IsCompact I) (hJ : IsCompact J) (hJc : Convex ℝ J) (hgm : MapsTo g I J) :
    ∃ C≥1, ∀ (h₁ h₂ u₁ u₂ : ℝ → ℝ),
      ContDiff ℝ shapeSmoothOrder h₁ → ContDiff ℝ shapeSmoothOrder h₂ →
      ContDiff ℝ shapeSmoothOrder u₁ → ContDiff ℝ shapeSmoothOrder u₂ →
      MapsTo u₁ I J → MapsTo u₂ I J →
      ∀ E∈Icc (0:ℝ) 1, ∀ δ≥0,
      FiniteJetBound (n+1) h₁ J E → FiniteJetBound (n+1) h₂ J E →
      FiniteJetBound n (u₁-g) I E → FiniteJetBound n (u₂-g) I E →
      FiniteJetBound (n+1) (h₂-h₁) J δ → FiniteJetBound n (u₂-u₁) I δ →
      FiniteJetBound n (((f+h₂) ∘ u₂)-((f+h₁) ∘ u₁)) I (C*δ) ∧
      FiniteJetBound n
        (fun x => (f+h₂) (u₂ x)-(f+h₁) (u₁ x)-
          (h₂-h₁) (g x)-deriv f (g x)*(u₂ x-u₁ x)) I (C*E*δ) := by
  have hF' := (contDiff_infty_iff_deriv.mp hf).2
  have hF'' := (contDiff_infty_iff_deriv.mp hF').2
  obtain ⟨U,hU,hUj⟩ := exists_finite_jet_bound hg n hI
  obtain ⟨P,hP,hPj⟩ := exists_finite_jet_bound hF' n hJ
  obtain ⟨Q,hQ,hQj⟩ := exists_finite_jet_bound hF'' n hJ
  let D := U+1
  let S := (n.factorial:ℝ)*D^n
  let R := (2:ℝ)^n
  have hD : 1≤D := by dsimp [D]; linarith only [hU]
  have hP0 : 0≤P := zero_le_one.trans hP
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hS : 0≤S := by dsimp [S]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  let C₁ := R*(S*P)+R*S+S
  let C₂ := 3*R^2*(S*Q)+2*R*S
  let C := max 1 (max C₁ C₂)
  refine ⟨C,le_max_left _ _,?_⟩
  intro h₁ h₂ u₁ u₂ hh₁ hh₂ hu₁ hu₂ hm₁ hm₂ E hE δ hδ h₁J h₂J h₁Δ h₂Δ hHΔ hUΔ
  let w := h₂-h₁
  let δ₀ := min δ (2*E)
  have hδ₀ : 0≤δ₀ := le_min hδ (by linarith only [hE.1])
  have hδ₀a : δ₀≤δ := min_le_left _ _
  have hδ₀b : δ₀≤2*E := min_le_right _ _
  have huJ (u : ℝ → ℝ) (hu : ContDiff ℝ shapeSmoothOrder u)
      (hd : FiniteJetBound n (u-g) I E) : FiniteJetBound n u I D :=
    (FiniteJetBound.of_sub_left hu hg hd hUj).weaken le_rfl (by dsimp [D]; linarith only [hE.2])
  have hG : FiniteJetBound n g I D := fun i hi x hx =>
    (hUj i hi x hx).trans (by dsimp [D]; linarith)
  have hu₁J := huJ u₁ hu₁ h₁Δ
  have hu₂J := huJ u₂ hu₂ h₂Δ
  have hUΔ₀ : FiniteJetBound n (u₂-u₁) I δ₀ := by
    have hs := FiniteJetBound.sub (hu₂.sub hg) (hu₁.sub hg) h₂Δ h₁Δ
    have he : (u₂-g)-(u₁-g)=u₂-u₁ := by abel
    change FiniteJetBound n ((u₂-g)-(u₁-g)) I (E+E) at hs
    rw [he] at hs
    exact fun i hi x hx => le_min (hUΔ i hi x hx) ((hs i hi x hx).trans_eq (by ring))
  have hFirst := finiteJet_comp_difference hf hu₁ hu₂ hJc hm₁ hm₂
    hP0 hD hδ hPj hu₁J hu₂J hUΔ
  have hSecond := finiteJet_comp_difference hh₁ hu₁ hu₂ hJc hm₁ hm₂
    hE.1 hD hδ h₁J.derivative hu₁J hu₂J hUΔ
  have hThird := FiniteJetBound.comp_fixed (hh₂.sub hh₁) hu₂ hm₂ hδ hD
    (hHΔ.weaken (Nat.le_succ _) le_rfl) hu₂J
  have hFirstTwo := FiniteJetBound.add ((hf.comp hu₂).sub (hf.comp hu₁))
    ((hh₁.comp hu₂).sub (hh₁.comp hu₁)) hFirst hSecond
  have hSum := FiniteJetBound.add (((hf.comp hu₂).sub (hf.comp hu₁)).add
    ((hh₁.comp hu₂).sub (hh₁.comp hu₁))) ((hh₂.sub hh₁).comp hu₂) hFirstTwo hThird
  have hR₁ := finiteJet_comp_linear_remainder hf hu₁ hu₂ hJc hm₁ hm₂
    hQ0 hD hδ₀ hQj hu₁J hu₂J hUΔ₀
  have hSq : δ₀^2≤2*E*δ := by
    simpa only [pow_two] using mul_le_mul hδ₀b hδ₀a hδ₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) hE.1)
  have hRem₁ := hR₁.weaken (le_refl n)
    (mul_le_mul_of_nonneg_left hSq (mul_nonneg (sq_nonneg R) (mul_nonneg hS hQ0)))
  have hDer := finiteJet_comp_difference hF' hg hu₁ hJc hgm hm₁ hQ0 hD hE.1 hQj hG hu₁J h₁Δ
  have hRem₂ := FiniteJetBound.mul ((hF'.comp hu₁).sub (hF'.comp hg)) (hu₂.sub hu₁)
    (mul_nonneg (mul_nonneg hR (mul_nonneg hS hQ0)) hE.1) hδ hDer hUΔ
  have hRem₃ := finiteJet_comp_difference (hh₂.sub hh₁) hg hu₂ hJc hgm hm₂
    hδ hD hE.1 hHΔ.derivative hG hu₂J h₂Δ
  have h1S : ContDiff ℝ shapeSmoothOrder
      (fun x => f (u₂ x)-f (u₁ x)-deriv f (u₁ x)*(u₂ x-u₁ x)) :=
    ((hf.comp hu₂).sub (hf.comp hu₁)).sub ((hF'.comp hu₁).mul (hu₂.sub hu₁))
  have h2S : ContDiff ℝ shapeSmoothOrder
      (fun x => (deriv f (u₁ x)-deriv f (g x))*(u₂ x-u₁ x)) :=
    ((hF'.comp hu₁).sub (hF'.comp hg)).mul (hu₂.sub hu₁)
  have h3S := (hh₁.comp hu₂).sub (hh₁.comp hu₁)
  have h4S := ((hh₂.sub hh₁).comp hu₂).sub ((hh₂.sub hh₁).comp hg)
  have hRem := FiniteJetBound.add ((h1S.add h2S).add h3S) h4S
    (FiniteJetBound.add (h1S.add h2S) h3S (FiniteJetBound.add h1S h2S hRem₁ hRem₂) hSecond)
    hRem₃
  constructor
  · have he : (fun x => f (u₂ x)-f (u₁ x)+(h₁ (u₂ x)-h₁ (u₁ x))+w (u₂ x)) =
        ((f+h₂) ∘ u₂)-((f+h₁) ∘ u₁) := by
      funext x
      change f (u₂ x)-f (u₁ x)+(h₁ (u₂ x)-h₁ (u₁ x))+(h₂ (u₂ x)-h₁ (u₂ x))=
        f (u₂ x)+h₂ (u₂ x)-(f (u₁ x)+h₁ (u₁ x))
      ring
    change FiniteJetBound n (fun x => f (u₂ x)-f (u₁ x)+(h₁ (u₂ x)-h₁ (u₁ x))+w (u₂ x)) I _ at hSum
    rw [he] at hSum
    refine hSum.weaken le_rfl ?_
    · change R*(S*P)*δ+R*(S*E)*δ+S*δ≤C*δ
      have hSE : S*E≤S := mul_le_of_le_one_right hS hE.2
      have hRE := mul_le_mul_of_nonneg_left hSE hR
      have hCE : C₁≤C := (le_max_left C₁ C₂).trans (le_max_right _ _)
      exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRE hδ)) le_rfl).trans
        ((le_of_eq (by dsimp only [C₁]; ring)).trans (mul_le_mul_of_nonneg_right hCE hδ))
  · have he :
      (fun x => (f (u₂ x)-f (u₁ x)-deriv f (u₁ x)*(u₂ x-u₁ x))+
        (deriv f (u₁ x)-deriv f (g x))*(u₂ x-u₁ x)+(h₁ (u₂ x)-h₁ (u₁ x))+
        (w (u₂ x)-w (g x))) =
      (fun x => (f+h₂) (u₂ x)-(f+h₁) (u₁ x)-
        (h₂-h₁) (g x)-deriv f (g x)*(u₂ x-u₁ x)) := by
      funext x
      dsimp only [w,Pi.sub_apply,Pi.add_apply]
      ring
    change FiniteJetBound n
      (fun x => (f (u₂ x)-f (u₁ x)-deriv f (u₁ x)*(u₂ x-u₁ x))+
        (deriv f (u₁ x)-deriv f (g x))*(u₂ x-u₁ x)+(h₁ (u₂ x)-h₁ (u₁ x))+
        (w (u₂ x)-w (g x))) I _ at hRem
    rw [he] at hRem
    refine hRem.weaken le_rfl ?_
    change R^2*(S*Q)*(2*E*δ)+R*(R*(S*Q)*E)*δ+R*(S*E)*δ+R*(S*δ)*E≤C*E*δ
    have hCE : C₂≤C := (le_max_right C₁ C₂).trans (le_max_right _ _)
    exact (le_of_eq (by dsimp only [C₂]; ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hE.1) hδ)

#print axioms exists_finiteJet_comp_two_input_bound

end
end FeigenbaumTangency
