import NT.DiscreteGeometry.MixedPackings.VarianceProjection

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace TSStack
noncomputable section

def fairBit : PMF Bool := PMF.bernoulli (1/2) (by norm_num)

def fairLaw (ι : Type*) : Measure (ι → Bool) :=
  infinitePi (fun _ : ι => fairBit.toMeasure)

instance (ι : Type*) : IsProbabilityMeasure (fairLaw ι) :=
  inferInstanceAs (IsProbabilityMeasure (infinitePi (fun _ : ι => fairBit.toMeasure)))

theorem fairBit_singleton (b : Bool) : fairBit.toMeasure {b} = (1/2:ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  cases b <;> norm_num [fairBit,PMF.bernoulli_apply]

theorem fairBit_neg_map : fairBit.toMeasure.map (!·) = fairBit.toMeasure := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)]
  have he : (!·) ⁻¹' {b} = {!b} := by ext x; cases x <;> cases b <;> simp
  rw [he,fairBit_singleton,fairBit_singleton]

variable {ι : Type*} [DecidableEq ι]

/-- Flip exactly one mark, without changing the product measure. -/
def flipGap (i : ι) (x : ι→Bool) : ι→Bool := fun j => if j=i then !x j else x j

theorem flipGap_leaves_law (i : ι) :
    MeasurePreserving (flipGap i) (fairLaw ι) (fairLaw ι) := by
  refine ⟨measurable_pi_iff.mpr fun j => ?_,?_⟩
  · change Measurable (fun x : ι→Bool => if j=i then !x j else x j)
    split_ifs <;> fun_prop
  · let A (j : ι) (b : Bool) := if j=i then !b else b
    have hA (j : ι) : Measurable (A j) := Measurable.of_discrete
    calc
      _ = infinitePi (fun j => fairBit.toMeasure.map (A j)) :=
        infinitePi_map_pi (f := A) (fun _ : ι => fairBit.toMeasure) hA
      _ = _ := by
        unfold fairLaw
        congr with j
        by_cases h : j=i <;> simp [A,h,fairBit_neg_map,Measure.map_id]

theorem flipGap_involutive (i : ι) : Function.Involutive (flipGap i) := by
  intro x
  funext j
  by_cases h : j=i <;> simp [flipGap,h]

def gapSign (i : ι) (x : ι→Bool) : ℝ := cond (x i) (-1) 1

theorem gapSign_measurable (i : ι) : Measurable (gapSign i) :=
  (Measurable.of_discrete : Measurable (fun b : Bool => cond b (-1:ℝ) 1)).comp
    (measurable_pi_apply i)

theorem gapSign_sq (i : ι) (x : ι→Bool) : (gapSign i x)^2=1 := by
  cases h : x i <;> norm_num [gapSign,h]

theorem gapSign_L2 (i : ι) : MemLp (gapSign i) 2 (fairLaw ι) :=
  MemLp.of_bound (gapSign_measurable i).aestronglyMeasurable 1
    (Eventually.of_forall (fun x => by cases h : x i <;> simp [gapSign,h]))

theorem gapSign_flip (i : ι) (x : ι→Bool) : gapSign i (flipGap i x) = -gapSign i x := by
  cases h : x i <;> simp [gapSign,flipGap,h]

theorem gapSign_mean (i : ι) : ∫ x,gapSign i x ∂fairLaw ι = 0 := by
  unfold gapSign fairLaw
  let F : Bool → ℝ := fun b => cond b (-1) 1
  change (∫ x,F (x i) ∂infinitePi (fun _ : ι => fairBit.toMeasure)) = _
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      (Measurable.of_discrete : Measurable F).aestronglyMeasurable,
    infinitePi_map_eval,PMF.integral_eq_sum,Fintype.sum_bool]
  norm_num [F,fairBit,PMF.bernoulli_apply]

theorem gapSign_orthonormal (i j : ι) :
    (∫ x,gapSign i x*gapSign j x ∂fairLaw ι) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_true,← pow_two,gapSign_sq,integral_const,probReal_univ,one_smul]
  · have hI : iIndepFun gapSign (fairLaw ι) :=
      iIndepFun_infinitePi (X := fun _ (b : Bool) => cond b (-1:ℝ) 1)
        (fun _ => Measurable.of_discrete)
    rw [if_neg h,(hI.indepFun h).integral_fun_mul_eq_mul_integral
      (gapSign_measurable i).aestronglyMeasurable (gapSign_measurable j).aestronglyMeasurable,
      gapSign_mean,zero_mul]

/-- A uniform change upon flipping one fair bit gives at least half
that change as a covariance with the centered fair sign. The law of
the entire configuration, not just the marginal bit, is preserved by
the flip. -/
theorem gapSign_correlation_lower {Y : (ι→Bool)→ℝ} (hY : MemLp Y 2 (fairLaw ι))
    (i : ι) {D : ℝ} (hD : ∀ x, x i=false → D≤Y x-Y (flipGap i x)) :
    D/2 ≤ ∫ x, (Y x-(∫ z,Y z ∂fairLaw ι))*gapSign i x ∂fairLaw ι := by
  let m := ∫ z,Y z ∂fairLaw ι
  let F (x : ι→Bool) := Y x-m
  let G := flipGap i
  let X := gapSign i
  have hF : MemLp F 2 (fairLaw ι) := hY.sub (memLp_const m)
  have hG := flipGap_leaves_law i
  have hFG : MemLp (F ∘ G) 2 (fairLaw ι) := hF.comp_measurePreserving hG
  have hX : MemLp X 2 (fairLaw ι) := gapSign_L2 i
  have hFX : Integrable (fun x => F x*X x) (fairLaw ι) := hF.integrable_mul hX
  have hGX : Integrable (fun x => F (G x)*X x) (fairLaw ι) := hFG.integrable_mul hX
  have he := integral_map (μ := fairLaw ι) hG.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x => F x*X x) ((fairLaw ι).map G) from
      hG.map_eq.symm ▸ hFX.aestronglyMeasurable)
  have hev : (∫ x,F (G x)*X x ∂fairLaw ι)=-(∫ x,F x*X x ∂fairLaw ι) := by
    rw [hG.map_eq] at he
    change (∫ x,F x*X x ∂fairLaw ι) = ∫ x,F (G x)*X (G x) ∂fairLaw ι at he
    have h (x : ι→Bool) : F (G x)*X (G x) = -(F (G x)*X x) := by
      change F (G x)*gapSign i (flipGap i x) = _
      rw [gapSign_flip,mul_neg]
    simp_rw [h,integral_neg] at he
    linarith only [he]
  have hp (x : ι→Bool) : D≤F x*X x-F (G x)*X x := by
    cases hb : x i
    · have hh := hD x hb
      change D≤(Y x-m)*gapSign i x-(Y (G x)-m)*gapSign i x
      simp [gapSign,hb]
      linarith only [hh]
    · have hfalse : (G x) i=false := by simp [G,flipGap,hb]
      have hh := hD (G x) hfalse
      have hs : flipGap i (G x)=x := flipGap_involutive i x
      rw [hs] at hh
      change D≤(Y x-m)*gapSign i x-(Y (G x)-m)*gapSign i x
      simp [gapSign,hb]
      linarith only [hh]
  have hh := integral_mono (integrable_const D) (hFX.sub hGX) hp
  rw [integral_const,probReal_univ,one_smul,integral_sub' hFX hGX,hev] at hh
  exact (show D/2≤∫ x,F x*X x ∂fairLaw ι by linarith only [hh])

theorem fair_gap_variance_lower {Y : (ι→Bool)→ℝ} (hY : MemLp Y 2 (fairLaw ι))
    (s : Finset ι) {D : ℝ} (hD₀ : 0≤D)
    (hD : ∀ i∈s, ∀ x, x i=false → D≤Y x-Y (flipGap i x)) :
    (s.card:ℝ)*(D/2)^2 ≤ Var[Y;fairLaw ι] := by
  have h := variance_ge_sum_correlation_sq Y hY s gapSign
    (fun i _ => gapSign_L2 i) (fun i _ j _ => gapSign_orthonormal i j)
  have hs : (∑ _i ∈ s, (D/2)^2) ≤
      ∑ i ∈ s, (∫ x,(Y x-(∫ z,Y z ∂fairLaw ι))*gapSign i x ∂fairLaw ι)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact pow_le_pow_left₀ (by positivity) (gapSign_correlation_lower hY i (hD i hi)) 2
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  exact hs.trans h

#print axioms gapSign_correlation_lower
#print axioms fair_gap_variance_lower

end
end TSStack
