import Witness.SignedBracketAveraging

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

theorem tsupport_subset_of_zero_off {f : ℝ→ℝ} {S : Set ℝ} (hS : IsClosed S)
    (h : ∀ x∉S, f x=0) : tsupport f⊆S :=
  closure_minimal (fun x hx => by
    by_contra hn
    exact hx (h x hn)) hS

private theorem zero_off_tsupport {f : ℝ→ℝ} {x : ℝ} (h : x∉tsupport f) : f x=0 :=
  notMem_support.mp (fun hs => h (subset_tsupport f hs))

private theorem eventually_zero_off_tsupport {f : ℝ→ℝ} {x : ℝ} (h : x∉tsupport f) :
    f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
  exact zero_off_tsupport hy

private theorem bracket_congr_at {a b c d : ℝ→ℝ} {x : ℝ}
    (h : a =ᶠ[𝓝 x] c) (h' : b =ᶠ[𝓝 x] d) :
    velocityBracket a b x=velocityBracket c d x := by
  unfold velocityBracket
  rw [h.deriv_eq,h'.deriv_eq,h.eq_of_nhds,h'.eq_of_nhds]

def oddSupportContainer (S : Set ℝ) : Set ℝ := S ∪ Neg.neg ⁻¹' S

theorem oddTrial_support {u : ℝ→ℝ} {S : Set ℝ} (hS : IsClosed S) (hu : tsupport u⊆S) :
    tsupport (oddTrial u)⊆oddSupportContainer S := by
  apply tsupport_subset_of_zero_off (hS.union (hS.preimage continuous_neg))
  intro x hx
  have h₁ : x∉tsupport u := fun h => hx (Or.inl (hu h))
  have h₂ : -x∉tsupport u := fun h => hx (Or.inr (hu h))
  simp [oddTrial,zero_off_tsupport h₁,zero_off_tsupport h₂]

theorem oddTrial_eq_on_nonneg {u : ℝ→ℝ} (h : tsupport u⊆Ioi 0) {x : ℝ} (hx : 0 ≤ x) :
    oddTrial u x=u x := by
  have hd : -x∉tsupport u := fun hh => (not_lt_of_ge (neg_nonpos.mpr hx)) (h hh)
  simp [oddTrial,zero_off_tsupport hd]

def oscillatoryCos (χ : ℝ→ℝ) (L x : ℝ) : ℝ := χ x*Real.cos (L*x)
def oscillatorySin (χ : ℝ→ℝ) (L x : ℝ) : ℝ := χ x*Real.sin (L*x)

private theorem oscCos_supp (χ : ℝ→ℝ) (L : ℝ) :
    tsupport (oscillatoryCos χ L)⊆tsupport χ :=
  tsupport_mul_subset_left

private theorem oscSin_supp (χ : ℝ→ℝ) (L : ℝ) :
    tsupport (oscillatorySin χ L)⊆tsupport χ :=
  tsupport_mul_subset_left

private theorem oscCos_smooth {χ : ℝ→ℝ} (hχ : ContDiff ℝ shapeSmoothOrder χ) (L : ℝ) :
    ContDiff ℝ shapeSmoothOrder (oscillatoryCos χ L) :=
  hχ.mul ((contDiff_const.mul contDiff_id).cos)

private theorem oscSin_smooth {χ : ℝ→ℝ} (hχ : ContDiff ℝ shapeSmoothOrder χ) (L : ℝ) :
    ContDiff ℝ shapeSmoothOrder (oscillatorySin χ L) :=
  hχ.mul ((contDiff_const.mul contDiff_id).sin)

private theorem bracket_oddSin_cos {χ : ℝ→ℝ} (hχ : Differentiable ℝ χ)
    (hpos : tsupport χ⊆Ioi 0) (L : ℝ) :
    velocityBracket (oddTrial (oscillatorySin χ L)) (oscillatoryCos χ L)=L • (χ^2) := by
  have hh := velocityBracket_sin_cos hχ L
  change velocityBracket (oscillatorySin χ L) (oscillatoryCos χ L)=_ at hh
  rw [←hh]
  funext x
  by_cases hx : 0 < x
  · apply bracket_congr_at _ EventuallyEq.rfl
    filter_upwards [lt_mem_nhds hx] with y hy
    exact oddTrial_eq_on_nonneg ((oscSin_supp χ L).trans hpos) hy.le
  · have hn : x∉tsupport (oscillatoryCos χ L) :=
      fun h => hx (hpos (oscCos_supp χ L h))
    have hzero := eventually_zero_off_tsupport hn
    rw [bracket_congr_at (c:=oddTrial (oscillatorySin χ L)) EventuallyEq.rfl hzero,
      bracket_congr_at (c:=oscillatorySin χ L) EventuallyEq.rfl hzero]
    simp [velocityBracket]

/-- Separation and compactness data for pulling the cosine back
through the regular branch and pushing the sine towards the
third, disjoint, collar. -/
structure OscillatoryCollars (F ψ ρ χ : ℝ→ℝ) (I Z : Set ℝ) (m M C : ℝ) : Prop where
  smoothF : ContDiff ℝ shapeSmoothOrder F
  smoothρ : ContDiff ℝ shapeSmoothOrder ρ
  smoothχ : ContDiff ℝ shapeSmoothOrder χ
  openZ : IsOpen Z
  smoothψ : ContDiffOn ℝ shapeSmoothOrder ψ Z
  inverse : ∀ y ∈ I∪Z, F (ψ y)=y
  ψ_nonneg : ∀ y ∈ I, 0 ≤ ψ y
  cut_range : ∀ x, ρ x ∈ Icc 0 1
  cosine_plateau : ∀ y ∈ I, χ y≠0 → ρ (ψ y)=1
  cut_positive : tsupport ρ⊆Ioi 0
  sine_positive : tsupport χ⊆Ioi 0
  sine_compact : IsCompact (tsupport χ)
  sine_push_in_Z : F '' tsupport χ⊆Z
  cut_slope : ∀ x ∈ tsupport ρ, m ≤ |deriv F x|
  push_slope : ∀ y ∈ I, |deriv F (ψ y)| ≤ M
  sine_bound : ∀ x, |χ x| ≤ C
  lower_pos : 0 < m
  upper_nonneg : 0 ≤ M
  bump_pos : 0 < C
  separationXY : Disjoint (oddSupportContainer (tsupport ρ)) (tsupport χ)
  separationZ : Disjoint
    (oddSupportContainer (tsupport ρ) ∪ oddSupportContainer (tsupport χ)) (F '' tsupport χ)

private def cosinePullback (F ρ χ : ℝ→ℝ) (L x : ℝ) : ℝ :=
  ρ x*oscillatoryCos χ L (F x)/deriv F x

private def localizedSinePush (F ψ χ : ℝ→ℝ) (Z : Set ℝ) (L y : ℝ) : ℝ := by
  classical
  exact if y ∈ Z then deriv F (ψ y)*oscillatorySin χ L (ψ y) else 0

set_option maxHeartbeats 2300000 in
/-- Construct the actual smooth odd perturbation and a smooth
representative of its push on the physical interval. The exact
mixed bracket has arbitrarily large signed magnitude while both
fields stay bounded, independently of frequency. -/
theorem OscillatoryCollars.construct
    {F ψ ρ χ : ℝ→ℝ} {I Z : Set ℝ} {m M C : ℝ}
    (H : OscillatoryCollars F ψ ρ χ I Z m M C) (L : ℝ) :
    ∃ v b : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder v ∧ ContDiff ℝ shapeSmoothOrder b ∧
      IsOddField v ∧ EqOn b (pushOddField F ψ v) I ∧
      (∀ y ∈ I, |v y| ≤ 2*(C/m+C) ∧ |b y| ≤ C+M*C) ∧
      velocityBracket v b=L • (χ^2) := by
  let q := cosinePullback F ρ χ L
  let u := oscillatorySin χ L
  let v₁ := oddTrial q
  let v₂ := oddTrial u
  let b₁ := oscillatoryCos χ L
  let b₂ := localizedSinePush F ψ χ Z L
  have hF' : ContDiff ℝ shapeSmoothOrder (deriv F) :=
    (contDiff_infty_iff_deriv.mp H.smoothF).2
  have hqS : tsupport q⊆tsupport ρ := by
    apply tsupport_subset_of_zero_off (isClosed_tsupport ρ)
    intro x hx
    simp [q,cosinePullback,zero_off_tsupport hx]
  have hq : ContDiff ℝ shapeSmoothOrder q := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ρ
    · have hne : deriv F x≠0 := by
        intro h
        have hh := H.cut_slope _ hx
        rw [h,abs_zero] at hh
        exact (not_lt_of_ge hh) H.lower_pos
      unfold q cosinePullback
      exact (H.smoothρ.contDiffAt.mul ((oscCos_smooth H.smoothχ L).contDiffAt.comp x H.smoothF.contDiffAt)).div
        hF'.contDiffAt hne
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
        (eventually_zero_off_tsupport (fun h => hx (hqS h)))
  have hU := oscSin_smooth H.smoothχ L
  have hB₁ := oscCos_smooth H.smoothχ L
  have hB₂S : tsupport b₂⊆F '' tsupport χ := by
    apply tsupport_subset_of_zero_off ((H.sine_compact.image H.smoothF.continuous).isClosed)
    intro y hy
    by_cases hz : y ∈ Z
    · have hu : u (ψ y)=0 := zero_off_tsupport (fun h =>
        hy ⟨ψ y,oscSin_supp χ L h,H.inverse y (Or.inr hz)⟩)
      simp [b₂,localizedSinePush,hz,show oscillatorySin χ L (ψ y)=0 from hu]
    · simp [b₂,localizedSinePush,hz]
  have hB₂ : ContDiff ℝ shapeSmoothOrder b₂ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ Z
    · have hψ : ContDiffAt ℝ shapeSmoothOrder ψ y := H.smoothψ.contDiffAt (H.openZ.mem_nhds hy)
      have hformula : b₂ =ᶠ[𝓝 y] fun z => deriv F (ψ z)*u (ψ z) := by
        filter_upwards [H.openZ.mem_nhds hy] with z hz
        simp [b₂,localizedSinePush,hz,u]
      exact ((hF'.contDiffAt.comp y hψ).mul (hU.contDiffAt.comp y hψ)).congr_of_eventuallyEq hformula
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
        (eventually_zero_off_tsupport (fun h => hy (H.sine_push_in_Z (hB₂S h))))
  have hv₁ := oddTrial_smooth hq
  have hv₂ := oddTrial_smooth hU
  have hV₁S := oddTrial_support (isClosed_tsupport ρ) hqS
  have hV₂S := oddTrial_support (isClosed_tsupport χ) (oscSin_supp χ L)
  have hV₁ (y : ℝ) (hy : y ∈ I) : b₁ y=pushOddField F ψ v₁ y := by
    rw [pushOddField_apply,show v₁ (ψ y)=q (ψ y) from oddTrial_eq_on_nonneg (hqS.trans H.cut_positive)
      (H.ψ_nonneg y hy)]
    unfold q cosinePullback
    rw [H.inverse y (Or.inl hy)]
    by_cases hs : χ y=0
    · simp [b₁,oscillatoryCos,hs]
    · have hρ := H.cosine_plateau y hy hs
      have hn : deriv F (ψ y)≠0 := by
        have hr := H.cut_slope (ψ y) (subset_tsupport ρ (by change ρ (ψ y)≠0; rw [hρ]; norm_num))
        intro h
        rw [h,abs_zero] at hr
        exact (not_lt_of_ge hr) H.lower_pos
      rw [hρ,one_mul,mul_div_cancel₀ _ hn]
  have hV₂ (y : ℝ) (hy : y ∈ I) : b₂ y=pushOddField F ψ v₂ y := by
    rw [pushOddField_apply,show v₂ (ψ y)=u (ψ y) from oddTrial_eq_on_nonneg
      ((oscSin_supp χ L).trans H.sine_positive) (H.ψ_nonneg y hy)]
    by_cases hz : y ∈ Z
    · simp [b₂,localizedSinePush,hz,u]
    · have hn : ψ y∉tsupport χ := fun h =>
        hz (H.sine_push_in_Z ⟨ψ y,h,H.inverse y (Or.inl hy)⟩)
      simp [b₂,localizedSinePush,hz,u,oscillatorySin,zero_off_tsupport hn]
  have hcAbs (x : ℝ) : |b₁ x| ≤ C := by
    unfold b₁ oscillatoryCos
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      ((mul_one _).le.trans (H.sine_bound x))
  have huAbs (x : ℝ) : |u x| ≤ C := by
    unfold u oscillatorySin
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      ((mul_one _).le.trans (H.sine_bound x))
  have hqAbs (x : ℝ) : |q x| ≤ C/m := by
    by_cases hx : x ∈ tsupport ρ
    · have hr := H.cut_slope x hx
      have hpos := H.lower_pos.trans_le hr
      unfold q cosinePullback
      rw [abs_div,abs_mul,abs_of_nonneg (H.cut_range x).1]
      have h1 : ρ x*|b₁ (F x)| ≤ C := (mul_le_of_le_one_left (abs_nonneg _) (H.cut_range x).2).trans
        (hcAbs _)
      exact (div_le_div_of_nonneg_right h1 hpos.le).trans
        (div_le_div_of_nonneg_left H.bump_pos.le H.lower_pos hr)
    · rw [zero_off_tsupport (fun h => hx (hqS h)),abs_zero]
      exact div_nonneg H.bump_pos.le H.lower_pos.le
  have hvAbs (u : ℝ→ℝ) (B : ℝ) (h : ∀ x, |u x| ≤ B) (x : ℝ) : |oddTrial u x| ≤ 2*B := by
    unfold oddTrial
    exact (abs_sub _ _).trans ((add_le_add (h x) (h (-x))).trans_eq (by ring))
  have hb₂Abs (y : ℝ) (hy : y ∈ I) : |b₂ y| ≤ M*C := by
    have hr := hV₂ y hy
    rw [hr,pushOddField_apply,show v₂ (ψ y)=u (ψ y) from oddTrial_eq_on_nonneg
      ((oscSin_supp χ L).trans H.sine_positive) (H.ψ_nonneg y hy),abs_mul]
    exact mul_le_mul (H.push_slope y hy) (huAbs _) (abs_nonneg _) H.upper_nonneg
  refine ⟨v₁+v₂,b₁+b₂,hv₁.add hv₂,hB₁.add hB₂,?_,?_,?_,?_⟩
  · intro x
    change v₁ (-x)+v₂ (-x)= -(v₁ x+v₂ x)
    rw [show v₁ (-x)=-v₁ x from oddTrial_isOdd q x,
      show v₂ (-x)=-v₂ x from oddTrial_isOdd u x]
    ring
  · intro y hy
    rw [map_add]
    exact congrArg₂ (· + ·) (hV₁ _ hy) (hV₂ _ hy)
  · intro y hy
    exact ⟨(abs_add_le _ _).trans
      ((add_le_add (hvAbs q _ hqAbs y) (hvAbs u _ huAbs y)).trans_eq (by ring)),
      (abs_add_le _ _).trans (add_le_add (hcAbs _) (hb₂Abs _ hy))⟩
  · have hD₁ := hv₁.differentiable (by simp [shapeSmoothOrder])
    have hD₂ := hv₂.differentiable (by simp [shapeSmoothOrder])
    have hbD₁ := hB₁.differentiable (by simp [shapeSmoothOrder])
    have hbD₂ := hB₂.differentiable (by simp [shapeSmoothOrder])
    rw [velocityBracket_add_left hD₁ hD₂,velocityBracket_add_right hbD₁ hbD₂,
      velocityBracket_add_right hbD₁ hbD₂]
    rw [velocityBracket_zero_of_disjoint (H.separationXY.mono hV₁S (oscCos_supp _ _)),
      velocityBracket_zero_of_disjoint (H.separationZ.mono (hV₁S.trans (subset_union_left)) hB₂S),
      velocityBracket_zero_of_disjoint (H.separationZ.mono (hV₂S.trans (subset_union_right)) hB₂S)]
    change 0+0+(velocityBracket (oddTrial (oscillatorySin χ L)) (oscillatoryCos χ L)+0)=_
    rw [zero_add,zero_add,add_zero,bracket_oddSin_cos (H.smoothχ.differentiable (by simp [shapeSmoothOrder])) H.sine_positive]

#print axioms OscillatoryCollars.construct

end
end FeigenbaumTangency
