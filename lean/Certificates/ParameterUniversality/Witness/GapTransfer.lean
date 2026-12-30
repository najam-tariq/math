import Witness.RootAsymptotics

namespace FeigenbaumTangency

open Filter Set
open scoped Topology

def gap (b : ℕ→ℝ) (n : ℕ) : ℝ := b (n+1)-b n
noncomputable def gapRatio (b : ℕ→ℝ) (n : ℕ) : ℝ := gap b n/gap b (n+1)

/-- A nonzero leading geometric term in the distances to the
accumulation parameter transfers to the actual adjacent gaps. In
particular no quantitative bound on consecutive remainder
differences is additionally required. -/
theorem geometric_distances_gap_ratio {b : ℕ→ℝ} {bStar q C : ℝ}
    (hq : 0<q) (hq1 : q<1) (hC : 0<C)
    (h : Tendsto (fun n : ℕ => (bStar-b n)/q^n) atTop (𝓝 C)) :
    (∀ᶠ n in atTop, b n<b (n+1)) ∧ Tendsto (gapRatio b) atTop (𝓝 q⁻¹) := by
  let d := fun n : ℕ => (bStar-b n)/q^n
  have hnext : Tendsto (fun n : ℕ => d (n+1)) atTop (𝓝 C) :=
    h.comp (tendsto_add_atTop_nat 1)
  let G := C-q*C
  have hG : 0<G := by
    have hp := mul_pos hC (sub_pos.mpr hq1)
    dsimp [G]
    nlinarith only [hp]
  let e := fun n : ℕ => gap b n/q^n
  have he : Tendsto e atTop (𝓝 G) := by
    have hh := h.sub (hnext.const_mul q)
    apply hh.congr'
    refine Eventually.of_forall fun n => ?_
    change d n-q*d (n+1)=e n
    unfold d e gap
    rw [pow_succ']
    field_simp [hq.ne',pow_ne_zero _ hq.ne']
    <;> ring
  have hePos : ∀ᶠ n in atTop, 0<e n := he.eventually (lt_mem_nhds hG)
  refine ⟨hePos.mono (fun n hn => ?_),?_⟩
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos hq _)).mp hn)
  have heN : Tendsto (fun n : ℕ => e (n+1)) atTop (𝓝 G) :=
    he.comp (tendsto_add_atTop_nat 1)
  have hqG : q*G≠0 := mul_ne_zero hq.ne' hG.ne'
  have hh := he.div (heN.const_mul q) hqG
  have hlim : G/(q*G)=q⁻¹ := by field_simp [hq.ne',hG.ne']
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hePos] with n hn
  have hn' : gap b (n+1)≠0 := ((div_pos_iff_of_pos_right (pow_pos hq _)).mp hn).ne'
  change e n/(q*e (n+1))=gapRatio b n
  unfold e gapRatio
  rw [pow_succ']
  field_simp [hq.ne',pow_ne_zero _ hq.ne',hn']

/-- A regular physical coordinate preserves the root order and the
scale of the distances. This uses the difference quotient of the
actual coordinate, not a guessed asymptotic substitution. -/
theorem physical_distances_from_root_scale {τ : ℕ→ℝ} {p : ℝ→ℝ} {d q A : ℝ}
    (hp : HasDerivAt p d 0) (hq : 0<q)
    (hτ : Tendsto τ atTop (𝓝 0)) (hτne : ∀ᶠ n in atTop, τ n≠0)
    (hr : Tendsto (fun n => τ n/q^n) atTop (𝓝 (-Real.sqrt A))) :
    Tendsto (fun n => (p 0-p (τ n))/q^n) atTop (𝓝 (d*Real.sqrt A)) := by
  have ht : Tendsto τ atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hτ,hτne⟩
  have hdiv : Tendsto (fun x => (p x-p 0)/x) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
    have hh : slope p 0=(fun x => (p x-p 0)/x) := by funext x; rw [slope_def_field,sub_zero]
    rw [← hh]
    exact hp.tendsto_slope
  have hprod := (hdiv.comp ht).neg.mul hr
  rw [neg_mul_neg] at hprod
  apply hprod.congr'
  filter_upwards [hτne] with n hn
  change -((p (τ n)-p 0)/(τ n))*(τ n/q^n)=(p 0-p (τ n))/q^n
  field_simp [hn,pow_ne_zero _ hq.ne']
  <;> ring

noncomputable def physicalParameter (pStar eps t : ℝ) : ℝ :=
  pStar*Real.exp (t/eps)

theorem physicalParameter_hasDerivAt (pStar eps : ℝ) :
    HasDerivAt (physicalParameter pStar eps) (pStar/eps) 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).div_const eps).exp.const_mul pStar)
  simpa [physicalParameter,div_eq_mul_inv] using h

/-- In the actual multiplier the adjacent-gap ratio has limit √δ,
strictly different from δ. This theorem supplies the leaf
intersections from chart estimates and does not assume a sequence of
roots or a gap asymptotic as an input. -/
theorem physical_quadratic_gap_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : QuadraticChart E) (K : CenterGraphs D)
    {δ A pStar eps : ℝ} (hδ : 1<δ) (hA : 0<A) (hpValue : 0<pStar) (heps : 0<eps)
    (hscale : Tendsto (fun n : ℕ => K.graph n 0/(((Real.sqrt δ)⁻¹)^n)^2) atTop (𝓝 A)) :
    ∃ τ : ℕ→ℝ, (∀ᶠ n in atTop, τ n∈Ioo (-D.r) 0 ∧ error D K n (τ n)=0) ∧
      Tendsto τ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, physicalParameter pStar eps (τ n)<physicalParameter pStar eps (τ (n+1))) ∧
      Tendsto (gapRatio (fun n => physicalParameter pStar eps (τ n))) atTop (𝓝 (Real.sqrt δ)) ∧
      Real.sqrt δ≠δ := by
  have hδ0 : 0<δ := (by norm_num : (0:ℝ)<1).trans hδ
  have hs : 0<Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hs2 := Real.sq_sqrt hδ0.le
  have hs1 : 1<Real.sqrt δ := by
    by_contra! h
    nlinarith only [hs2,hδ,mul_nonneg hs.le (sub_nonneg.mpr h)]
  have hq : 0<(Real.sqrt δ)⁻¹ := inv_pos.mpr hs
  have hq1 : (Real.sqrt δ)⁻¹<1 := inv_lt_one_of_one_lt₀ hs1
  obtain ⟨τ,hτ,h0,hr⟩ := quadratic_chart_root_asymptotics D K hq hq1 hA hscale
  have hτne : ∀ᶠ n in atTop, τ n≠0 := hτ.mono (fun _ h => h.1.2.ne)
  have hp := physical_distances_from_root_scale
    (physicalParameter_hasDerivAt pStar eps) hq h0 hτne hr
  have hC : 0<(pStar/eps)*Real.sqrt A := mul_pos (div_pos hpValue heps) (Real.sqrt_pos.mpr hA)
  obtain ⟨hord,hgap⟩ := geometric_distances_gap_ratio hq hq1 hC hp
  refine ⟨τ,hτ,h0,hord,by simpa only [inv_inv] using hgap,?_⟩
  intro h
  rw [h] at hs2
  nlinarith only [hs2,mul_pos hδ0 (sub_pos.mpr hδ)]

#print axioms geometric_distances_gap_ratio
#print axioms physical_quadratic_gap_ratio

end FeigenbaumTangency
