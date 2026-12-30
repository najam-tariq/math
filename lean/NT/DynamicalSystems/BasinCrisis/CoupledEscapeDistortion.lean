import Mathlib

namespace BasinCrisis

open Set Filter Function MeasureTheory Real
open scoped Topology ENNReal
noncomputable section

/-- The interval argument uses the density theorem only at
balls centered on the survivor. The hole may be on either side. -/
theorem survivor_measure_zero_of_small_interval_holes (S : Set ℝ)
    (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hHole : ∀ x∈S, ∀ R>0, ∃ a b u v : ℝ,
      a ≤ x ∧ x ≤ b ∧ a<b ∧ b-a ≤ R ∧
        a ≤ u ∧ u<v ∧ v ≤ b ∧ c*(b-a) ≤ v-u ∧ Disjoint S (Ioo u v)) :
    volume S=0 := by
  classical
  by_contra hz
  have hμ : (volume : Measure ℝ).restrict S ≠ 0 := by
    intro h
    have hh : (volume.restrict S) univ=(0 : Measure ℝ) univ := congrArg (fun μ : Measure ℝ => μ univ) h
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hh
    exact hz (by simpa using hh)
  letI : NeBot (ae ((volume : Measure ℝ).restrict S)) := ae_neBot.2 hμ
  obtain ⟨x,hx,hDen⟩ :=
    ((ae_restrict_mem hS).and (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S)).exists
  let q := ENNReal.ofReal (1-c/2)
  have hq : q < 1 := by
    change ENNReal.ofReal (1-c/2)<1
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
  have hEventually := hDen.eventually (lt_mem_nhds hq)
  have hHolds : {r : ℝ | q < volume (S ∩ Metric.closedBall x r) / volume (Metric.closedBall x r)}
      ∈ 𝓝[>] (0:ℝ) := hEventually
  obtain ⟨R,hR,hδ⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hHolds
  obtain ⟨a,b,u,v,ha,hb,hab,hR',hau,huv,hvb,hfrac,hdis⟩ := hHole x hx (R/2) (half_pos hR)
  let r := b-a
  let B := Metric.closedBall x r
  let H := Ioo u v
  have hr : 0<r := sub_pos.mpr hab
  have hH : H⊆B := by
    intro y hy
    apply Metric.mem_closedBall.2
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by dsimp [r]; linarith only [hy.1,hau,hb],
      by dsimp [r]; linarith only [hy.2,hvb,ha]⟩
  have hdis' : Disjoint (S∩B) H := hdis.mono_left inter_subset_left
  have hSum : volume (S∩B)+volume H ≤ volume B := by
    rw [←measure_union hdis' measurableSet_Ioo]
    exact measure_mono (union_subset inter_subset_right hH)
  have hBout : volume B=ENNReal.ofReal (2*r) := Real.volume_closedBall x r
  have hHout : volume H=ENNReal.ofReal (v-u) := Real.volume_Ioo
  have hM : volume (S∩B) ≠ ∞ :=
    ne_of_lt ((measure_mono (μ := (volume : Measure ℝ)) inter_subset_right).trans_lt (hBout ▸ ENNReal.ofReal_lt_top))
  have hBout' : volume B ≠ ∞ := hBout ▸ ENNReal.ofReal_ne_top
  have hHout' : volume H ≠ ∞ := hHout ▸ ENNReal.ofReal_ne_top
  have hReal := ENNReal.toReal_mono hBout' hSum
  rw [ENNReal.toReal_add hM hHout',hHout,hBout,ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le),
    ENNReal.toReal_ofReal (by positivity)] at hReal
  have hReal' : (volume (S∩B)).toReal ≤ (1-c/2)*(2*r) := by
    have hh : c*r ≤ v-u := hfrac
    nlinarith only [hReal,hh]
  have hLe : volume (S∩B) ≤ q*volume B := by
    rw [hBout,←ENNReal.ofReal_mul (show 0 ≤ 1-c/2 by linarith),←ENNReal.ofReal_toReal hM]
    exact ENNReal.ofReal_le_ofReal hReal'
  have hBpos : volume B≠0 := by rw [hBout]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hRatio : volume (S∩B)/volume B ≤ q := (ENNReal.div_le_iff hBpos hBout').2 hLe
  have hGt : q<volume (S∩B)/volume B := hδ (show r∈Ioo 0 R from
    ⟨hr,by change r ≤ R/2 at hR'; linarith⟩)
  exact hGt.not_ge hRatio

theorem surjective_of_uniform_deriv_lower (g : ℝ→ℝ) (hg : Differentiable ℝ g)
    (hD : ∀ x, 1 ≤ deriv g x) : Surjective g := by
  intro y
  let R := |y-g 0|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha := mul_sub_le_image_sub_of_le_deriv hg hD (show -R ≤ 0 by linarith)
  have hb := mul_sub_le_image_sub_of_le_deriv hg hD hR
  have h₁ : g (-R) ≤ y := by dsimp only [R] at ha; linarith only [ha,neg_abs_le (y-g 0)]
  have h₂ : y ≤ g R := by dsimp only [R] at hb; linarith only [hb,le_abs_self (y-g 0)]
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
    hg.continuous.continuousOn (show y∈Icc (g (-R)) (g R) from ⟨h₁,h₂⟩)
  exact ⟨x,hEq⟩

set_option maxHeartbeats 700000 in
/-- Uniform expansion and bounded distortion on width-two image
arcs suffice for almost sure escape. No independence or measure
preservation of the horizontal output is assumed. -/
theorem survivor_measure_zero_of_expanding_distortion
    (S : Set ℝ) (hS : MeasurableSet S) (g : ℕ→ℝ→ℝ)
    {Λ K ρ : ℝ} (hΛ : 1<Λ) (hK : 1 ≤ K) (hρ : 0<ρ) (hρ₁ : ρ ≤ 1/2)
    (hg : ∀ n, Differentiable ℝ (g n))
    (hExp : ∀ n x, Λ^n ≤ deriv (g n) x)
    (hDist : ∀ n u v, |g n u-g n v| ≤ 2 → deriv (g n) u ≤ K*deriv (g n) v)
    (N : ℕ) (hEsc : ∀ n≥N, ∀ j : ℤ, ∀ x, g n x∈Ioo (j:ℝ) ((j:ℝ)+ρ) → x∉S) :
    volume S=0 := by
  have hΛ₀ : 0<Λ := zero_lt_one.trans hΛ
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  let c := ρ/(2*K)
  have hc : 0<c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    apply (div_le_iff₀ (show 0<2*K by positivity)).2
    linarith
  refine survivor_measure_zero_of_small_interval_holes S hS hc hc₁ ?_
  intro x hx R hR
  have hLim : Tendsto (fun n : ℕ => 2*(Λ⁻¹)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hΛ₀.le) ((inv_lt_one₀ hΛ₀).2 hΛ)).const_mul (2:ℝ))
  obtain ⟨n,hn,hSmall⟩ :=
    ((eventually_ge_atTop N).and (hLim.eventually (gt_mem_nhds hR))).exists
  let f := g n
  have ht : Differentiable ℝ f := hg n
  have hD (y : ℝ) : Λ^n ≤ deriv f y := hExp n y
  have hD₁ (y : ℝ) : 1 ≤ deriv f y := (one_le_pow₀ hΛ.le).trans (hD y)
  have hSur := surjective_of_uniform_deriv_lower f ht hD₁
  have hMono : StrictMono f := strictMono_of_deriv_pos (fun x => zero_lt_one.trans_le (hD₁ x))
  let j := ⌊f x⌋
  obtain ⟨a,ha⟩ := hSur (f x-1)
  obtain ⟨b,hb⟩ := hSur (f x+1)
  obtain ⟨u,hu⟩ := hSur (j:ℝ)
  obtain ⟨v,hv⟩ := hSur ((j:ℝ)+ρ)
  have hax : a<x := hMono.lt_iff_lt.mp (by rw [ha]; linarith)
  have hxb : x<b := hMono.lt_iff_lt.mp (by rw [hb]; linarith)
  have hab : a<b := hax.trans hxb
  have hau : a<u := hMono.lt_iff_lt.mp (by rw [ha,hu]; have hh := Int.lt_floor_add_one (f x); dsimp [j]; linarith)
  have huv : u<v := hMono.lt_iff_lt.mp (by rw [hu,hv]; linarith)
  have hvb : v<b := hMono.lt_iff_lt.mp (by
    rw [hv,hb]
    have hh := Int.floor_le (f x)
    dsimp [j]
    linarith)
  have hLen : b-a ≤ R := by
    have h := mul_sub_le_image_sub_of_le_deriv ht hD hab.le
    rw [ha,hb] at h
    have h' : (Λ^n)*(b-a) ≤ 2 := by linarith only [h]
    have hh : b-a ≤ 2/Λ^n := (le_div_iff₀ (pow_pos hΛ₀ n)).mpr (by rwa [mul_comm])
    rw [div_eq_mul_inv,←inv_pow] at hh
    exact hh.trans hSmall.le
  obtain ⟨r,hr,hrd⟩ := exists_deriv_eq_slope f hab ht.continuous.continuousOn ht.differentiableOn
  obtain ⟨s,hs,hsd⟩ := exists_deriv_eq_slope f huv ht.continuous.continuousOn ht.differentiableOn
  have hrs : |f s-f r| ≤ 2 := by
    have hr₁ := hMono.monotone hr.1.le
    have hr₂ := hMono.monotone hr.2.le
    have hs₁ := hMono.monotone (hau.le.trans hs.1.le)
    have hs₂ := hMono.monotone (hs.2.le.trans hvb.le)
    rw [ha] at hr₁ hs₁
    rw [hb] at hr₂ hs₂
    exact abs_le.mpr ⟨by linarith only [hs₁,hr₂],by linarith only [hs₂,hr₁]⟩
  have hd : deriv f s ≤ K*deriv f r := hDist n s r hrs
  rw [hrd,hsd,ha,hb,hu,hv] at hd
  have hd' : ρ/(v-u) ≤ K*(2/(b-a)) := by
    simpa only [add_sub_cancel_left,show f x+1-(f x-1)=2 by ring] using hd
  have hfrac : c*(b-a) ≤ v-u := by
    have h := (div_le_iff₀ (sub_pos.mpr huv)).mp hd'
    have he : ρ ≤ ((K*2)*(v-u))/(b-a) := h.trans_eq (by ring)
    have hh := (le_div_iff₀ (sub_pos.mpr hab)).mp he
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<2*K by positivity)).mpr
    simpa only [mul_comm K 2,mul_comm (v-u)] using hh
  have hdis : Disjoint S (Ioo u v) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    apply hEsc n hn j y _ hy
    exact ⟨hu ▸ hMono hy'.1,hv ▸ hMono hy'.2⟩
  exact ⟨a,b,u,v,hax.le,hxb.le,hab,hLen,hau.le,huv,hvb.le,hfrac,hdis⟩

/-- A lower bound on the relative horizontal derivative
forces the same growth in the width of every subarc. -/
theorem horizontal_next_width (g h : ℝ→ℝ) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) {Λ : ℝ} (hP : ∀ t, 0 < deriv g t)
    (hQ : ∀ t, 0 < deriv h t) (hD : ∀ t, Λ*deriv g t ≤ deriv h t) (u v : ℝ) :
    Λ*|g u-g v| ≤ |h u-h v| := by
  let f (x : ℝ) := h x-Λ*g x
  have hf (x : ℝ) : HasDerivAt f (deriv h x-Λ*deriv g x) x :=
    ((hh x).hasDerivAt).sub (((hg x).hasDerivAt).const_mul Λ)
  have hMon : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
    intro t
    rw [(hf t).deriv,sub_nonneg]
    exact hD t
  have hmg := (strictMono_of_deriv_pos hP).monotone
  have hmh := (strictMono_of_deriv_pos hQ).monotone
  rcases le_total u v with huv|hvu
  · have hw := hMon huv
    rw [abs_of_nonpos (sub_nonpos.mpr (hmg huv)),abs_of_nonpos (sub_nonpos.mpr (hmh huv))]
    dsimp only [f] at hw
    linarith only [hw]
  · have hw := hMon hvu
    rw [abs_of_nonneg (sub_nonneg.mpr (hmg hvu)),abs_of_nonneg (sub_nonneg.mpr (hmh hvu))]
    dsimp only [f] at hw
    linarith only [hw]

/-- Expansion and the one-step logarithmic bound give the same
distortion constant at every iterate. The previous horizontal
image is at most 1/Λ times the width of the next one. -/
theorem horizontal_iterate_log_distortion (g J : ℕ→ℝ→ℝ)
    {Λ L : ℝ} (hΛ : 1<Λ) (hL : 0 ≤ L)
    (h₀ : g 0=id) (hg : ∀ n, Differentiable ℝ (g n))
    (hStep : ∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x)
    (hJ : ∀ n x, Λ ≤ J n x)
    (hLog : ∀ n u v, |log (J n u)-log (J n v)| ≤ L*|g n u-g n v|) :
    (∀ n x, Λ^n ≤ deriv (g n) x) ∧
    ∀ n u v, |log (deriv (g n) u)-log (deriv (g n) v)| ≤ (L/(Λ-1))*|g n u-g n v| := by
  have hΛ₀ : 0<Λ := zero_lt_one.trans hΛ
  let C := L/(Λ-1)
  have hC : 0 ≤ C := div_nonneg hL (by linarith)
  have hDeriv (n : ℕ) (x : ℝ) : Λ^n ≤ deriv (g n) x := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [hStep,pow_succ']
      exact mul_le_mul (hJ n x) ih (pow_nonneg hΛ₀.le _) (hΛ₀.le.trans (hJ n x))
  have hPos (n : ℕ) (x : ℝ) : 0<deriv (g n) x := (pow_pos hΛ₀ _).trans_le (hDeriv n x)
  have hMono (n : ℕ) : StrictMono (g n) := strictMono_of_deriv_pos (hPos n)
  have hGrow (n : ℕ) (u v : ℝ) : Λ*|g n u-g n v| ≤ |g (n+1) u-g (n+1) v| :=
    horizontal_next_width (g n) (g (n+1)) (hg n) (hg (n+1)) (hPos n) (hPos (n+1))
      (fun t => by rw [hStep]; exact mul_le_mul_of_nonneg_right (hJ n t) (hPos n t).le) u v
  refine ⟨hDeriv,?_⟩
  intro n u v
  change _ ≤ C*_
  induction n with
  | zero =>
    simp [h₀]
    exact mul_nonneg hC (abs_nonneg (u-v))
  | succ n ih =>
    rw [hStep,hStep,Real.log_mul (hΛ₀.trans_le (hJ n u)).ne' (hPos n u).ne',
      Real.log_mul (hΛ₀.trans_le (hJ n v)).ne' (hPos n v).ne']
    rw [show log (J n u)+log (deriv (g n) u)-(log (J n v)+log (deriv (g n) v)) =
      (log (J n u)-log (J n v))+(log (deriv (g n) u)-log (deriv (g n) v)) by ring]
    have hEq : L+C=C*Λ := by
      dsimp only [C]
      field_simp [ne_of_gt (sub_pos.mpr hΛ)]
      <;> ring
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ L*|g n u-g n v|+C*|g n u-g n v| := add_le_add (hLog n u v) ih
      _ = C*(Λ*|g n u-g n v|) := by rw [←add_mul,hEq,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGrow n u v) hC

/-- Full-measure escape from the horizontal Jacobian and its log
variation. This is the direct interface for the lifted cone
and curvature estimates of the fully coupled map. -/
theorem survivor_measure_zero_of_horizontal_jacobian
    (S : Set ℝ) (hS : MeasurableSet S) (g J : ℕ→ℝ→ℝ)
    {Λ L ρ : ℝ} (hΛ : 1<Λ) (hL : 0 ≤ L) (hρ : 0<ρ) (hρ₁ : ρ ≤ 1/2)
    (h₀ : g 0=id) (hg : ∀ n, Differentiable ℝ (g n))
    (hStep : ∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x)
    (hJ : ∀ n x, Λ ≤ J n x)
    (hLog : ∀ n u v, |log (J n u)-log (J n v)| ≤ L*|g n u-g n v|)
    (N : ℕ) (hEsc : ∀ n≥N, ∀ j : ℤ, ∀ x, g n x∈Ioo (j:ℝ) ((j:ℝ)+ρ) → x∉S) :
    volume S=0 := by
  obtain ⟨hDeriv,hDist⟩ := horizontal_iterate_log_distortion g J hΛ hL h₀ hg hStep hJ hLog
  let C := L/(Λ-1)
  let K := exp (2*C)
  have hC : 0 ≤ C := div_nonneg hL (sub_pos.mpr hΛ).le
  have hK : 1 ≤ K := Real.one_le_exp (by dsimp [C]; positivity)
  apply survivor_measure_zero_of_expanding_distortion S hS g hΛ hK hρ hρ₁ hg hDeriv _ N hEsc
  intro n u v hv
  have hPos (x : ℝ) : 0<deriv (g n) x :=
    (pow_pos (zero_lt_one.trans hΛ) _).trans_le (hDeriv n x)
  have h := (abs_le.mp (hDist n u v)).2.trans (mul_le_mul_of_nonneg_left hv hC)
  have hh : log (deriv (g n) u) ≤ 2*C+log (deriv (g n) v) := by linarith only [h]
  have he := exp_le_exp.mpr hh
  rw [exp_add,exp_log (hPos u),exp_log (hPos v)] at he
  exact he

#print axioms survivor_measure_zero_of_small_interval_holes
#print axioms survivor_measure_zero_of_expanding_distortion
#print axioms horizontal_next_width
#print axioms horizontal_iterate_log_distortion
#print axioms survivor_measure_zero_of_horizontal_jacobian

end
end BasinCrisis
