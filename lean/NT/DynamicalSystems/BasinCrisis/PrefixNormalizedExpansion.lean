import NT.DynamicalSystems.BasinCrisis.UnstableGraphSeedPrefixes

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology ENNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 900000 in
/-- Lower horizontal expansion after a long prefix, relative to the
measure of its shrinking source interval. The lower bound depends
on the prefix's image width but does not deteriorate as the number of
prefix iterates increases. -/
theorem normalized_derivative_lower_after_prefix
    (g J : ℕ→ℝ→ℝ) {Λ C : ℝ} (hΛ : 1<Λ) (hC : 0≤C)
    (h₀ : g 0=id) (hg : ∀ n, Differentiable ℝ (g n))
    (hStep : ∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x)
    (hJ : ∀ n x, Λ≤J n x)
    (hLog : ∀ n u v, |log (J n u)-log (J n v)|≤C*|g n u-g n v|)
    (m : ℕ) {a b : ℝ} (hab : a<b) :
    ∀ (n : ℕ) (t : ℝ), t∈Icc a b →
      (Λ^n * exp (-(C/(Λ-1)*(g m b-g m a))))*(g m b-g m a) ≤
        (b-a)*deriv (g (m+n)) t := by
  obtain ⟨hGrow,hDist⟩ := horizontal_iterate_log_distortion g J hΛ hC h₀ hg hStep hJ hLog
  have hΛ₀ : 0<Λ := zero_lt_one.trans hΛ
  have hPos (k : ℕ) (t : ℝ) : 0<deriv (g k) t := (pow_pos hΛ₀ k).trans_le (hGrow k t)
  have hMono : StrictMono (g m) := strictMono_of_deriv_pos (hPos m)
  let w := g m b-g m a
  let E := C/(Λ-1)*w
  have hw : 0<w := sub_pos.mpr (hMono hab)
  have hE : 0≤E := mul_nonneg (div_nonneg hC (sub_nonneg.mpr hΛ.le)) hw.le
  obtain ⟨s,hs,hSlope⟩ := exists_deriv_eq_slope (g m) hab
    (hg m).continuous.continuousOn (hg m).differentiableOn
  have hInit (t : ℝ) (ht : t∈Icc a b) : exp (-E)*w≤(b-a)*deriv (g m) t := by
    have hWidth : |g m s-g m t|≤w := by
      apply abs_le.mpr
      dsimp [w]
      have h₁ := hMono.monotone hs.1.le
      have h₂ := hMono.monotone hs.2.le
      have h₃ := hMono.monotone ht.1
      have h₄ := hMono.monotone ht.2
      exact ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
    have hE' : log (deriv (g m) s)-log (deriv (g m) t)≤E :=
      (le_abs_self _).trans ((hDist m s t).trans
        (mul_le_mul_of_nonneg_left hWidth (div_nonneg hC (sub_nonneg.mpr hΛ.le))))
    have he := exp_le_exp.mpr (show -E+log (deriv (g m) s)≤log (deriv (g m) t) by
      linarith only [hE'])
    rw [exp_add,exp_log (hPos m s),exp_log (hPos m t),hSlope,←mul_div_assoc] at he
    apply (div_le_iff₀ (sub_pos.mpr hab)).mp at he
    rw [mul_comm (deriv (g m) t)] at he
    exact he
  have hLater (n : ℕ) (t : ℝ) : Λ^n*deriv (g m) t≤deriv (g (m+n)) t := by
    induction n with
    | zero => simp only [pow_zero,one_mul,Nat.add_zero,le_refl]
    | succ n ih =>
      change Λ^(n+1)*deriv (g m) t≤deriv (g (m+(n+1))) t
      rw [←Nat.add_assoc,hStep,pow_succ',mul_assoc]
      exact ((mul_le_mul_of_nonneg_left ih hΛ₀.le).trans
        (mul_le_mul_of_nonneg_right (hJ (m+n) t) (hPos _ _).le))
  intro n t ht
  calc
    _ = Λ^n*(exp (-E)*w) := by dsimp only [E,w]; ring
    _ ≤ Λ^n*((b-a)*deriv (g m) t) := mul_le_mul_of_nonneg_left (hInit t ht) (pow_nonneg hΛ₀.le _)
    _ = (b-a)*(Λ^n*deriv (g m) t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hLater n t) (sub_nonneg.mpr hab.le)

set_option maxHeartbeats 1100000 in
/-- After a prefix whose image has fixed positive width, the mass of
the two incomplete end pieces after n further iterates is bounded by
a geometric term independent of the prefix length and input width. -/
theorem complete_prefix_cut_normalized_loss
    (g J : ℕ→ℝ→ℝ) {Λ C : ℝ} (hΛ : 1<Λ) (hC : 0≤C)
    (h₀ : g 0=id) (hg : ∀ n, Differentiable ℝ (g n))
    (hStep : ∀ n x, deriv (g (n+1)) x=J n x*deriv (g n) x)
    (hJ : ∀ n x, Λ≤J n x)
    (hLog : ∀ n u v, |log (J n u)-log (J n v)|≤C*|g n u-g n v|)
    (W : SeedInterval) (m n : ℕ) :
    let w := g m W.right-g m W.left
    let growth := (Λ^n*exp (-(C/(Λ-1)*w)))*w
    2≤growth →
      2≤g (m+n) W.right-g (m+n) W.left ∧
      ∃ x y : ℝ, W.left≤x ∧ x<y ∧ y≤W.right ∧
        g (m+n) x=(⌈g (m+n) W.left⌉:ℤ) ∧ g (m+n) y=(⌊g (m+n) W.right⌋:ℤ) ∧
        (W.lengthLaw : Measure ℝ) (Ioc W.left W.right \ Ioc x y) ≤ ENNReal.ofReal (2/growth) := by
  let w := g m W.right-g m W.left
  let G := (Λ^n*exp (-(C/(Λ-1)*w)))*w
  dsimp only
  intro hWide
  change 2≤G at hWide
  have hG : 0<G := (by norm_num : (0:ℝ)<2).trans_le hWide
  let R := G/W.width
  let f := g (m+n)
  have hDer (t : ℝ) (ht : t∈Icc W.left W.right) : R≤deriv f t := by
    have := normalized_derivative_lower_after_prefix g J hΛ hC h₀ hg hStep hJ hLog m W.proper n t ht
    apply (div_le_iff₀ W.width_pos).mpr
    rw [mul_comm (deriv f t) W.width]
    exact this
  have hSeg (x y : ℝ) (hx : x∈Icc W.left W.right) (hy : y∈Icc W.left W.right)
      (hxy : x≤y) : R*(y-x)≤f y-f x :=
    (convex_Icc (𝕜:=ℝ) W.left W.right).mul_sub_le_image_sub_of_le_deriv
      (hg _).continuous.continuousOn (hg _).differentiableOn
      (fun t ht => hDer t (interior_subset ht)) x hx y hy hxy
  have hSpan : 2≤f W.right-f W.left := by
    have hh := hSeg _ _ ⟨le_rfl,W.proper.le⟩ ⟨W.proper.le,le_rfl⟩ W.proper.le
    change (G/W.width)*W.width≤f W.right-f W.left at hh
    rw [div_mul_cancel₀ _ W.width_pos.ne'] at hh
    exact hWide.trans hh
  have hGlobal := (horizontal_iterate_log_distortion g J hΛ hC h₀ hg hStep hJ hLog).1
  obtain ⟨x,y,_,hx,hxy,hy,hLeft,hRight,_,_,_,_,_⟩ :=
    complete_plaque_cut_on f (hg _) (one_le_pow₀ hΛ.le) (hGlobal (m+n)) W hSpan
  refine ⟨hSpan,x,y,hx,hxy,hy,hLeft,hRight,?_⟩
  have hLeftMass := hSeg _ _ ⟨le_rfl,W.proper.le⟩ ⟨hx,hxy.le.trans hy⟩ hx
  have hRightMass := hSeg _ _ ⟨hx.trans hxy.le,hy⟩ ⟨W.proper.le,le_rfl⟩ hy
  rw [hLeft] at hLeftMass
  rw [hRight] at hRightMass
  have hSum : R*((x-W.left)+(W.right-y))≤2 := by
    linarith only [hLeftMass,hRightMass,Int.ceil_lt_add_one (f W.left),Int.lt_floor_add_one (f W.right)]
  have hNorm : W.width⁻¹*((x-W.left)+(W.right-y))≤2/G := by
    apply (le_div_iff₀ hG).mpr
    rw [show W.width⁻¹*((x-W.left)+(W.right-y))*G=R*((x-W.left)+(W.right-y)) by
      dsimp only [R]; ring]
    exact hSum
  have hDiff : Ioc W.left W.right \ Ioc x y ⊆ Ioc W.left x ∪ Ioc y W.right := by
    intro z hz
    rcases le_or_gt z x with hz'|hz'
    · exact Or.inl ⟨hz.1.1,hz'⟩
    · exact Or.inr ⟨lt_of_not_ge (fun ht => hz.2 ⟨hz',ht⟩),hz.1.2⟩
  have hV : (volume : Measure ℝ) (Ioc W.left W.right \ Ioc x y)≤
      ENNReal.ofReal ((x-W.left)+(W.right-y)) :=
    (measure_mono hDiff).trans ((measure_union_le _ _).trans_eq (by
      rw [Real.volume_Ioc,Real.volume_Ioc,ENNReal.ofReal_add (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]))
  change ((ENNReal.ofReal W.width)⁻¹ • (volume : Measure ℝ).restrict (Ioc W.left W.right))
    (Ioc W.left W.right \ Ioc x y)≤ENNReal.ofReal (2/G)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_Ioc.diff measurableSet_Ioc),
    inter_eq_left.mpr diff_subset]
  exact (mul_le_mul_right hV _).trans (by
    rw [←ENNReal.ofReal_inv_of_pos W.width_pos,←ENNReal.ofReal_mul (inv_nonneg.mpr W.width_pos.le)]
    exact ENNReal.ofReal_le_ofReal hNorm)

#print axioms normalized_derivative_lower_after_prefix
#print axioms complete_prefix_cut_normalized_loss

end
end BasinCrisis
