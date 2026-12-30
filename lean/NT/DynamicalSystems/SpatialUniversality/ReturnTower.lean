import NT.DynamicalSystems.SpatialUniversality.Stationarity

namespace FeigenbaumSpatial

open Filter Set Function
open scoped Topology

theorem scale_mapsTo_core {a : ℝ} (ha : 0<a) (ha' : a≤1/4) :
    MapsTo (fun x : ℝ => (-a)*x) (core a) (core a) := by
  intro x hx
  have h₁ : -a*x≥ -a := by nlinarith only [mul_le_mul_of_nonneg_left hx.2 ha.le]
  have h₂ : -a*x≤a^2 := by nlinarith only [mul_le_mul_of_nonneg_left hx.1 ha.le]
  have ha2 : a^2≤1 := by nlinarith only [ha,ha',mul_nonneg ha.le (sub_nonneg.mpr ha')]
  exact ⟨by simpa only [neg_mul] using h₁, h₂.trans ha2⟩

theorem scale_mapsTo_open_core {a : ℝ} (ha : 0<a) (ha' : a≤1/4) :
    MapsTo (fun x : ℝ => (-a)*x) (Ioo (-a) 1) (Ioo (-a) 1) := by
  intro x hx
  have h₁ := mul_lt_mul_of_pos_left hx.2 ha
  have h₂ := mul_lt_mul_of_pos_left hx.1 ha
  have ha2 : a^2≤1 := by nlinarith only [ha,ha',mul_nonneg ha.le (sub_nonneg.mpr ha')]
  refine ⟨?_,?_⟩
  · linarith only [h₁]
  · have hh : (-a)*x<a^2 := by linarith only [h₂]
    exact hh.trans_le ha2

/-- The precise two-step identity on [-a,1] follows from the local
quadratic tip and the right-branch tile relation. -/
theorem first_return_identity {a : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    {x : ℝ} (hx : x∈core a) :
    F (F ((-a)*x))=(-a)*F x := by
  have hleft : -1≤x := (by linarith : (-1:ℝ)≤ -a).trans hx.1
  have hax : |x|≤1 := abs_le.mpr ⟨hleft,hx.2⟩
  have htipx : (-a)*x∈Icc (-a) a := by
    have hz : |(-a)*x|≤a := by
      rw [abs_mul,abs_neg,abs_of_pos ha]
      simpa using mul_le_mul_of_nonneg_left hax ha.le
    exact abs_le.mp hz
  have he : F ((-a)*x)=transition a |x| := by
    rw [htip _ htipx,transition,sq_abs]
    field_simp
  rw [he,hscale _ ⟨abs_nonneg _,hax⟩]
  have hF : F |x|=F x := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]
    · have hnx : x<0 := lt_of_not_ge h
      have hx₁ : x∈Icc (-a) a := ⟨hx.1,hnx.le.trans ha.le⟩
      have hx₂ : -x∈Icc (-a) a := ⟨by linarith,by linarith only [hx.1]⟩
      rw [abs_of_neg hnx,htip _ hx₂,htip _ hx₁,neg_sq]
  rw [hF]

theorem scaled_returns {a : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hF : MapsTo F (core a) (core a))
    (hR : ∀ x∈core a, F (F ((-a)*x))=(-a)*F x) (n : ℕ)
    {x : ℝ} (hx : x∈core a) :
    (F^[2^n]) (((-a)^n)*x)=((-a)^n)*F x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hy := scale_mapsTo_core ha ha' hx
    rw [pow_succ (2:ℕ),Nat.mul_two,Function.iterate_add_apply,pow_succ (-a),
      mul_assoc,mul_assoc,ih hy,ih (hF hy),hR x hx]

theorem scaled_point_in_open_core {a q : ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hq : q∈Ioo (-a) 1) (n : ℕ) :
    ((-a)^n)*q∈Ioo (-a) 1 := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact scale_mapsTo_open_core ha ha' ih

/-- All the dyadic precritical returns are actually flat, and their
basepoints approach the tip. This uses an equality on a neighborhood
after scaling, not a derivative obtained merely from a pointwise orbit. -/
theorem quadratic_core_flat_return_tower
    {a q : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hq : q∈Icc (0:ℝ) 1) (hfix : transition a q=q)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    (hF : MapsTo F (core a) (core a)) (hd : DifferentiableAt ℝ F q) :
    Tendsto (fun n : ℕ => ((-a)^n)*q) atTop (𝓝 0) ∧
    ∀ n : ℕ, (((-a)^n)*q∈Ioo (-a) 1) ∧
      (F^[2^n]) (((-a)^n)*q)=0 ∧ HasDerivAt (F^[2^n]) 0 (((-a)^n)*q) := by
  have hall := fun x hx => first_return_identity ha ha' htip hscale (x:=x) hx
  have habs : |-a|<1 := by rw [abs_neg,abs_of_pos ha]; linarith
  refine ⟨by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const q,?_⟩
  obtain ⟨hl,hr⟩ := fixed_mem ha ha' hq hfix
  have hqI : q∈Ioo (-a) 1 := ⟨by linarith,hr⟩
  obtain ⟨hz,hder⟩ := fixed_inverse_stationary ha ha' hq hfix hscale hd
  intro n
  let B := (-a)^n
  have hB : B≠0 := pow_ne_zero n (neg_ne_zero.mpr ha.ne')
  have hA : HasDerivAt (fun y => y/B) (1/B) (B*q) :=
    (hasDerivAt_id (B*q)).div_const B
  have hAq : (B*q)/B=q := mul_div_cancel_left₀ q hB
  have hD₀ : HasDerivAt (F ∘ (fun y => y/B)) 0 (B*q) := by
    simpa only [zero_mul] using hder.comp_of_eq (B*q) hA hAq.symm
  have hD : HasDerivAt (fun y => B*F (y/B)) 0 (B*q) := by
    simpa only [mul_zero,Function.comp_apply] using hD₀.const_mul B
  have hnear : ∀ᶠ y in 𝓝 (B*q), y/B∈core a := by
    have ht := hA.continuousAt.tendsto
    rw [hAq] at ht
    exact ht.eventually (Icc_mem_nhds hqI.1 hqI.2)
  have hE : F^[2^n] =ᶠ[𝓝 (B*q)] fun y => B*F (y/B) := by
    filter_upwards [hnear] with y hy
    have ho := scaled_returns ha ha' hF hall n hy
    change (F^[2^n]) (B*(y/B))=B*F (y/B) at ho
    rwa [mul_div_cancel₀ _ hB] at ho
  have hval := scaled_returns ha ha' hF hall n (Ioo_subset_Icc_self hqI)
  exact ⟨scaled_point_in_open_core ha ha' hqI n,by simpa only [hz,mul_zero] using hval,
    hD.congr_of_eventuallyEq hE⟩

#print axioms scaled_returns
#print axioms quadratic_core_flat_return_tower

end FeigenbaumSpatial
