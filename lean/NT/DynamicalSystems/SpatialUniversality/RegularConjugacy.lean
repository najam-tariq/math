import NT.DynamicalSystems.SpatialUniversality.ReturnTower

namespace FeigenbaumSpatial

open Filter Set Function
open scoped Topology

def IntertwinesOn (I : Set ℝ) (F G H : ℝ → ℝ) : Prop :=
  ∀ x∈I, H (F x)=G (H x)

theorem iterate_intertwines_on {I : Set ℝ} {F G H : ℝ → ℝ}
    (hF : MapsTo F I I) (h : IntertwinesOn I F G H) (n : ℕ)
    {x : ℝ} (hx : x∈I) :
    H ((F^[n]) x)=(G^[n]) (H x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← h x hx,ih (hF hx)]

theorem iterate_has_nonzero_derivative_of_steps {G : ℝ → ℝ} {q : ℝ} (n : ℕ)
    (h : ∀ j<n, ∃ d : ℝ, d≠0 ∧ HasDerivAt G d ((G^[j]) q)) :
    ∃ d : ℝ, d≠0 ∧ HasDerivAt (G^[n]) d q := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,hasDerivAt_id q⟩
  | succ n ih =>
    obtain ⟨d,hd,hG⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨e,he,hG'⟩ := h n (Nat.lt_succ_self n)
    have hc := hG'.comp q hG
    refine ⟨e*d,mul_ne_zero he hd,?_⟩
    rw [show G^[n+1]=G ∘ (G^[n]) from funext (Function.iterate_succ_apply' G n)]
    exact hc

/-- A regularized nonzero return derivative forces a stationary
coordinate change at the return's original basepoint, whenever the
coordinate has a derivative there. -/
theorem repair_forces_coordinate_flatness
    {I : Set ℝ} {F G H : ℝ → ℝ} {x d D : ℝ} {n : ℕ}
    (hF : MapsTo F I I) (hI : I∈𝓝 x)
    (h : IntertwinesOn I F G H) (hx : HasDerivAt H d x)
    (h₀ : HasDerivAt H D 0) (hv : (F^[n]) x=0)
    (hFlat : HasDerivAt (F^[n]) 0 x)
    (hreg : ∀ j<n, ∃ e : ℝ, e≠0 ∧ HasDerivAt G e ((G^[j]) (H x))) :
    d=0 := by
  obtain ⟨e,he,hG⟩ := iterate_has_nonzero_derivative_of_steps n hreg
  have hGF := hG.comp x hx
  have hHF : HasDerivAt (H ∘ F^[n]) 0 x := by
    simpa only [mul_zero] using h₀.comp_of_eq x hFlat hv.symm
  have hEq : (G^[n]) ∘ H =ᶠ[𝓝 x] H ∘ F^[n] := by
    filter_upwards [hI] with y hy
    exact (iterate_intertwines_on hF h n hy).symm
  have hd := hGF.unique (hHF.congr_of_eventuallyEq hEq)
  exact (mul_eq_zero.mp hd).resolve_left he

/-- For any C¹ coordinate regular at the tip, all sufficiently deep
precritical returns fail to have nonzero step derivatives throughout.
This holds for an interval conjugacy; no global extension assumption
is imposed on its intertwining identity. -/
theorem quadratic_core_eventually_no_regular_repair
    {a q D : ℝ} {F G H : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hq : q∈Icc (0:ℝ) 1) (hfix : transition a q=q)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    (hF : MapsTo F (core a) (core a)) (hd : DifferentiableAt ℝ F q)
    (h : IntertwinesOn (core a) F G H)
    (hC : ContDiffAt ℝ 1 H 0) (h₀ : HasDerivAt H D 0) (hD : 0<D) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j<2^n, ∃ e : ℝ, e≠0 ∧
      HasDerivAt G e ((G^[j]) (H (((-a)^n)*q))) := by
  obtain ⟨ht,hflat⟩ := quadratic_core_flat_return_tower ha ha' hq hfix htip hscale hF hd
  have hcont : ContinuousAt (deriv H) (0:ℝ) :=
    (hC.derivWithin (m:=0) (by norm_num)).continuousAt
  have hp : ∀ᶠ y in 𝓝 (0:ℝ), 0<deriv H y :=
    hcont.tendsto.eventually (lt_mem_nhds (by simpa only [h₀.deriv] using hD))
  have hc : ∀ᶠ y in 𝓝 (0:ℝ), ContDiffAt ℝ 1 H y := hC.eventually (by norm_num)
  filter_upwards [ht.eventually hp,ht.eventually hc] with n hn hCn hreg
  obtain ⟨hi,hv,hFd⟩ := hflat n
  have hders := (hCn.differentiableAt_one).hasDerivAt
  have hz := repair_forces_coordinate_flatness hF (Icc_mem_nhds hi.1 hi.2) h hders h₀ hv hFd hreg
  exact (lt_irrefl 0) (hz ▸ hn)

#print axioms quadratic_core_eventually_no_regular_repair

end FeigenbaumSpatial
