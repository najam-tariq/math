import Witness.LanfordUniformTimeJet
import Witness.AppendixAShape
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FeigenbaumTangency

open Filter Set
open scoped Topology
noncomputable section

private abbrev X : ℝ×ℝ := (0,1)
private abbrev P : ℝ×ℝ := (1,0)

private theorem linear_right_apply (L : (ℝ×ℝ) →L[ℝ] ℝ) (t : ℝ) :
    L (0,t)=t*L X := by
  have ht : ((0,t):ℝ×ℝ)=t • X := by ext <;> simp [X]
  calc
    L (0,t) = L (t • X) := congrArg L ht
    _ = t * L X := L.map_smul t X

private theorem linear_on_lift (L : (ℝ×ℝ) →L[ℝ] ℝ) (t : ℝ) :
    L (1,t)=L P+t*L X := by
  rw [show ((1,t):ℝ×ℝ)=P+(0,t) by ext <;> simp [P], map_add,linear_right_apply]

/-- At a multiplier-minus-one fixed point the fixed-point equation has a
nonsingular spatial derivative. The multiplier along the true implicit
cycle branch has derivative `R_px + R_xx R_p / 2`. -/
theorem local_flip_multiplier_criterion {R : ℝ×ℝ → ℝ} {p x : ℝ}
    (hR : ContDiff ℝ shapeSmoothOrder R)
    (hfix : R (p,x)=x) (hflip : planePartial X R (p,x) = -1) :
    ∃ u : ℝ→ℝ, u p=x ∧
      (∀ᶠ t in 𝓝 p, R (t,u t)=u t) ∧
      (∀ᶠ z in 𝓝 ((p,x):ℝ×ℝ), R z=z.2 ↔ u z.1=z.2) ∧
      HasDerivAt u (planePartial P R (p,x)/2) p ∧
      HasDerivAt (fun t => planePartial X R (t,u t))
        (planePartial P (planePartial X R) (p,x) +
          planePartial P R (p,x)/2 * planePartial X (planePartial X R) (p,x)) p := by
  let q : ℝ×ℝ := (p,x)
  let H : ℝ×ℝ → ℝ := fun z => R z-z.2
  have hc : ContDiffAt ℝ shapeSmoothOrder H q := (hR.sub contDiff_snd).contDiffAt
  have h0 : H q=0 := sub_eq_zero.mpr hfix
  have dR : DifferentiableAt ℝ R q := hR.differentiable (by simp [shapeSmoothOrder]) q
  have hH (v : ℝ×ℝ) : fderiv ℝ H q v = fderiv ℝ R q v-v.2 := by
    have h := dR.hasFDerivAt.sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv v
  let L := fderiv ℝ H q ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL (z : ℝ) : L z = -2*z := by
    change fderiv ℝ H q (0,z)=_
    rw [hH,linear_right_apply]
    have k : fderiv ℝ R q X = -1 := hflip
    rw [k]
    ring
  let I : ℝ →L[ℝ] ℝ := (-1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hLI : L ∘L I = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro z
    change L ((-1/2)*z)=z
    rw [hL]
    ring
  have hIL : I ∘L L = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro z
    change (-1/2)*L z=z
    rw [hL]
    ring
  have hi := ContinuousLinearMap.IsInvertible.of_inverse hLI hIL
  have hOrder : shapeSmoothOrder≠0 := by simp [shapeSmoothOrder]
  let u := hc.implicitFunction hOrder hi
  have hu : u p=x := hc.implicitFunction_apply_self hOrder hi
  have hNear : ∀ᶠ t in 𝓝 p, R (t,u t)=u t := by
    filter_upwards [hc.eventually_apply_implicitFunction hOrder hi] with t ht
    apply sub_eq_zero.mp
    exact ht.trans h0
  have hUnique : ∀ᶠ z in 𝓝 q, R z=z.2 ↔ u z.1=z.2 := by
    filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hOrder hi] with z hz
    rw [←sub_eq_zero,←show H z=R z-z.2 from rfl,←h0]
    exact hz
  have du := (hc.hasStrictFDerivAt_implicitFunction hOrder hi).hasFDerivAt.hasDerivAt
  have hInv : L.inverse=I := ContinuousLinearMap.inverse_eq hLI hIL
  have hd : HasDerivAt u (planePartial P R q/2) p := by
    convert du using 1
    change planePartial P R q/2 = -L.inverse (fderiv ℝ H q P)
    rw [hInv,hH]
    change fderiv ℝ R q P/2 = -((-1/2)*(fderiv ℝ R q P-0))
    ring
  refine ⟨u,hu,hNear,hUnique,hd,?_⟩
  have hDM : DifferentiableAt ℝ (planePartial X R) (p,u p) := by
    exact (planePartial_smooth hR X).differentiable (by simp [shapeSmoothOrder]) _
  have hComp := hDM.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_id p).prodMk hd)
  change HasDerivAt (fun t => planePartial X R (t,u t))
    (fderiv ℝ (planePartial X R) (p,u p) (1,planePartial P R q/2)) p at hComp
  rw [hu,linear_on_lift] at hComp
  exact hComp

private theorem negative_slope_flip_crossing {m : ℝ→ℝ} {p d : ℝ}
    (h : HasDerivAt m d p) (hbase : m p = -1) (hd : d<0) :
    (∀ᶠ t in 𝓝[<] p, |m t|<1) ∧ (∀ᶠ t in 𝓝[>] p, m t < -1) := by
  have ⟨hleft,hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h
  have hf : ∀ᶠ t in 𝓝 p, m t<1 :=
    h.continuousAt.tendsto.eventually (Iio_mem_nhds (by rw [hbase]; norm_num))
  have hfl := hf.filter_mono (show 𝓝[<] p ≤ 𝓝 p from nhdsWithin_le_nhds)
  constructor
  · filter_upwards [hleft.eventually (Iio_mem_nhds hd),eventually_mem_nhdsWithin,hfl] with t hn ht ht1
    have hden : t-p<0 := sub_neg.mpr ht
    rw [slope_def_field] at hn
    have hp := (div_lt_iff_of_neg hden).mp hn
    rw [abs_lt]
    refine ⟨?_,ht1⟩
    linarith only [hp,hbase]
  · filter_upwards [hright.eventually (Iio_mem_nhds hd),eventually_mem_nhdsWithin] with t hn ht
    have hden : 0<t-p := sub_pos.mpr ht
    rw [slope_def_field] at hn
    have hp := (div_lt_iff₀ hden).mp hn
    linarith only [hp,hbase]

/-- A directly checkable signed derivative certificate implies that
the actual locally continued old cycle crosses multiplier minus one. -/
theorem local_flip_multiplier_crosses_down {R : ℝ×ℝ → ℝ} {p x : ℝ}
    (hR : ContDiff ℝ shapeSmoothOrder R)
    (hfix : R (p,x)=x) (hflip : planePartial X R (p,x) = -1)
    (hs : planePartial P (planePartial X R) (p,x) +
          planePartial P R (p,x)/2 * planePartial X (planePartial X R) (p,x) < 0) :
    ∃ u : ℝ→ℝ, u p=x ∧ ContinuousAt u p ∧ (∀ᶠ t in 𝓝 p, R (t,u t)=u t) ∧
      (∀ᶠ t in 𝓝[<] p, |planePartial X R (t,u t)|<1) ∧
      (∀ᶠ t in 𝓝[>] p, planePartial X R (t,u t)< -1) := by
  obtain ⟨u,hu,hNear,_,hdu,hd⟩ := local_flip_multiplier_criterion hR hfix hflip
  have h₀ : (fun t => planePartial X R (t,u t)) p = -1 := by
    change planePartial X R (p,u p)= -1
    rwa [hu]
  obtain ⟨hl,hr⟩ := negative_slope_flip_crossing hd h₀ hs
  exact ⟨u,hu,hdu.continuousAt,hNear,hl,hr⟩

/-- The actual return used for a stable-cycle seed in the physical
multiplier family. Its first coordinate is the physical multiplier. -/
def physicalCycleReturn (f : ℝ→ℝ) (k : ℕ) (z : ℝ×ℝ) : ℝ :=
  ((fun y => z.1*f y)^[k]) z.2

theorem physicalCycleReturn_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    (k : ℕ) : ContDiff ℝ shapeSmoothOrder (physicalCycleReturn f k) := by
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    change ContDiff ℝ shapeSmoothOrder (fun z : ℝ×ℝ => ((fun y => z.1*f y)^[k+1]) z.2)
    simpa only [physicalCycleReturn,Function.iterate_succ_apply',Function.comp_def] using
      contDiff_fst.mul (hf.comp ih)

/-- The implicit old cycle keeps its exact least period on a neighborhood.
A negative certified multiplier derivative makes it attracting on the
left and its multiplier drops below minus one on the right. -/
theorem physical_cycle_crosses_down {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f)
    {p x : ℝ} {k : ℕ} (hk : 0<k)
    (hPer : Function.minimalPeriod (fun y => p*f y) x=k)
    (hflip : planePartial X (physicalCycleReturn f k) (p,x)= -1)
    (hs : planePartial P (planePartial X (physicalCycleReturn f k)) (p,x) +
          planePartial P (physicalCycleReturn f k) (p,x)/2 *
            planePartial X (planePartial X (physicalCycleReturn f k)) (p,x)<0) :
    ∃ u : ℝ→ℝ, u p=x ∧
      (∀ᶠ t in 𝓝 p, Function.minimalPeriod (fun y => t*f y) (u t)=k) ∧
      (∀ᶠ t in 𝓝[<] p, |deriv ((fun y => t*f y)^[k]) (u t)|<1) ∧
      (∀ᶠ t in 𝓝[>] p, deriv ((fun y => t*f y)^[k]) (u t)< -1) := by
  have hfix : physicalCycleReturn f k (p,x)=x := by
    change Function.IsPeriodicPt (fun y => p*f y) k x
    rw [← hPer]
    exact Function.isPeriodicPt_minimalPeriod _ _
  let R := physicalCycleReturn f k
  have hR := physicalCycleReturn_smooth hf k
  obtain ⟨u,hu,hC,hNear,hl,hr⟩ := local_flip_multiplier_crosses_down hR hfix hflip hs
  have hShort (j : ℕ) (hj : j∈Finset.Ioo 0 k) : ∀ᶠ t in 𝓝 p,
      physicalCycleReturn f j (t,u t)-u t ≠ 0 := by
    obtain ⟨hj₀,hjk⟩ := Finset.mem_Ioo.mp hj
    have hne : physicalCycleReturn f j (p,u p)-u p≠0 := by
      rw [hu]
      intro he
      have hx : Function.IsPeriodicPt (fun y => p*f y) j x := sub_eq_zero.mp he
      have hp := hx.minimalPeriod_le hj₀
      omega
    have hc : ContinuousAt (fun t => physicalCycleReturn f j (t,u t)-u t) p :=
      (((physicalCycleReturn_smooth hf j).continuous.continuousAt).comp
        (continuousAt_id.prodMk hC)).sub hC
    exact hc.eventually_ne hne
  have hPeriod : ∀ᶠ t in 𝓝 p, Function.minimalPeriod (fun y => t*f y) (u t)=k := by
    filter_upwards [hNear,(Filter.eventually_all_finset _).2 hShort] with t ht hShort'
    have hp : Function.IsPeriodicPt (fun y => t*f y) k (u t) := ht
    have hle := hp.minimalPeriod_le hk
    have hp0 := hp.minimalPeriod_pos hk
    apply le_antisymm hle
    by_contra! hlt
    exact hShort' _ (Finset.mem_Ioo.mpr ⟨hp0,hlt⟩)
      (sub_eq_zero.mpr (Function.isPeriodicPt_minimalPeriod _ _))
  have hD (t z : ℝ) : deriv ((fun y => t*f y)^[k]) z=planePartial X R (t,z) := by
    simpa only [iteratedDeriv_one,Function.iterate_one] using
      spaceSlice_iteratedDeriv_eq_planePartial hR 1 t z
  refine ⟨u,hu,hPeriod,hl.mono (fun t ht => ?_), hr.mono (fun t ht => ?_)⟩
  · rw [hD]; exact ht
  · rw [hD]; exact ht

#print axioms local_flip_multiplier_criterion
#print axioms local_flip_multiplier_crosses_down
#print axioms physical_cycle_crosses_down
end
end FeigenbaumTangency
