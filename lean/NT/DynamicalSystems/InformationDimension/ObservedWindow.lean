import NT.DynamicalSystems.InformationDimension.Rounding
import NT.DynamicalSystems.InformationDimension.WordMass
import NT.DynamicalSystems.InformationDimension.GaussianComparison

open Set Filter Asymptotics MeasureTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section

open Real

theorem rounded_cost_bounds (P : Params) :
    ∀ᶠ r in atTop, 0 < mCount P r ∧ mCount P r < kCount P r ∧
      r^4 ≤ (kCount P r:ℝ)*P.a (roundedQ P r) ∧
      (kCount P r:ℝ)*P.a (roundedQ P r) < r^4+P.a₀ := by
  filter_upwards [rounded_count_order P] with r h
  have hm := Int.toNat_of_nonneg h.1.le
  have hk := Int.toNat_of_nonneg (h.1.trans h.2).le
  have he₁ : 0 < mCount P r := by
    unfold mCount
    exact_mod_cast (show (0:ℤ) < ((mInt P r).toNat:ℤ) from hm.symm ▸ h.1)
  have he₂ : mCount P r < kCount P r := by
    unfold mCount kCount
    exact_mod_cast (show ((mInt P r).toNat:ℤ) < ((kInt P r).toNat:ℤ) from hm.symm ▸ hk.symm ▸ h.2)
  have hkp : (kCount P r:ℝ)≠0 := by exact_mod_cast (he₁.trans he₂).ne'
  have heM : ((mCount P r):ℝ)=(mInt P r:ℝ) := by
    unfold mCount
    rw [← Int.cast_natCast,hm]
  have heK : ((kCount P r):ℝ)=(kInt P r:ℝ) := by
    unfold kCount
    rw [← Int.cast_natCast,hk]
  have he : (kCount P r:ℝ)*P.a (roundedQ P r) =
      (kInt P r:ℝ)*P.a₀+P.d*mInt P r := by
    unfold Params.a roundedQ
    rw [mul_add,show (kCount P r:ℝ)*(P.d*((mCount P r:ℝ)/kCount P r)) =
        P.d*((mCount P r:ℝ)/kCount P r*(kCount P r:ℝ)) by ring]
    rw [div_mul_cancel₀ _ hkp,heK,heM]
  exact ⟨he₁,he₂,he.symm ▸ (int_time_bounds P r).1,he.symm ▸ (int_time_bounds P r).2⟩

/-- Inputs to the last probability comparison. The moments here are
those of the actual observed law. The separate geometric and
probabilistic work must connect them, and the rare-bin mass premise,
to the fixed Euclidean grid of the baker measure. -/
structure Observed (P : Params) where
  law : ℝ → Measure ℝ
  probability : ∀ r, IsProbabilityMeasure (law r)
  location : ℝ → ℝ
  loErr : ℝ
  hiErr : ℝ
  loErr_nonneg : 0 ≤ loErr
  hiErr_pos : 0 < hiErr
  meanErr : ℝ
  varErr : ℝ
  meanErr_nonneg : 0 ≤ meanErr
  varErr_nonneg : 0 ≤ varErr
  mean_bound : ∀ᶠ r in atTop,
    |(∫ x, x ∂law r)-(location r+P.h*r^4)| ≤ meanErr
  var_bound : ∀ᶠ r in atTop,
    |(∫ x, (x-(∫ y, y ∂law r))^2 ∂law r)-P.varianceRate*r^4| ≤ varErr*r^2
  bin_lower : ∀ᶠ r in atTop,
    binomialMass P.p (kCount P r) (mCount P r)/2 ≤
      (law r (Icc (location r+(kCount P r:ℝ)*P.b (roundedQ P r)-loErr)
        (location r+(kCount P r:ℝ)*P.b (roundedQ P r)+hiErr))).toReal

namespace Observed

variable {P : Params} (M : Observed P)

def mean (r : ℝ) := ∫ x, x ∂M.law r
def var (r : ℝ) := ∫ x, (x-M.mean r)^2 ∂M.law r
def center (r : ℝ) := M.location r+(kCount P r:ℝ)*P.b (roundedQ P r)
def lower (r : ℝ) := M.center r-M.loErr
def upper (r : ℝ) := M.center r+M.hiErr
def bin (r : ℝ) := Icc (M.lower r) (M.upper r)
def mass (r : ℝ) := (M.law r (M.bin r)).toReal

theorem mean_displacement (hd : 0 ≤ P.d) :
    ∃ H L : ℝ, 0≤H ∧ 0≤L ∧ ∀ᶠ r in atTop,
      |r^4*(P.drift (roundedQ P r)-P.h)| ≤ L*r^3 ∧
      ∀ y∈M.bin r, |y-M.mean r-r^4*(P.drift (roundedQ P r)-P.h)|≤H := by
  let C := |P.h|+1
  let H := M.meanErr+P.a₀*C+M.loErr+M.hiErr
  let L := (2*|P.K|)/P.a₀
  have hQL := (roundedQ_punctured P hd).mono_right nhdsWithin_le_nhds
  have hQ : ∀ᶠ r in atTop, roundedQ P r∈Ioo (0:ℝ) 1 :=
    hQL (Ioo_mem_nhds P.p_pos P.p_lt_one)
  have hG : ContinuousAt P.drift P.p := by
    unfold Params.drift
    apply ContinuousAt.div
    · unfold Params.b; fun_prop
    · unfold Params.a; fun_prop
    · exact P.A_pos.ne'
  have hD : ∀ᶠ r in atTop, |P.drift (roundedQ P r)-P.h|<1 :=
    (((hG.tendsto.comp hQL).sub_const P.h).abs.eventually_lt_const
      (by simp [Params.drift,Params.h]))
  have hScaled : ∀ᶠ r in atTop, |r*(roundedQ P r-P.p)|<2 :=
    ((roundedQ_scaled P hd).abs.eventually_lt_const (by rw [side_abs]; norm_num))
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨H,L,by dsimp [H]; positivity [M.meanErr_nonneg,M.loErr_nonneg,M.hiErr_pos,P.a₀_pos],
    by dsimp [L]; positivity [P.a₀_pos],?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hQ,hD,hScaled,rounded_cost_bounds P,M.mean_bound] with r hr hq hD hScaled hStop hMean
  let q := roundedQ P r
  have ha : P.a₀≤P.a q := by unfold Params.a; linarith only [mul_nonneg hd hq.1.le]
  have ha' : 0<P.a q := P.a₀_pos.trans_le ha
  have hshift : |P.drift q-P.h| = |P.K| * |q-P.p|/P.a q := by
    have h := P.drift_shift (q-P.p) (by rw [← a_sub]; exact ha'.ne')
    rw [show P.p+(q-P.p)=q by ring,← a_sub] at h
    rw [h,abs_div,abs_mul,abs_of_pos ha']
  have hbound : |q-P.p|≤2/r := by
    rw [abs_mul,abs_of_pos hr] at hScaled
    exact (le_div_iff₀ hr).mpr (by linarith only [hScaled])
  have he : |P.drift q-P.h|≤L/r := by
    rw [hshift]
    calc
      _ ≤ (|P.K| * (2/r))/P.a q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)) ha'.le
      _ ≤ (|P.K| * (2/r))/P.a₀ := div_le_div_of_nonneg_left (by positivity) P.a₀_pos ha
      _ = _ := by dsimp [L]; ring
  constructor
  · rw [abs_mul,abs_of_nonneg (by positivity : 0≤r^4)]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp [hr.ne'])
  · intro y hy
    have hY : |y-M.center r|≤ M.loErr+M.hiErr :=
      abs_le.mpr ⟨by have h := hy.1; unfold lower at h; linarith [M.hiErr_pos],
        by have h := hy.2; unfold upper at h; linarith [M.loErr_nonneg]⟩
    have hgc : |P.drift q|≤C := by
      have h := abs_add_le (P.drift q-P.h) P.h
      rw [sub_add_cancel] at h
      linarith only [h,hD]
    have hkerr : |(kCount P r:ℝ)*P.b q-r^4*P.drift q|≤P.a₀*C := by
      have hId : (kCount P r:ℝ)*P.b q-r^4*P.drift q =
          ((kCount P r:ℝ)*P.a q-r^4)*P.drift q := by
        unfold Params.drift
        field_simp [ha'.ne']
      have hcost : 0≤(kCount P r:ℝ)*P.a q-r^4 := sub_nonneg.mpr hStop.2.2.1
      rw [hId,abs_mul,abs_of_nonneg hcost]
      exact mul_le_mul (by linarith only [hStop.2.2.2]) hgc (abs_nonneg _) P.a₀_pos.le
    have hM : |M.mean r-(M.location r+P.h*r^4)|≤M.meanErr := hMean
    have hId : y-M.mean r-r^4*(P.drift q-P.h) =
        (y-M.center r)+((kCount P r:ℝ)*P.b q-r^4*P.drift q)-
          (M.mean r-(M.location r+P.h*r^4)) := by unfold center; dsimp [q]; ring
    rw [hId]
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans (by
      dsimp [H]
      linarith only [hY,hkerr,hM])

theorem gauss_window_controls (hd : 0≤P.d) (hK : P.K≠0) :
    ∃ C W : ℝ, ∀ᶠ r in atTop,
      1≤M.var r ∧ ∀ y∈M.bin r,
        (y-M.mean r)^2/(2*M.var r) ≥ r^4*((P.drift (roundedQ P r)-P.h)^2/(2*P.varianceRate))-C ∧
        (y-M.mean r)^2/M.var r≤W*r^2 := by
  obtain ⟨H,L,hH,hL,hDisp⟩ := M.mean_displacement hd
  let v := P.varianceRate
  have hv : 0<v := P.varianceRate_pos hK
  let C := H*(H+2*L)/v+L^2*M.varErr/v^2
  let W := 2*(H+L)^2/v
  refine ⟨C,W,?_⟩
  filter_upwards [hDisp,M.var_bound,eventually_ge_atTop (max 1 (max (2*M.varErr/v) (2/v)))]
    with r hDisp hVar hr
  have hr₁ : 1≤r := le_max_left _ _ |>.trans hr
  have hr₀ : 0<r := by linarith
  have hR₂ : r≤r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) hr₀.le]
  have hR₄ : r≤r^4 := by
    calc
      _ ≤ r^2 := hR₂
      _ ≤ r^4 := by
        rw [show r^4=(r^2)^2 by ring,pow_two (r^2)]
        exact le_mul_of_one_le_left (sq_nonneg r) (one_le_pow₀ hr₁)
  change |M.var r-v*r^4|≤M.varErr*r^2 at hVar
  have hV₁ := (div_le_iff₀ hv).mp ((le_max_left (2*M.varErr/v) (2/v)).trans ((le_max_right _ _).trans hr))
  have hV₂ := mul_le_mul_of_nonneg_right hR₂ hv.le
  have hV₃ : M.varErr*r^2≤v*r^4/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (hV₁.trans hV₂) (sq_nonneg r)]
  have hlower : v*r^4/2≤M.var r := by linarith only [(abs_le.mp hVar).1,hV₃]
  have hv1 : 1≤M.var r := by
    have hh := (div_le_iff₀ hv).mp ((le_max_right (2*M.varErr/v) (2/v)).trans ((le_max_right _ _).trans hr))
    linarith only [hh,mul_le_mul_of_nonneg_left hR₄ hv.le,hlower]
  refine ⟨hv1,fun y hy => ?_⟩
  let w := r^4*(P.drift (roundedQ P r)-P.h)
  have h1 := exponent_error hv hr₁ hH hL M.varErr_nonneg (hDisp.2 y hy) hDisp.1 hVar hlower
  have hw : w^2/(2*(v*r^4)) =
      r^4*((P.drift (roundedQ P r)-P.h)^2/(2*v)) := by
    dsimp [w]
    field_simp [hv.ne',hr₀.ne']
  change |(y-M.mean r)^2/(2*M.var r)-w^2/(2*(v*r^4))|≤C at h1
  rw [hw] at h1
  exact ⟨by linarith only [(abs_le.mp h1).1],
    window_square_bound hv hr₁ hH hL (hDisp.2 y hy) hDisp.1 hlower⟩

end Observed

#print axioms rounded_cost_bounds
#print axioms Observed.gauss_window_controls

end
end FOY
