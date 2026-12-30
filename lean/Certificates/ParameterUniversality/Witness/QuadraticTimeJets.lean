import Witness.OddQuadraticCoordinate
import Witness.CantorNormalFromMapNormal

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The two time derivatives of the quadratic coordinate,
allowing its spatial argument to move with time. -/
theorem AnalyticScalarTwoJet.oddQuadraticCoordinate
    {u v : ℝ → ℝ} {y d e : ℝ} (hu : AnalyticScalarTwoJet u 0 y d e)
    (hv : AnalyticAt ℝ v y) :
    AnalyticScalarTwoJet (fun t => oddQuadraticCoordinate v t (u t)) 0
      y (d+v y) (e+2*deriv v y*d+deriv v y*v y) := by
  have ht := AnalyticScalarTwoJet.id 0
  have hc := AnalyticScalarTwoJet.const 0 (1/2)
  have hV := hu.comp (AnalyticScalarTwoJet.canonical hv)
  have hV' := hu.comp (AnalyticScalarTwoJet.canonical hv.deriv)
  have hStep := (hu.add (ht.mul hV)).add ((ht.mul ht).mul (hc.mul (hV'.mul hV)))
  change AnalyticScalarTwoJet (fun t => u t+t*v (u t)+(t*t)*((1/2)*(deriv v (u t)*v (u t))))
    0 y (d+v y) (e+2*deriv v y*d+deriv v y*v y)
  convert hStep using 1 <;> ring

/-- Differentiate the exact translation relation twice.
For a moving initial point the mixed term contributes
twice its initial velocity times the derivative of the field. -/
theorem PositiveVelocityFlow.jet_of_moving_initial_point
    {w P : ℝ → ℝ} {lo hi : ℝ} {Φ : ℝ → ℝ → ℝ}
    (H : PositiveVelocityFlow w lo hi P Φ) {u : ℝ → ℝ}
    {y d e : ℝ} (hu : AnalyticScalarTwoJet u 0 y d e)
    (hy : y ∈ Icc lo hi) (hw : AnalyticAt ℝ w y) :
    AnalyticScalarTwoJet (fun t => Φ t (u t)) 0 y (d+w y) (e+deriv w y*(2*d+w y)) := by
  let z := fun t => Φ t (u t)
  have hz0 : z 0=y := (H.zero_time _).trans hu.value
  have hzA : AnalyticAt ℝ z 0 :=
    (H.analyticAt_time_zero hy hw).comp_of_eq'
      (analyticAt_id.prod hu.analytic) (by simp [hu.value])
  have hW : w y ≠ 0 := (inv_pos.mp ((H.primitive_deriv_on y hy) ▸ H.primitive_deriv_pos y)).ne'
  have hP : AnalyticScalarTwoJet P y (P y) (w y)⁻¹ (-deriv w y/(w y)^2) :=
    ⟨H.primitive_analyticAt hy hw,rfl,H.primitive_deriv_on y hy,
      H.primitive_second_deriv hy hw.differentiableAt⟩
  have hz : AnalyticScalarTwoJet z 0 y (deriv z 0) (deriv (deriv z) 0) := ⟨hzA,hz0,rfl,rfl⟩
  have hLP := hz.comp hP
  have hRP := (hu.comp hP).add (AnalyticScalarTwoJet.id 0)
  have hEq : (fun t => P (u t)+t) = (fun t => P (z t)) := funext fun t => (H.translates t (u t)).symm
  rw [hEq] at hRP
  obtain ⟨_,h1,h2⟩ := hLP.coefficients_eq hRP
  have hFirst : deriv z 0=d+w y := by
    apply mul_left_cancel₀ (inv_ne_zero hW)
    rw [h1]
    field_simp [hW]
  have hSecond : deriv (deriv z) 0=e+deriv w y*(2*d+w y) := by
    rw [hFirst] at h2
    apply mul_left_cancel₀ (inv_ne_zero hW)
    apply add_left_cancel (a:=(-deriv w y/(w y)^2)*(d+w y)^2)
    rw [h2]
    field_simp [hW]
    ring
  exact ⟨hzA,hz0,hFirst,hSecond⟩

/-- Differentiating the exact push identity on the old
interval, first on its interior and then at the endpoints. -/
theorem second_old_push_relation
    {F v b : ℝ → ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (hv : ContDiff ℝ shapeSmoothOrder v) (hb : ContDiff ℝ shapeSmoothOrder b)
    (hEq : EqOn (b ∘ F) (fun x => deriv F x*v x) (Icc (-1) 1)) :
    EqOn (fun x => deriv b (F x)*deriv F x)
      (fun x => deriv (deriv F) x*v x+deriv F x*deriv v x) (Icc (-1) 1) := by
  have hFd : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hvd : ContDiff ℝ shapeSmoothOrder (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hbd : ContDiff ℝ shapeSmoothOrder (deriv b) := (contDiff_infty_iff_deriv.mp hb).2
  have hInt : EqOn (fun x => deriv b (F x)*deriv F x)
      (fun x => deriv (deriv F) x*v x+deriv F x*deriv v x) (Ioo (-1) 1) := by
    intro x hx
    have hNear : (b ∘ F) =ᶠ[𝓝 x] (fun y => deriv F y*v y) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy => hEq (Ioo_subset_Icc_self hy)
    have hDb := HasDerivAt.comp (h:=F) x
      ((hb.differentiable (by simp [shapeSmoothOrder]) (F x)).hasDerivAt)
      ((hF.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt)
    have hDV := ((hFd.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt).mul
      ((hv.differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt)
    exact hDb.deriv.symm.trans (hNear.deriv_eq.trans hDV.deriv)
  have hL : Continuous (fun x => deriv b (F x)*deriv F x) :=
    (hbd.continuous.comp hF.continuous).mul hFd.continuous
  have hR : Continuous (fun x => deriv (deriv F) x*v x+deriv F x*deriv v x) :=
    (((contDiff_infty_iff_deriv.mp hFd).2.continuous).mul hv.continuous).add
      (hFd.continuous.mul hvd.continuous)
  have hCl := hInt.closure hL hR
  rwa [closure_Ioo (by norm_num : (-1:ℝ)<1).ne] at hCl

/-- The genuine first two derivatives of the map applied
to the quadratic odd coordinate are the pushed field
and its acceleration, on the entire old interval. -/
theorem old_map_after_odd_coordinate_jet
    {F v b : ℝ → ℝ} (hF : ContDiff ℝ shapeSmoothOrder F)
    (hv : ContDiff ℝ shapeSmoothOrder v) (hb : ContDiff ℝ shapeSmoothOrder b)
    (hEq : EqOn (b ∘ F) (fun x => deriv F x*v x) (Icc (-1) 1))
    {x : ℝ} (hx : x∈Icc (-1) 1) (hFA : AnalyticAt ℝ F x) (hvA : AnalyticAt ℝ v x) :
    AnalyticScalarTwoJet (fun t => F (oddQuadraticCoordinate v t x)) 0
      (F x) (b (F x)) (deriv b (F x)*b (F x)) := by
  have hV := (AnalyticScalarTwoJet.const 0 x).oddQuadraticCoordinate hvA
  have hFV := hV.comp (AnalyticScalarTwoJet.canonical hFA)
  have hFirst : b (F x)=deriv F x*v x := hEq hx
  have hDer : deriv b (F x)*deriv F x = deriv (deriv F) x*v x+deriv F x*deriv v x :=
    second_old_push_relation hF hv hb hEq hx
  have hAcc : deriv b (F x)*b (F x) =
      deriv (deriv F) x*(v x)^2+deriv F x*(deriv v x*v x) := by
    rw [hFirst,←mul_assoc,hDer]
    ring
  simpa only [zero_add,mul_zero,add_zero,←hFirst,←hAcc] using hFV

#print axioms PositiveVelocityFlow.jet_of_moving_initial_point
#print axioms second_old_push_relation
#print axioms old_map_after_odd_coordinate_jet

end
end FeigenbaumTangency
