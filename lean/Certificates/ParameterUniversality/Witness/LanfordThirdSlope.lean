import Witness.LanfordHigherSeries
import Witness.LanfordBranchAssembly

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

namespace HigherSeries

def coord (x : ℝ) := (x^2-1)/(5/2)
private theorem coord_d (x : ℝ) : HasDerivAt coord ((4/5)*x) x := by
  convert (((hasDerivAt_id x).pow 2).sub_const 1).div_const (5/2) using 1
  simp; ring

private theorem nearby {x : ℝ} (hx : |coord x|<1) : ∀ᶠ y in 𝓝 x, |coord y|<1 :=
  (coord_d x).continuousAt.abs.tendsto.eventually (gt_mem_nhds hx)

variable {u x : ℝ} {ν : ℕ→ℝ}

theorem raw_second (hν : Summable (fun n => |ν n|)) (hx : |coord x|<1) :
    let S := lanfordSeries u ν
    let z := coord x
    deriv (deriv (lanfordRawMap u ν)) x=
      -(2*S z+4*x^2*deriv S z+(16/25)*x^4*deriv (deriv S) z) := by
  intro S z
  have hA : AnalyticAt ℝ S z := lanfordSeries_analyticAt hν hx
  have he : deriv (lanfordRawMap u ν) =ᶠ[𝓝 x] fun y =>
      -(2*y*S (coord y)+y^2*((4/5)*y)*deriv S (coord y)) :=
    (nearby hx).mono (fun y hy => (lanfordRawMap_hasDerivAt hν hy).deriv)
  have h0 := hA.differentiableAt.hasDerivAt.comp x (coord_d x)
  have h1 := hA.deriv.differentiableAt.hasDerivAt.comp x (coord_d x)
  have hi := hasDerivAt_id x
  have hd := ((((hi.const_mul 2).mul h0).add
      (((hi.pow 2).mul (hi.const_mul (4/5))).mul h1))).neg
  refine he.deriv_eq.trans (hd.deriv.trans ?_)
  simp [z]
  ring

theorem raw_third (hν : Summable (fun n => |ν n|)) (hx : |coord x|<1) :
    let S := lanfordSeries u ν
    let z := coord x
    deriv (deriv (deriv (lanfordRawMap u ν))) x=
      -((48/5)*x*deriv S z+(144/25)*x^3*deriv (deriv S) z+
        (64/125)*x^5*deriv (deriv (deriv S)) z) := by
  intro S z
  have hA : AnalyticAt ℝ S z := lanfordSeries_analyticAt hν hx
  have he : deriv (deriv (lanfordRawMap u ν)) =ᶠ[𝓝 x] fun y =>
      -(2*S (coord y)+4*y^2*deriv S (coord y)+(16/25)*y^4*deriv (deriv S) (coord y)) :=
    (nearby hx).mono (fun y hy => raw_second hν hy)
  have h0 := hA.differentiableAt.hasDerivAt.comp x (coord_d x)
  have h1 := hA.deriv.differentiableAt.hasDerivAt.comp x (coord_d x)
  have h2 := hA.deriv.deriv.differentiableAt.hasDerivAt.comp x (coord_d x)
  have hi := hasDerivAt_id x
  have hd := (((h0.const_mul 2).add (((hi.pow 2).const_mul 4).mul h1)).add
    (((hi.pow 4).const_mul (16/25)).mul h2)).neg
  refine he.deriv_eq.trans (hd.deriv.trans ?_)
  simp [z]
  ring

end HigherSeries

open HigherSeries in
theorem LanfordCoefficientEnclosure.raw_third_lower {u : ℝ} {ν : ℕ→ℝ}
    (H : LanfordCoefficientEnclosure u ν) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (1212:ℝ)/625*x ≤ deriv (deriv (deriv (lanfordRawMap u ν))) x := by
  have hx2 : x^2≤1 := pow_le_one₀ hx.1 hx.2
  have hz : |coord x|≤(2:ℝ)/5 := by
    unfold coord
    rw [abs_le]
    constructor <;> linarith only [hx2,sq_nonneg x]
  have hs := H.series_derivative_negative hz
  obtain ⟨hs2,hs3⟩ := H.higher_series_bounds hz
  have h1 := mul_le_mul_of_nonneg_left hs hx.1
  have h2 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1 3) (hs2.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hs3).2 (pow_nonneg hx.1 5)
  have h5 : x^5≤x := pow_le_of_le_one hx.1 hx.2 (by decide)
  rw [raw_third H.coarse.2.2.1 (hz.trans_lt (by norm_num))]
  linarith only [h1,h2,h3,h5]

theorem LanfordBranchSetup.third_lower {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (H : LanfordCoefficientEnclosure u ν)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (1212:ℝ)/625*x ≤ deriv (deriv (deriv F)) x := by
  rw [(B.agrees_near_old x ⟨(by norm_num : (-1:ℝ)≤0).trans hx.1,hx.2⟩).deriv.deriv.deriv_eq]
  exact H.raw_third_lower hx

#print axioms HigherSeries.raw_third
#print axioms LanfordCoefficientEnclosure.raw_third_lower
#print axioms LanfordBranchSetup.third_lower
end
end FeigenbaumTangency
