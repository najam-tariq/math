import NT.RandomGraphs.Analyticity.Implicit

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev Row := (ℝ × ℝ) →L[ℝ] ℝ

def row (a b : ℝ) : Row :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem row_apply (a b : ℝ) (v : ℝ × ℝ) :
    row a b v = a*v.1+b*v.2 := by simp [row,smul_eq_mul]

def rc (b : ℝ) (p : ℝ × ℝ) : ℝ := (leafRoot b p + b*p.2) / slope b p
def ru (b : ℝ) (p : ℝ × ℝ) : ℝ := p.1*b / slope b p

theorem leaf_hasFDerivAt {b : ℝ} (hb : 0<b) (hb' : b≤1/256)
    {p : ℝ × ℝ} (hp : p∈domain) :
    HasFDerivAt (leafRoot b) (row (rc b p) (ru b p)) p := by
  obtain ⟨hr,_⟩ := leaf_spec hb hb' hp
  have hr1 : leafRoot b p<1 := hr.2.trans (by norm_num)
  have hd : (slope b p) ≠ 0 := (leaf_slope hb hb' hp).1.ne'
  let R : Row := fderiv ℝ (leafRoot b) p
  have hR : HasFDerivAt (leafRoot b) R p :=
    ((leafRoot_smooth hb hb' hp (n := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hu : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  let D : Row :=
    hazard₁ (leafRoot b p) • R -
      (p.1 • R + leafRoot b p • ContinuousLinearMap.fst ℝ ℝ ℝ) -
      ((p.1*b) • ContinuousLinearMap.snd ℝ ℝ ℝ + (p.2*b) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let F (q : ℝ × ℝ) := leafGap b (q,leafRoot b q)
  have hF : HasFDerivAt F D p := by
    have h := (((hazard_deriv hr1).comp_hasFDerivAt p hR).sub (hc.mul hR)).sub
      ((hc.mul_const b).mul hu)
    simpa only [F,leafGap,D,Function.comp_apply,Pi.sub_apply,Pi.mul_apply,smul_smul,
      mul_comm p.2 b] using h
  have hzero : F =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [domain_open.mem_nhds hp] with q hq
    exact (leaf_spec hb hb' hq).2
  have hD : D = 0 := hF.unique (hasFDerivAt_zero_of_eventually_const 0 hzero)
  have hRow : R = row (rc b p) (ru b p) := by
    apply ContinuousLinearMap.ext
    intro v
    have he := congrArg (fun L : Row => L v) hD
    simp only [D,ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
      smul_eq_mul] at he
    change hazard₁ (leafRoot b p) * R v - (p.1 * R v + leafRoot b p * v.1) -
      (p.1*b*v.2+p.2*b*v.1)=0 at he
    simp only [row_apply,rc,ru]
    field_simp [hd]
    unfold slope
    nlinarith only [he]
  rwa [hRow] at hR

#print axioms leaf_hasFDerivAt
end
end BJR
