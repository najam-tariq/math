import NT.DynamicalSystems.InformationDimension.GenericParameters
import NT.DynamicalSystems.InformationDimension.AnnularComparison

open Set Filter Real
open scoped Topology

namespace FOY
noncomputable section
namespace Params

def reverseBranches (P : Params) : Params where
  p := 1-P.p
  a₀ := P.a₁
  a₁ := P.a₀
  p_pos := sub_pos.mpr P.p_lt_one
  p_lt_one := by linarith only [P.p_pos]
  a₀_pos := P.a₁_pos
  a₁_pos := P.a₀_pos

@[simp] theorem reverse_d (P : Params) : P.reverseBranches.d = -P.d := by
  simp only [reverseBranches,d]
  ring

@[simp] theorem reverse_v (P : Params) : P.reverseBranches.v = P.v := by
  simp only [reverseBranches,v]
  ring

@[simp] theorem reverse_a (P : Params) : P.reverseBranches.A = P.A := by
  change P.reverseBranches.a P.reverseBranches.p = P.a P.p
  rw [a_mix,a_mix]
  simp only [reverseBranches]
  ring

@[simp] theorem reverse_b₀ (P : Params) : P.reverseBranches.b₀ = P.b₁ := by
  unfold b₀ b₁ reverseBranches
  congr 2
  ring

@[simp] theorem reverse_b₁ (P : Params) : P.reverseBranches.b₁ = P.b₀ := rfl

@[simp] theorem reverse_e (P : Params) : P.reverseBranches.e = -P.e := by
  rw [e,reverse_b₁,reverse_b₀,e]
  ring

@[simp] theorem reverse_b (P : Params) : P.reverseBranches.B = P.B := by
  change P.reverseBranches.b P.reverseBranches.p = P.b P.p
  simp only [b,reverse_b₀,reverse_e]
  change P.b₁ + -P.e*(1-P.p) = P.b₀+P.e*P.p
  unfold e
  ring

@[simp] theorem reverse_h (P : Params) : P.reverseBranches.h = P.h := by
  unfold h
  rw [reverse_b,reverse_a]

@[simp] theorem reverse_K (P : Params) : P.reverseBranches.K = -P.K := by
  simp only [K,reverse_e,reverse_h,reverse_d]
  ring

@[simp] theorem reverse_cubic (P : Params) : P.reverseBranches.cubic = -P.cubic := by
  unfold cubic
  rw [reverse_v,reverse_a,reverse_d]
  change (2*(1-P.p)-1)/(6*P.v^2*P.A)+ -P.d/(2*P.v*P.A^2) = _
  ring

end Params

namespace Strips

def reverseBranches (B : Strips) : Strips where
  param := B.param.reverseBranches
  offset := fun b => B.offset (!b)
  gap := B.gap
  gap_pos := B.gap_pos
  lower := fun i => B.lower (!i)
  upper i := by
    cases i
    · exact B.upper true
    · exact B.upper false
  separated := B.separated.symm

theorem comparison_constant_exists (B : Strips) : ∃ C : ℝ, 1≤C ∧ sqrt 2 ≤ B.gap*C := by
  refine ⟨1+sqrt 2/B.gap, by linarith only [div_nonneg (sqrt_nonneg 2) B.gap_pos.le],?_⟩
  rw [mul_add,mul_one,show B.gap*(sqrt 2/B.gap)=sqrt 2 by field_simp [B.gap_pos.ne']]
  linarith only [B.gap_pos]

end Strips

/-- The exact separated strips in the geometric coordinates. -/
def geometricStrips (x : BakerSpace) (hx : x ∈ bakerDomain) : Strips := by
  let P := costsOf x hx
  have h₀ : exp (-P.a₀) = width₀ x := by
    change exp (-(-log (width₀ x))) = _
    rw [neg_neg,exp_log hx.1.2.1.1]
  have h₁ : exp (-P.a₁) = width₁ x := by
    change exp (-(-log (width₁ x))) = _
    rw [neg_neg,exp_log hx.1.2.2.1]
  let g := if offset₀ x+width₀ x<offset₁ x then
    (offset₁ x-(offset₀ x+width₀ x))/2 else (offset₀ x-(offset₁ x+width₁ x))/2
  have hs : offset₀ x+width₀ x<offset₁ x ∨ offset₁ x+width₁ x<offset₀ x := hx.2.2.2
  have hg : 0<g := by
    by_cases h : offset₀ x+width₀ x<offset₁ x
    · simp only [g,if_pos h]
      linarith only [h]
    · have hh := hs.resolve_left h
      simp only [g,if_neg h]
      linarith only [hh]
  refine {
    param := P
    offset := fun i => cond i (offset₁ x) (offset₀ x)
    gap := g
    gap_pos := hg
    lower := ?_
    upper := ?_
    separated := ?_ }
  · intro i
    cases i
    · exact (show 0<offset₀ x from hx.2.1.1).le
    · exact (show 0<offset₁ x from hx.2.2.1.1).le
  · intro i
    cases i
    · change offset₀ x+exp (-P.a₀) ≤ 1
      rw [h₀]
      exact (show offset₀ x+width₀ x<1 from hx.2.1.2).le
    · change offset₁ x+exp (-P.a₁) ≤ 1
      rw [h₁]
      exact (show offset₁ x+width₁ x<1 from hx.2.2.1.2).le
  · change offset₀ x+exp (-P.a₀)+g≤offset₁ x ∨ offset₁ x+exp (-P.a₁)+g≤offset₀ x
    rw [h₀,h₁]
    by_cases h : offset₀ x+width₀ x<offset₁ x
    · left
      simp only [g,if_pos h]
      linarith only [h]
    · right
      have hh := hs.resolve_left h
      simp only [g,if_neg h]
      linarith only [hh]

def orderedGeometricStrips (x : BakerSpace) (hx : x ∈ bakerDomain) : Strips :=
  let B := geometricStrips x hx
  if 0≤B.param.d then B else B.reverseBranches

theorem orderedGeometricStrips_nondegenerate {x : BakerSpace} (hx : x ∈ goodBakerParams) :
    let B := orderedGeometricStrips x hx.1
    0≤B.param.d ∧ B.param.K≠0 ∧ B.param.cubic≠0 := by
  have h := goodBakerParams_nondegenerate hx
  let G := geometricStrips x hx.1
  have hk : G.param.K ≠ 0 := h.2.1
  have hΓ : G.param.cubic ≠ 0 := h.2.2
  change let B := if 0≤G.param.d then G else G.reverseBranches
    0≤B.param.d ∧ B.param.K≠0 ∧ B.param.cubic≠0
  dsimp only
  by_cases hd : 0≤G.param.d
  · rw [if_pos hd]
    exact ⟨hd,hk,hΓ⟩
  · rw [if_neg hd]
    change 0≤G.param.reverseBranches.d ∧ G.param.reverseBranches.K≠0 ∧
      G.param.reverseBranches.cubic≠0
    rw [Params.reverse_d,Params.reverse_K,Params.reverse_cubic]
    exact ⟨neg_nonneg.mpr (le_of_lt (lt_of_not_ge hd)),neg_ne_zero.mpr hk,neg_ne_zero.mpr hΓ⟩

theorem geometric_gaussian_window {x : BakerSpace} (hx : x ∈ goodBakerParams) :
    let B := orderedGeometricStrips x hx.1
    ∃ C L c : ℝ, 1≤C ∧ 0<L ∧ 0<c ∧ ∀ η>0, ∀ᶠ r in atTop,
      (∀ y∈Icc (B.rareLower C r) (B.rareUpper C L r),
        (y - B.lawMean (comparisonEps C r))^2 / B.lawVariance (comparisonEps C r) ≤
          η*log (1/comparisonEps C r)) ∧
      exp (c*r) ≤ (B.informationLaw (comparisonEps C r)
        (Icc (B.rareLower C r) (B.rareUpper C L r))).toReal /
        normalMass (B.lawMean (comparisonEps C r)) (B.lawVariance (comparisonEps C r))
          (B.rareLower C r) (B.rareUpper C L r) := by
  let B := orderedGeometricStrips x hx.1
  have h := orderedGeometricStrips_nondegenerate hx
  obtain ⟨C,hC,hGap⟩ := B.comparison_constant_exists
  obtain ⟨L,c,hL,hc,h⟩ := B.annular_grid_failure_inside_window hC hGap h.1 h.2.1 h.2.2
  exact ⟨C,L,c,hC,hL,hc,h⟩

#print axioms geometric_gaussian_window

end
end FOY
