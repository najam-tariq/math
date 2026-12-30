import Witness.NormalizedStableLevel
import Witness.LanfordWeightedReturnBlocks

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Real normalization of the doubled first return. -/
def normalizedRealReturn (F : ℝ→ℝ) (x : ℝ) : ℝ :=
  F (F (F 1*x))/F 1

/-- The real linearized return at the fixed base map. The
term involving h(1) differentiates both spatial rescalings. -/
def normalizedRealReturnTangent (F : ℝ→ℝ) : (ℝ→ℝ) →ₗ[ℝ] (ℝ→ℝ) where
  toFun h := fun x =>
    let U := F 1*x
    let V := F U
    (h V+deriv F V*h U+h 1*(deriv F V*deriv F U*x-normalizedRealReturn F x))/F 1
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem normalizedRealReturnTangent_apply (F h : ℝ→ℝ) (x : ℝ) :
    normalizedRealReturnTangent F h x=
      let U := F 1*x
      let V := F U
      (h V+deriv F V*h U+h 1*(deriv F V*deriv F U*x-normalizedRealReturn F x))/F 1 := rfl

private theorem affine_map_on_moving_input_hasDerivAt
    {F h Y : ℝ→ℝ} {y d : ℝ} (hY : HasDerivAt Y d 0) (hy : Y 0=y)
    (hF : DifferentiableAt ℝ F y) (hh : DifferentiableAt ℝ h y) :
    HasDerivAt (fun t => F (Y t)+t*h (Y t)) (deriv F y*d+h y) 0 := by
  have hFY : HasDerivAt (fun t => F (Y t)) (deriv F y*d) 0 :=
    HasDerivAt.comp_of_eq 0 hF.hasDerivAt hY hy.symm
  have hhY : HasDerivAt (fun t => h (Y t)) (deriv h y*d) 0 :=
    HasDerivAt.comp_of_eq 0 hh.hasDerivAt hY hy.symm
  have H := hFY.add ((hasDerivAt_id (0:ℝ)).mul hhY)
  simpa only [id_eq,hy,one_mul,zero_mul,add_zero] using H

/-- Actual directional derivative of the real return with only
local differentiability at its two evaluation points. -/
theorem normalizedRealReturn_affine_hasDerivAt {F h : ℝ→ℝ} {x : ℝ}
    (hs : F 1≠0) (hF₁ : DifferentiableAt ℝ F (F 1*x))
    (hF₂ : DifferentiableAt ℝ F (F (F 1*x)))
    (hh₁ : DifferentiableAt ℝ h (F 1*x))
    (hh₂ : DifferentiableAt ℝ h (F (F 1*x))) :
    HasDerivAt (fun t => normalizedRealReturn (fun y => F y+t*h y) x)
      (normalizedRealReturnTangent F h x) 0 := by
  let s := fun t : ℝ => F 1+t*h 1
  let U := fun t : ℝ => s t*x
  let V := fun t : ℝ => F (U t)+t*h (U t)
  have hS : HasDerivAt s (h 1) 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (h 1)).const_add (F 1)
  have hs₀ : s 0=F 1 := by simp [s]
  have hU : HasDerivAt U (h 1*x) 0 := hS.mul_const _
  have hu : U 0=F 1*x := by simp [U,hs₀]
  have hv : V 0=F (F 1*x) := by simp [V,hu]
  have hV : HasDerivAt V (deriv F (F 1*x)*(h 1*x)+h (F 1*x)) 0 :=
    affine_map_on_moving_input_hasDerivAt hU hu hF₁ hh₁
  have hC := affine_map_on_moving_input_hasDerivAt hV hv hF₂ hh₂
  have hs0 : s 0≠0 := hs₀ ▸ hs
  have hD := hC.div hS hs0
  convert hD using 1
  simp only [normalizedRealReturnTangent_apply,normalizedRealReturn,hs₀,hv,zero_mul,add_zero]
  field_simp
  ring

theorem normalizedRealReturnTangent_smooth {F h : ℝ→ℝ}
    (hF : ContDiff ℝ shapeSmoothOrder F) (hh : ContDiff ℝ shapeSmoothOrder h) :
    ContDiff ℝ shapeSmoothOrder (normalizedRealReturnTangent F h) := by
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV := hF.comp hU
  have hd : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) := (hF.comp hV).div_const _
  change ContDiff ℝ shapeSmoothOrder (fun x =>
    (h (V x)+deriv F (V x)*h (U x)+h 1*(deriv F (V x)*deriv F (U x)*x-normalizedRealReturn F x))/F 1)
  exact (((hh.comp hV).add ((hd.comp hV).mul (hh.comp hU))).add
    (contDiff_const.mul ((((hd.comp hV).mul (hd.comp hU)).mul contDiff_id).sub hR))).div_const _

theorem normalizedRealReturnTangent_even {F h : ℝ→ℝ}
    (hF : Function.Even F) (hh : Function.Even h) :
    Function.Even (normalizedRealReturnTangent F h) := by
  intro x
  have hU : F 1*(-x)=-(F 1*x) := by ring
  rw [normalizedRealReturnTangent_apply,normalizedRealReturnTangent_apply]
  dsimp only
  rw [hU,hF,hh,even_derivative_odd hF]
  unfold normalizedRealReturn
  rw [hU,hF]
  ring

/-- Arbitrary coefficient maps in the checked domain, not
only the fixed point, intertwine the two return operators
on the old real interval. -/
theorem lanfordWienerReturn_real_intertwines {H : WienerCoeffs} (D : LanfordWienerDomain H)
    {x : ℝ} (hx : |x|≤1) :
    lanfordWienerRealMap (lanfordWienerReturn H) x =
      normalizedRealReturn (lanfordWienerRealMap H) x := by
  let z := (x^2-1)/(5/2)
  let a := lanfordWienerScale H
  have hsq : x^2≤1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs,one_pow] using hh
  have hz : |z|≤1 := by dsimp [z]; rw [abs_le]; constructor <;> linarith only [sq_nonneg x,hsq]
  have ha : a≠0 := by have hh := D.scale_interval.1; change a≥(399:ℝ)/1000 at hh; linarith only [hh]
  have h1 : lanfordWienerRealMap H 1= -a := by
    simp [a,lanfordWienerRealMap,lanfordWienerSquaredEval,lanfordWienerScale,wienerEval_zero_arg]
  have hh := lanfordWienerDivide_eval hz (lanfordWienerNumerator_root D)
  change wienerEval z (lanfordWienerNumerator H)=(1+(5/2)*z)*wienerEval z (lanfordWienerReturn H) at hh
  rw [lanfordWienerNumerator_eval D hz,show 1+(5/2)*z=x^2 by dsimp [z]; ring] at hh
  have hfx : a^2*x^2=(-a*x)^2 := by ring
  change 1+lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H (a^2*x^2))^2)/a=
    x^2*wienerEval z (lanfordWienerReturn H) at hh
  rw [hfx] at hh
  unfold normalizedRealReturn
  rw [h1]
  change 1-x^2*wienerEval z (lanfordWienerReturn H)=
    lanfordWienerSquaredEval H ((lanfordWienerSquaredEval H ((-a*x)^2))^2)/(-a)
  rw [div_neg]
  linarith only [hh]

theorem normalizedRealReturnTangent_local {F h k : ℝ→ℝ} {I : Set ℝ}
    (h1 : (1:ℝ)∈I) (hu : MapsTo (fun x => F 1*x) I I)
    (hv : MapsTo (fun x => F (F 1*x)) I I) (hEq : EqOn h k I) :
    EqOn (normalizedRealReturnTangent F h) (normalizedRealReturnTangent F k) I := by
  intro x hx
  rw [normalizedRealReturnTangent_apply,normalizedRealReturnTangent_apply]
  dsimp only
  rw [hEq h1,hEq (hu hx),hEq (hv hx)]

theorem normalizedRealReturnTangent_at_zero {F h : ℝ→ℝ}
    (hs : F 1≠0) (hF : F 0=1) (hh : h 0=0) :
    normalizedRealReturnTangent F h 0=0 := by
  simp only [normalizedRealReturnTangent_apply,normalizedRealReturn,mul_zero,hF,hh,
    add_zero,zero_sub,div_self hs,mul_neg,mul_one,add_neg_cancel,zero_div]

theorem FiniteJetBound.add {n : ℕ} {f g : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hA : FiniteJetBound n f I A) (hB : FiniteJetBound n g I B) :
    FiniteJetBound n (fun x => f x+g x) I (A+B) := by
  intro i hi x hx
  have hn : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_fun_add (hf.of_le hn).contDiffAt (hg.of_le hn).contDiffAt]
  exact (abs_add_le _ _).trans (add_le_add (hA i hi x hx) (hB i hi x hx))

theorem FiniteJetBound.const_mul_real {n : ℕ} {f : ℝ→ℝ} {I : Set ℝ}
    {A : ℝ} (hA : FiniteJetBound n f I A) (c : ℝ) :
    FiniteJetBound n (fun x => c*f x) I (|c| * A) := by
  intro i hi x hx
  rw [iteratedDeriv_const_mul_field,abs_mul]
  exact mul_le_mul_of_nonneg_left (hA i hi x hx) (abs_nonneg _)

theorem FiniteJetBound.comp_fixed {n : ℕ} {f g : ℝ→ℝ} {I J : Set ℝ} {A D : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hm : MapsTo g I J) (hA0 : 0≤A) (hD1 : 1≤D)
    (hA : FiniteJetBound n f J A) (hD : FiniteJetBound n g I D) :
    FiniteJetBound n (f ∘ g) I ((n.factorial:ℝ)*D^n*A) := by
  intro i hi x hx
  have hi' : (i:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [←Real.norm_eq_abs,←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hC := norm_iteratedFDeriv_comp_le hf hg hi' x (C:=A) (D:=D)
    (fun j hj => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact hA j (hj.trans hi) (g x) (hm hx))
    (fun j hj₀ hj => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact (hD j (hj.trans hi) x hx).trans (le_self_pow₀ hD1 (by omega)))
  refine hC.trans ?_
  calc
    _ = (i.factorial:ℝ)*D^i*A := by ring
    _ ≤ (n.factorial:ℝ)*D^n*A := by
      apply mul_le_mul_of_nonneg_right _ hA0
      apply mul_le_mul (by exact_mod_cast Nat.factorial_le hi) (pow_right_mono₀ hD1 hi)
        (by positivity) (by positivity)

/-- The exact linearized real return is bounded in every
finite jet norm on the old interval. The order is unchanged
from input to output; all extra derivatives are on the fixed base. -/
theorem normalizedRealReturnTangent_jetBound (F : ℝ→ℝ)
    (hF : ContDiff ℝ shapeSmoothOrder F)
    (hu : MapsTo (fun x => F 1*x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hv : MapsTo (fun x => F (F 1*x)) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1)) (n : ℕ) :
    ∃ M≥1, ∀ h : ℝ→ℝ, ContDiff ℝ shapeSmoothOrder h → ∀ E≥0,
      FiniteJetBound n h (Icc (-1:ℝ) 1) E →
      FiniteJetBound n (normalizedRealReturnTangent F h) (Icc (-1:ℝ) 1) (M*E) := by
  let I := Icc (-1:ℝ) 1
  let U := fun x : ℝ => F 1*x
  let V := F ∘ U
  let A := deriv F ∘ V
  let T := fun x => A x*deriv F (U x)*x-normalizedRealReturn F x
  have hU : ContDiff ℝ shapeSmoothOrder U := contDiff_const.mul contDiff_id
  have hV := hF.comp hU
  have hd : ContDiff ℝ shapeSmoothOrder (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hA := hd.comp hV
  have hR : ContDiff ℝ shapeSmoothOrder (normalizedRealReturn F) := (hF.comp hV).div_const _
  have hT : ContDiff ℝ shapeSmoothOrder T := ((hA.mul (hd.comp hU)).mul contDiff_id).sub hR
  obtain ⟨D₁,hD₁,hJ₁⟩ := exists_finite_jet_bound hU n (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  obtain ⟨D₂,hD₂,hJ₂⟩ := exists_finite_jet_bound hV n (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  obtain ⟨DA,hDA,hJA⟩ := exists_finite_jet_bound hA n (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  obtain ⟨DT,hDT,hJT⟩ := exists_finite_jet_bound hT n (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  let K₁ := (n.factorial:ℝ)*D₁^n
  let K₂ := (n.factorial:ℝ)*D₂^n
  let M := |(F 1)⁻¹| * (K₂+(2:ℝ)^n*DA*K₁+DT)
  refine ⟨max 1 M,le_max_left _ _,fun h hh E hE hJ => ?_⟩
  have hb₁ : FiniteJetBound n (h ∘ U) I (K₁*E) := FiniteJetBound.comp_fixed hh hU hu hE hD₁ hJ hJ₁
  have hb₂ : FiniteJetBound n (h ∘ V) I (K₂*E) := FiniteJetBound.comp_fixed hh hV hv hE hD₂ hJ hJ₂
  have hb₃ : FiniteJetBound n (fun x => A x*h (U x)) I ((2:ℝ)^n*DA*(K₁*E)) :=
    FiniteJetBound.mul hA (hh.comp hU) (by linarith only [hDA]) (by
      dsimp [K₁]; exact mul_nonneg (by positivity) hE) hJA hb₁
  have hv₁ : |h 1|≤E := by
    simpa only [iteratedDeriv_zero] using hJ 0 (Nat.zero_le _) 1 (by norm_num)
  have hb₄ : FiniteJetBound n (fun x => h 1*T x) I (E*DT) := by
    intro i hi x hx
    exact (FiniteJetBound.const_mul_real hJT (h 1) i hi x hx).trans
      (mul_le_mul_of_nonneg_right hv₁ (by linarith only [hDT]))
  have hBsm : ContDiff ℝ shapeSmoothOrder (fun x => h (V x)+A x*h (U x)) :=
    (hh.comp hV).add (hA.mul (hh.comp hU))
  have hb := ((FiniteJetBound.add (hh.comp hV) (hA.mul (hh.comp hU)) hb₂ hb₃).add
    hBsm (contDiff_const.mul hT) hb₄).const_mul_real ((F 1)⁻¹)
  have he : (fun x => (F 1)⁻¹*((h (V x)+A x*h (U x))+h 1*T x)) =
      normalizedRealReturnTangent F h := by
    funext x
    rw [normalizedRealReturnTangent_apply]
    dsimp [T,A,V,U]
    rw [div_eq_mul_inv,mul_comm]
  rw [he] at hb
  intro i hi x hx
  exact (hb i hi x hx).trans (by
    calc
      _ = M*E := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE)

#print axioms normalizedRealReturnTangent_jetBound

#print axioms normalizedRealReturn_affine_hasDerivAt
#print axioms lanfordWienerReturn_real_intertwines

end
end FeigenbaumTangency
