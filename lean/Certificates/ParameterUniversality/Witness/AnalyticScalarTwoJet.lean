import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- An analytic germ and its value, first derivative, and
second derivative at a specified scalar base point. -/
structure AnalyticScalarTwoJet (f : ℝ → ℝ) (x y d e : ℝ) : Prop where
  analytic : AnalyticAt ℝ f x
  value : f x=y
  first : deriv f x=d
  second : deriv (deriv f) x=e

theorem AnalyticScalarTwoJet.canonical {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) :
    AnalyticScalarTwoJet f x (f x) (deriv f x) (deriv (deriv f) x) :=
  ⟨h,rfl,rfl,rfl⟩

theorem AnalyticScalarTwoJet.const (x y : ℝ) :
    AnalyticScalarTwoJet (fun _ => y) x y 0 0 :=
  ⟨analyticAt_const,rfl,by simp,by simp⟩

theorem AnalyticScalarTwoJet.id (x : ℝ) :
    AnalyticScalarTwoJet (fun y : ℝ => y) x x 1 0 :=
  ⟨analyticAt_id,rfl,by simp,by simp⟩

theorem AnalyticScalarTwoJet.congr {f g : ℝ → ℝ} {x y d e : ℝ}
    (hf : AnalyticScalarTwoJet f x y d e) (h : f =ᶠ[𝓝 x] g) :
    AnalyticScalarTwoJet g x y d e :=
  ⟨hf.analytic.congr h,h.eq_of_nhds.symm.trans hf.value,h.deriv_eq.symm.trans hf.first,
    (Filter.EventuallyEq.deriv h).deriv_eq.symm.trans hf.second⟩

theorem AnalyticScalarTwoJet.add {f g : ℝ → ℝ} {x a b a' b' a'' b'' : ℝ}
    (hf : AnalyticScalarTwoJet f x a a' a'') (hg : AnalyticScalarTwoJet g x b b' b'') :
    AnalyticScalarTwoJet (fun y => f y+g y) x (a+b) (a'+b') (a''+b'') := by
  have hEv : deriv (fun y => f y+g y) =ᶠ[𝓝 x] fun y => deriv f y+deriv g y := by
    filter_upwards [hf.analytic.eventually_analyticAt,hg.analytic.eventually_analyticAt] with y hy hz
    exact (hy.differentiableAt.hasDerivAt.add hz.differentiableAt.hasDerivAt).deriv
  refine ⟨hf.analytic.add hg.analytic,by rw [hf.value,hg.value],?_,?_⟩
  · rw [hEv.eq_of_nhds,hf.first,hg.first]
  · rw [hEv.deriv_eq]
    have h := (hf.analytic.deriv.differentiableAt.hasDerivAt.add
      hg.analytic.deriv.differentiableAt.hasDerivAt).deriv
    rwa [hf.second,hg.second] at h

theorem AnalyticScalarTwoJet.mul {f g : ℝ → ℝ} {x a b a' b' a'' b'' : ℝ}
    (hf : AnalyticScalarTwoJet f x a a' a'') (hg : AnalyticScalarTwoJet g x b b' b'') :
    AnalyticScalarTwoJet (fun y => f y*g y) x (a*b) (a'*b+a*b')
      (a''*b+2*a'*b'+a*b'') := by
  have hEv : deriv (fun y => f y*g y) =ᶠ[𝓝 x]
      fun y => deriv f y*g y+f y*deriv g y := by
    filter_upwards [hf.analytic.eventually_analyticAt,hg.analytic.eventually_analyticAt] with y hy hz
    exact (hy.differentiableAt.hasDerivAt.mul hz.differentiableAt.hasDerivAt).deriv
  refine ⟨hf.analytic.mul hg.analytic,by rw [hf.value,hg.value],?_,?_⟩
  · rw [hEv.eq_of_nhds,hf.first,hg.first,hf.value,hg.value]
  · rw [hEv.deriv_eq]
    have h₁ := hf.analytic.deriv.differentiableAt.hasDerivAt.mul hg.analytic.differentiableAt.hasDerivAt
    have h₂ := hf.analytic.differentiableAt.hasDerivAt.mul hg.analytic.deriv.differentiableAt.hasDerivAt
    have h := (h₁.add h₂).deriv
    change deriv (deriv f*g+f*deriv g) x = _
    rw [h,hf.second,hg.second,hf.first,hg.first,hf.value,hg.value]
    ring

theorem AnalyticScalarTwoJet.comp {f g : ℝ → ℝ} {x y z a b c d : ℝ}
    (hf : AnalyticScalarTwoJet f x y a b) (hg : AnalyticScalarTwoJet g y z c d) :
    AnalyticScalarTwoJet (fun t => g (f t)) x z (c*a) (d*a^2+c*b) := by
  have hg₀ : AnalyticAt ℝ g (f x) := hf.value.symm ▸ hg.analytic
  have hEv : deriv (fun t => g (f t)) =ᶠ[𝓝 x] fun t => deriv g (f t)*deriv f t := by
    have hp := hf.analytic.continuousAt.tendsto.eventually hg₀.eventually_analyticAt
    filter_upwards [hp,hf.analytic.eventually_analyticAt] with t ht hs
    exact (HasDerivAt.comp (h:=f) t ht.differentiableAt.hasDerivAt hs.differentiableAt.hasDerivAt).deriv
  refine ⟨hg₀.comp' hf.analytic,by rw [hf.value,hg.value],?_,?_⟩
  · rw [hEv.eq_of_nhds,hf.value,hg.first,hf.first]
  · rw [hEv.deriv_eq]
    have h₁ := HasDerivAt.comp (h:=f) x hg₀.deriv.differentiableAt.hasDerivAt
      hf.analytic.differentiableAt.hasDerivAt
    have hh := (h₁.mul hf.analytic.deriv.differentiableAt.hasDerivAt).deriv
    change deriv ((deriv g ∘ f)*deriv f) x = _
    rw [hh,Function.comp_apply,hf.value,hf.first,hf.second,hg.first,hg.second]
    ring

/-- The derivatives through order two determine the recorded
jet coefficients uniquely. -/
theorem AnalyticScalarTwoJet.coefficients_eq {f : ℝ → ℝ} {x a b d e d' e' : ℝ}
    (h : AnalyticScalarTwoJet f x a d e) (h' : AnalyticScalarTwoJet f x b d' e') :
    a=b ∧ d=d' ∧ e=e' :=
  ⟨h.value.symm.trans h'.value,h.first.symm.trans h'.first,h.second.symm.trans h'.second⟩

#print axioms AnalyticScalarTwoJet.comp
#print axioms AnalyticScalarTwoJet.mul
#print axioms AnalyticScalarTwoJet.coefficients_eq

end
end FeigenbaumTangency
