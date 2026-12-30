import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

namespace GaoHan

open Set
open scoped ContDiff BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable section

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

def line (x v : V) (t : ℝ) := x + t • v

theorem line_contDiff (x v : V) : ContDiff ℝ ∞ (line x v) := by
  unfold line
  fun_prop

theorem iteratedDeriv_line (g : V→ℝ) (hg : ContDiff ℝ ∞ g) (x v : V) (t : ℝ) :
    iteratedDeriv 2 (g ∘ line x v) t =
      (iteratedFDeriv ℝ 2 g (line x v t)) (fun _=>v) := by
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let G : V→ℝ := fun y=>g (x+y)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ 2 (G ∘ L) t) (fun _=>1) = _
  rw [L.iteratedFDeriv_comp_right hG t two_le_smooth]
  rw [show iteratedFDeriv ℝ 2 G (L t)=iteratedFDeriv ℝ 2 g (x+L t) from
    iteratedFDeriv_comp_add_left 2 x (L t)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,line]

def halfNorm (x : V) : ℝ := ‖x‖^2/2

private theorem halfNorm_contDiff : ContDiff ℝ ∞ (halfNorm : V→ℝ) := by
  unfold halfNorm
  exact (contDiff_norm_sq ℝ).div_const 2

theorem halfNorm_line_second (x v : V) (t : ℝ) :
    iteratedDeriv 2 (halfNorm ∘ line x v) t = ‖v‖^2 := by
  have he : (halfNorm ∘ line x v) =
      (fun u : ℝ=> ‖x‖^2/2 + (inner ℝ x v)*u + ‖v‖^2/2*u^2) := by
    funext u
    simp only [Function.comp_apply,halfNorm,line,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hd : deriv (halfNorm ∘ line x v) =
      (fun u : ℝ=>inner ℝ x v + ‖v‖^2*u) := by
    funext u
    rw [he]
    have h₁ := (hasDerivAt_id u).const_mul (inner ℝ x v)
    have h₂ := ((hasDerivAt_id u).pow 2).const_mul (‖v‖^2/2)
    have hh := ((h₁.const_add (‖x‖^2/2)).add h₂).deriv
    simpa [id] using (show _=inner ℝ x v+‖v‖^2*u from hh.trans (by simp [id]; ring))
  change iteratedDeriv (1+1) (halfNorm ∘ line x v) t = _
  rw [iteratedDeriv_succ,iteratedDeriv_one,hd]
  simpa [id] using (((hasDerivAt_id t).const_mul (‖v‖^2)).const_add (inner ℝ x v)).deriv

private theorem line_convex (g : V→ℝ) (hg : ContDiff ℝ ∞ g)
    (hsmall : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖≤(1/4:ℝ)) (x v : V) :
    ConvexOn ℝ univ (fun t=>halfNorm (line x v t)+g (line x v t)) := by
  let f : ℝ→ℝ := fun t=>halfNorm (line x v t)+g (line x v t)
  have hcd₁ := (halfNorm_contDiff (V:=V)).comp (line_contDiff x v)
  have hcd₂ := hg.comp (line_contDiff x v)
  have hcd : ContDiff ℝ ∞ f := hcd₁.add hcd₂
  have hd' : Differentiable ℝ (deriv f) := by
    rw [←iteratedDeriv_one]
    exact hcd.differentiable_iteratedDeriv 1 (by norm_num)
  apply convexOn_of_deriv2_nonneg' convex_univ (hcd.differentiable (by norm_num)).differentiableOn
    hd'.differentiableOn
  intro t _
  rw [←iteratedDeriv_eq_iterate]
  change 0 ≤ iteratedDeriv 2 ((halfNorm ∘ line x v) + (g ∘ line x v)) t
  rw [iteratedDeriv_add ((hcd₁.of_le two_le_smooth).contDiffAt)
      ((hcd₂.of_le two_le_smooth).contDiffAt), halfNorm_line_second, iteratedDeriv_line g hg]
  let M := iteratedFDeriv ℝ 2 g (line x v t)
  have hh : ‖M (fun _=>v)‖ ≤ (1/4:ℝ)*‖v‖^2 := calc
    _ ≤ ‖M‖ * ∏ _ : Fin 2,‖v‖ := M.le_opNorm _
    _ ≤ _ := by
      simp only [Finset.prod_const,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hsmall _) (by positivity)
  have hv : -((1/4:ℝ)*‖v‖^2)≤M (fun _=>v) := by
    rw [Real.norm_eq_abs] at hh
    exact (abs_le.mp hh).1
  exact (show (0:ℝ)≤‖v‖^2+ M (fun _=>v) by nlinarith [sq_nonneg ‖v‖])

theorem small_curvature_strong_convex (g : V→ℝ) (hg : ContDiff ℝ ∞ g)
    (hsmall : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖≤(1/4:ℝ)) :
    StrongConvexOn (Set.univ : Set V) 1 (fun x=>‖x‖^2+g x) := by
  apply strongConvexOn_iff_convex.mpr
  have he : (fun x : V=>‖x‖^2+g x-(1:ℝ)/2*‖x‖^2) =
      (fun x : V=>halfNorm x+g x) := by
    funext x
    unfold halfNorm
    ring
  rw [he]
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let v := y-x
  have hl0 : line x v 0=x := by simp [line]
  have hl1 : line x v 1=y := by simp [line,v]
  have hl : line x v (a • (0:ℝ)+b • 1)=a • x+b • y := by
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,line,v,smul_sub]
    calc
      x+(b • y-b • x) = (1-b) • x + b • y := by rw [sub_smul,one_smul]; abel
      _ = _ := by rw [show 1-b=a by linarith]
  have h := (line_convex g hg hsmall x v).2
    (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  simpa only [hl,hl0,hl1] using h

#print axioms small_curvature_strong_convex

end
end GaoHan
