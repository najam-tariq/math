import Witness.LanfordWeakNonlinearJet
import Mathlib.Data.Fin.VecNotation

namespace FeigenbaumTangency
open Set Function
noncomputable section

theorem smooth_real_iteratedDeriv {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) :
    ContDiff ℝ shapeSmoothOrder (iteratedDeriv n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private theorem real_iterated_hasDerivAt {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((smooth_real_iteratedDeriv hf n).differentiable (by simp [shapeSmoothOrder]) x).hasDerivAt

/-- The ordinary fourth chain rule, retaining both terms containing a fourth
derivative and all three lower-order terms. -/
theorem real_fourth_chain_rule {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) (x : ℝ) :
    iteratedDeriv 4 (f ∘ g) x =
      iteratedDeriv 4 f (g x)*(iteratedDeriv 1 g x)^4+
      6*iteratedDeriv 3 f (g x)*(iteratedDeriv 1 g x)^2*iteratedDeriv 2 g x+
      3*iteratedDeriv 2 f (g x)*(iteratedDeriv 2 g x)^2+
      4*iteratedDeriv 2 f (g x)*iteratedDeriv 1 g x*iteratedDeriv 3 g x+
      iteratedDeriv 1 f (g x)*iteratedDeriv 4 g x := by
  let A := fun n y => iteratedDeriv n f (g y)
  let B := fun n => iteratedDeriv n g
  have hA (n : ℕ) (y : ℝ) : HasDerivAt (A n) (A (n+1) y*B 1 y) y := by
    have hg' : HasDerivAt g (B 1 y) y := real_iterated_hasDerivAt hg 0 y
    exact (real_iterated_hasDerivAt hf n (g y)).comp y hg'
  have hB (n : ℕ) (y : ℝ) : HasDerivAt (B n) (B (n+1) y) y := real_iterated_hasDerivAt hg n y
  have h1 : iteratedDeriv 1 (f ∘ g) = fun y => A 1 y*B 1 y := by
    funext y
    rw [iteratedDeriv_one]
    exact (hA 0 y).deriv
  have h2 : iteratedDeriv 2 (f ∘ g) = fun y => A 2 y*(B 1 y)^2 + A 1 y*B 2 y := by
    funext y
    have h := ((hA 1 y).mul (hB 1 y)).deriv
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,h1]
    change deriv (fun z => (A 1*B 1) z) y=_
    rw [h]
    ring
  have h3 : iteratedDeriv 3 (f ∘ g) =
      fun y => A 3 y*(B 1 y)^3+3*A 2 y*B 1 y*B 2 y+A 1 y*B 3 y := by
    funext y
    have h := (((hA 2 y).mul ((hB 1 y).pow 2)).add ((hA 1 y).mul (hB 2 y))).deriv
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,h2]
    change deriv (fun z => (A 2*(B 1)^2+A 1*B 2) z) y=_
    rw [h]
    simp only [Pi.pow_apply]
    ring
  have h := ((((hA 3 x).mul ((hB 1 x).pow 3)).add
    ((((hA 2 x).const_mul 3).mul (hB 1 x)).mul (hB 2 x))).add
      ((hA 1 x).mul (hB 3 x))).deriv
  have hStep : iteratedDeriv 4 (f ∘ g) x = deriv (iteratedDeriv 3 (f ∘ g)) x := by
    rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ]
  rw [hStep,h3]
  change deriv (fun z => (A 3*(B 1)^3+(fun t => 3*A 2 t)*B 1*B 2+A 1*B 3) z) x =
    A 4 x*(B 1 x)^4+6*A 3 x*(B 1 x)^2*B 2 x+3*A 2 x*(B 2 x)^2+
      4*A 2 x*B 1 x*B 3 x+A 1 x*B 4 x
  rw [h]
  simp only [Pi.pow_apply,Pi.mul_apply]
  ring

/-- The exact fourth derivative of the normalized return at the map G,
with all spatial derivatives evaluated along its own two inner arguments. -/
theorem real_normalized_fourth_formula {G : ℝ→ℝ} (hG : ContDiff ℝ shapeSmoothOrder G)
    (hs : G 1≠0) (x : ℝ) :
    let s := G 1
    let u := s*x
    let v := G u
    iteratedDeriv 4 (normalizedRealReturn G) x =
      s^3*(iteratedDeriv 4 G v*(iteratedDeriv 1 G u)^4+
        6*iteratedDeriv 3 G v*(iteratedDeriv 1 G u)^2*iteratedDeriv 2 G u+
        3*iteratedDeriv 2 G v*(iteratedDeriv 2 G u)^2+
        4*iteratedDeriv 2 G v*iteratedDeriv 1 G u*iteratedDeriv 3 G u+
        iteratedDeriv 1 G v*iteratedDeriv 4 G u) := by
  dsimp only
  have he : normalizedRealReturn G = fun x => (G 1)⁻¹*((G ∘ G) (G 1*x)) := by
    funext y
    unfold normalizedRealReturn
    rw [div_eq_mul_inv,mul_comm]
    rfl
  rw [he,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((hG.comp hG).of_le (by exact WithTop.coe_le_coe.mpr le_top))]
  dsimp only
  rw [real_fourth_chain_rule hG hG]
  field_simp
  <;> ring

#print axioms real_fourth_chain_rule
#print axioms real_normalized_fourth_formula
end
end FeigenbaumTangency
