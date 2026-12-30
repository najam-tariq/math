import Mathlib

namespace MumfordShah

open Set MeasureTheory

/-- A smooth piece including its two endpoint traces; different copies of
an endpoint are allowed on two neighboring pieces. -/
@[ext] structure Piece where
  f : ℝ → ℝ
  d : ℝ → ℝ
  derivative : ∀ x, HasDerivAt f (d x) x
  continuous_d : Continuous d

namespace Piece

theorem continuous (u : Piece) : Continuous u.f :=
  continuous_iff_continuousAt.mpr fun x => (u.derivative x).continuousAt

def add (u w : Piece) : Piece where
  f x := u.f x + w.f x
  d x := u.d x + w.d x
  derivative x := (u.derivative x).add (w.derivative x)
  continuous_d := u.continuous_d.add w.continuous_d

def sub (u w : Piece) : Piece where
  f x := u.f x - w.f x
  d x := u.d x - w.d x
  derivative x := (u.derivative x).sub (w.derivative x)
  continuous_d := u.continuous_d.sub w.continuous_d

end Piece

noncomputable def bulk (μ a b : ℝ) (G : ℝ → ℝ) (u : Piece) : ℝ :=
  ∫ x in a..b, (u.d x)^2 + μ^2*(u.f x-G x)^2

noncomputable def defectEnergy (μ a b : ℝ) (w : Piece) : ℝ :=
  ∫ x in a..b, (w.d x)^2 + μ^2*(w.f x)^2

def Fitted (μ : ℝ) (G : ℝ → ℝ) (u : Piece) (a b : ℝ) : Prop :=
  ∀ x ∈ uIcc a b, HasDerivAt u.d (μ^2*(u.f x-G x)) x

theorem bulk_continuous (μ : ℝ) (G : ℝ → ℝ) (hG : Continuous G) (u : Piece) :
    Continuous (fun x => (u.d x)^2+μ^2*(u.f x-G x)^2) :=
  (u.continuous_d.pow 2).add (continuous_const.mul ((u.continuous.sub hG).pow 2))

theorem defectEnergy_nonneg {μ a b : ℝ} (hab : a ≤ b) (w : Piece) :
    0 ≤ defectEnergy μ a b w := by
  apply intervalIntegral.integral_nonneg_of_forall hab
  intro x
  positivity

theorem bulk_split {μ a b c : ℝ} {G : ℝ → ℝ} (hG : Continuous G) (u : Piece) :
    bulk μ a c G u + bulk μ c b G u = bulk μ a b G u :=
  let h := bulk_continuous μ G hG u
  intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

/-- Stationarity with the boundary term retained, so the same identity
works for Neumann endpoints and for a twisted-periodic seam. -/
theorem bulk_add_identity {μ a b : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    {u : Piece} (hu : Fitted μ G u a b) (w : Piece) :
    bulk μ a b G (u.add w) = bulk μ a b G u + defectEnergy μ a b w +
      2*(u.d b*w.f b-u.d a*w.f a) := by
  let A := fun x => (u.d x)^2+μ^2*(u.f x-G x)^2
  let B := fun x => (w.d x)^2+μ^2*(w.f x)^2
  let C := fun x => μ^2*(u.f x-G x)*w.f x + u.d x*w.d x
  have hA : Continuous A := bulk_continuous μ G hG u
  have hB : Continuous B := (w.continuous_d.pow 2).add (continuous_const.mul (w.continuous.pow 2))
  have hC : Continuous C :=
    ((continuous_const.mul (u.continuous.sub hG)).mul w.continuous).add
      (u.continuous_d.mul w.continuous_d)
  have hder x (hx : x ∈ uIcc a b) : HasDerivAt (fun t => u.d t*w.f t) (C x) x := by
    exact (hu x hx).mul (w.derivative x)
  change (∫ x in a..b, ((u.add w).d x)^2+μ^2*((u.add w).f x-G x)^2) =
    (∫ x in a..b, A x) + (∫ x in a..b, B x) + _
  have he : (fun x => ((u.add w).d x)^2+μ^2*((u.add w).f x-G x)^2) =
      fun x => A x+B x+2*C x := by
    funext x
    dsimp [Piece.add,A,B,C]
    ring
  rw [he]
  have hAB : IntervalIntegrable (fun x => A x+B x) volume a b :=
    (hA.add hB).intervalIntegrable _ _
  have h2C : IntervalIntegrable (fun x => 2*C x) volume a b :=
    (continuous_const.mul hC).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hAB h2C,
    intervalIntegral.integral_add (hA.intervalIntegrable a b) (hB.intervalIntegrable a b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hC.intervalIntegrable _ _)]

/-- The exact excess of an arbitrary smooth fit with fixed Neumann cuts. -/
theorem neumann_excess {μ a b : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    {u : Piece} (hu : Fitted μ G u a b) (ha : u.d a=0) (hb : u.d b=0) (f : Piece) :
    bulk μ a b G f - bulk μ a b G u = defectEnergy μ a b (f.sub u) := by
  have h := bulk_add_identity hG hu (f.sub u)
  have he : u.add (f.sub u) = f := by
    apply Piece.ext <;> funext x <;> dsimp [Piece.add,Piece.sub] <;> ring
  rw [he,ha,hb,zero_mul,zero_mul,sub_self,mul_zero,add_zero] at h
  linarith only [h]

/-- The same exact excess for competitors with the same additive twist. -/
theorem twisted_excess {μ a b : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    {u : Piece} (hu : Fitted μ G u a b) (hd : u.d b=u.d a) (f : Piece)
    (htwist : f.f b-f.f a=u.f b-u.f a) :
    bulk μ a b G f - bulk μ a b G u = defectEnergy μ a b (f.sub u) := by
  have h := bulk_add_identity hG hu (f.sub u)
  have he : u.add (f.sub u) = f := by
    apply Piece.ext <;> funext x <;> dsimp [Piece.add,Piece.sub] <;> ring
  have hw : (f.sub u).f b = (f.sub u).f a := by dsimp [Piece.sub]; linarith only [htwist]
  rw [he,hd,hw,sub_self,mul_zero,add_zero] at h
  linarith only [h]

/-- Homogeneous correction energy reduces to its endpoint flux. -/
theorem homogeneous_energy {μ a b : ℝ} {w : Piece}
    (hw : ∀ x ∈ uIcc a b, HasDerivAt w.d (μ^2*w.f x) x) :
    defectEnergy μ a b w=w.f b*w.d b-w.f a*w.d a := by
  have H : Continuous (fun x => (w.d x)^2+μ^2*(w.f x)^2) :=
    (w.continuous_d.pow 2).add (continuous_const.mul (w.continuous.pow 2))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (H.intervalIntegrable _ _)
  intro x hx
  convert (w.derivative x).mul (hw x hx) using 1; ring

#print axioms neumann_excess
#print axioms twisted_excess
#print axioms homogeneous_energy

end MumfordShah
