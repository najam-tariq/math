import Witness.FlipChordVariation

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def twiceSlope (p : WienerCoeffs) (x : ℝ) :=
  let H := lanfordRealCoeffMap p
  deriv H (H x)*deriv H x

def motionWeight (A B c d a b : ℝ) := (B*c+A*d*a)/(1-b*a)

private theorem moving_identity {Δ x y A B A' B' a b c d C D U V U' V' : ℝ}
    (hΔ : Δ≠0) (hd : 1-b*a≠0) (hflip : B*A= -1)
    (hy : y=a*x+Δ*U) (hx : x=b*y+Δ*V)
    (ha : A'-A=c*x+Δ*U') (hb : B'-B=d*y+Δ*V') :
    let W := motionWeight A B' c d a b
    let W₀ := motionWeight A B C D A B
    (B'*A'-B*A)/Δ - (B*U'+A*(V'+D*U)+((1/2)*(V+B*U))*(C*B+D*(A*A))) =
      (B'-B)*U'+(W*b+A*d-(W₀*B+A*D))*U+(W-W₀)*V := by
  intro W W₀
  have hw : W₀=(B*C+A*D*A)/2 := by
    unfold W₀ motionWeight
    rw [hflip]; ring
  have he : W*(1-b*a)=B'*c+A*d*a := div_mul_cancel₀ _ hd
  have hex : (1-b*a)*x=Δ*(V+b*U) := by linear_combination hx + b*hy
  have hmain : (B'*c+A*d*a)*x=W*(Δ*(V+b*U)) := by rw [←he,mul_assoc,hex]
  rw [hw,sub_eq_iff_eq_add,div_eq_iff hΔ]
  linear_combination B'*ha + A*hb + A*d*hy + hmain

def spatialChord (p : WienerCoeffs) (x u : ℝ) := dslope (lanfordRealCoeffMap p) x u
def slopeChord (p : WienerCoeffs) (x u : ℝ) := dslope (deriv (lanfordRealCoeffMap p)) x u

theorem moving_slope_identity (Q : ℝ→WienerCoeffs) {s t x u : ℝ} (ht : t≠s)
    (hx : |x|<1) (hy : |lanfordRealCoeffMap (Q s) x|<1)
    (h0 : lanfordRealCoeffMap (Q s) (lanfordRealCoeffMap (Q s) x)=x)
    (h1 : lanfordRealCoeffMap (Q t) (lanfordRealCoeffMap (Q t) u)=u)
    (hflip : twiceSlope (Q s) x= -1) :
    let F := lanfordRealCoeffMap (Q s)
    let G := lanfordRealCoeffMap (Q t)
    let U := lanfordRealCoeffDirection (slope Q s t)
    let y := F x
    let v := G u
    let A := deriv F x
    let B := deriv F y
    let C := deriv (deriv F) x
    let D := deriv (deriv F) y
    let B' := deriv G v
    let a := spatialChord (Q t) x u
    let b := spatialChord (Q t) y v
    let c := slopeChord (Q t) x u
    let d := slopeChord (Q t) y v
    let W := motionWeight A B' c d a b
    let W₀ := motionWeight A B C D A B
    1-b*a≠0 →
      (twiceSlope (Q t) u-twiceSlope (Q s) x)/(t-s)-contactForm (Q s) (slope Q s t) x =
        (B'-B)*deriv U x+(W*b+A*d-(W₀*B+A*D))*U x+(W-W₀)*U y := by
  intro F G U y v A B C D B' a b c d W W₀ hden
  obtain ⟨hX,hX'⟩ := direction_diff Q s t hx
  obtain ⟨hY,hY'⟩ := direction_diff Q s t hy
  have hsec (P : ℝ→ℝ) (l r : ℝ) : dslope P l r*(r-l)=P r-P l := by
    rw [mul_comm]; exact sub_smul_dslope P l r
  refine moving_identity (x:=u-x) (y:=v-y) (A':=deriv G u)
    (hΔ:=sub_ne_zero.mpr ht) hden hflip ?_ ?_ ?_ ?_
  · change G u-F x=dslope G x u*(u-x)+(t-s)*U x
    rw [hsec]; exact (sub_add_sub_cancel (G u) (G x) (F x)).symm.trans (by rw [←show G x-F x=(t-s)*U x from hX])
  · change u-x=dslope G y v*(v-y)+(t-s)*U y
    rw [hsec,←show G y-F y=(t-s)*U y from hY,sub_add_sub_cancel,
      show G v=u from h1,show F y=x from h0]
  · change deriv G u-deriv F x=dslope (deriv G) x u*(u-x)+(t-s)*deriv U x
    rw [hsec,←show deriv G x-deriv F x=(t-s)*deriv U x from hX',sub_add_sub_cancel]
  · change deriv G v-deriv F y=dslope (deriv G) y v*(v-y)+(t-s)*deriv U y
    rw [hsec,←show deriv G y-deriv F y=(t-s)*deriv U y from hY',sub_add_sub_cancel]

#print axioms moving_slope_identity
end
end FeigenbaumTangency.LanfordFlipBox
