import Witness.LanfordEigenReplayData

namespace FeigenbaumTangency
open Set
noncomputable section
namespace LanfordGrid

theorem derivativeRow_apply (p : Row) (n : ℕ) :
    (derivativeRow p).getD n 0=(n+1:ℤ)*p.getD (n+1) 0 := by
  rw [derivativeRow,getD_tabulate]
  split
  · rfl
  · rename_i h
    rw [List.getD_eq_default _ _ (by omega),mul_zero]

theorem row_innerDerivative (p : Row) (z : WienerCoeffs) :
    wienerComp (coeffs (derivativeRow p) unit) z =
      wienerCompInnerDerivative (coeffs p unit) z := by
  unfold wienerComp wienerCompInnerDerivative
  apply tsum_congr
  intro n
  congr 1
  rw [coeffs_apply,derivativeRow_apply,coeffs_apply,Int.cast_mul,mul_div_assoc]
  push_cast
  rfl

theorem firstTangentBall_sound (p v : Row) :
    (firstTangentBall p v).Encloses
      ((2*lanfordWienerScale (coeffs p unit)*coeffs v unit 0) • lanfordWienerInput) := by
  have h := Ball.scale_sound cap (2*scaleNum p*v.getD 0 0) (mul_pos unit_pos unit_pos) inputBall_sound
  have he : ((2*scaleNum p*v.getD 0 0:ℤ):ℝ)/((unit*unit:ℤ):ℝ)=
      2*lanfordWienerScale (coeffs p unit)*coeffs v unit 0 := by
    rw [←scaleNum_sound,coeffs_apply]
    push_cast
    ring
  rw [he] at h
  exact h

theorem squareTangentBall_sound (p v : Row) {x dx : Ball} {u du : WienerCoeffs}
    (hx : x.Encloses u) (hdx : dx.Encloses du) (hguard : (argBall x).size≤unit) :
    (squareTangentBall p v x dx).Encloses
      (lanfordWienerSquareTangent (coeffs p unit) u (coeffs v unit) du) := by
  have hz := argBall_sound hx
  have hZn : ‖lanfordWienerZ u‖≤1 := (Ball.normUpper hz).trans
    ((div_le_iff₀ unitR_pos).2 (by
      have hh : ((argBall x).size:ℝ)≤(unit:ℝ) := by exact_mod_cast hguard
      simpa only [one_mul] using hh))
  have hD := Ball.horner_sound cap hz hZn (derivativeRow p)
  rw [row_innerDerivative] at hD
  have hV := Ball.horner_sound cap hz hZn v
  have hH := Ball.horner_sound cap hz hZn p
  have hW := Ball.scale_sound cap 2 (by decide : (0:ℤ)<5) (Ball.mul_sound cap hD hdx)
  have hout := Ball.scale_sound cap (-1) (by decide : (0:ℤ)<1)
    (Ball.add_sound (Ball.mul_sound cap hx (Ball.add_sound hV hW)) (Ball.mul_sound cap hdx hH))
  simpa only [squareTangentBall,lanfordWienerSquareTangent,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    div_one,neg_one_smul] using hout

theorem returnTangentBall_sound (p v : Row) (ha : 0 < scaleNum p)
    (h1 : (argBall (firstBall p)).size≤unit) (h2 : (argBall (secondBall p)).size≤unit) :
    (returnTangentBall p v).Encloses (lanfordWienerReturnTangent (coeffs p unit) (coeffs v unit)) := by
  let H := coeffs p unit
  let η := coeffs v unit
  let ξ := (2*lanfordWienerScale H*η 0) • lanfordWienerInput
  let B := lanfordWienerB H
  let dB := lanfordWienerSquareTangent H (lanfordWienerX1 H) η ξ
  have hB : (interBall p).Encloses B := squareBall_sound p (firstBall_sound p) h1
  have hdB : (interTangentBall p v).Encloses dB :=
    squareTangentBall_sound p v (firstBall_sound p) (firstTangentBall_sound p v) h1
  have hx2 : (secondBall p).Encloses (lanfordWienerX2 H) := Ball.mul_sound cap hB hB
  have hdx2 : (secondTangentBall p v).Encloses (wienerMul B dB+wienerMul dB B) := by
    have hh := Ball.scale_sound cap 2 (by decide : (0:ℤ)<1) (Ball.mul_sound cap hB hdB)
    simpa only [secondTangentBall,Int.cast_ofNat,Int.cast_one,div_one,two_smul,
      ←wienerMul_comm dB B] using hh
  have hC := squareBall_sound p hx2 h2
  have hdC := squareTangentBall_sound p v hx2 hdx2 h2
  have ha' : (scaleNum p:ℝ)≠0 := by exact_mod_cast ha.ne'
  have hScale₁ : (unit:ℝ)/(scaleNum p:ℝ)=(lanfordWienerScale H)⁻¹ := by
    change (unit:ℝ)/(scaleNum p:ℝ)=(lanfordWienerScale (coeffs p unit))⁻¹
    rw [←scaleNum_sound]
    field_simp
  have hScale₂ : ((-(v.getD 0 0)*unit:ℤ):ℝ)/((scaleNum p*scaleNum p:ℤ):ℝ)=
      -η 0/(lanfordWienerScale H)^2 := by
    change _= -(coeffs v unit 0)/(lanfordWienerScale (coeffs p unit))^2
    rw [←scaleNum_sound,coeffs_apply]
    push_cast
    have hU := unitR_pos.ne'
    field_simp [ha',hU]
  have hh₁ := Ball.scale_sound cap unit ha hdC
  have hh₂ := Ball.scale_sound cap (-(v.getD 0 0)*unit) (mul_pos ha ha) hC
  rw [hScale₁] at hh₁
  rw [hScale₂] at hh₂
  exact Ball.divide_sound (Ball.add_sound hh₁ hh₂)

def trialLambda : ℝ := (eigenScale:ℝ)/(unit:ℝ)

def trialVector : WienerCoeffs := lanfordWeight (coeffs eigenRow unit)

theorem unweighted_eigen_residual_le :
    ‖lanfordWienerReturnTangent (coeffs tightRow unit) (coeffs eigenRow unit)-
      trialLambda • coeffs eigenRow unit‖≤(eigenResidualUpper:ℝ)/(unit:ℝ) := by
  have hA := returnTangentBall_sound tightRow eigenRow tightScale_pos tightGuards.1 tightGuards.2
  have hB := Ball.scale_sound cap eigenScale unit_pos (Ball.exact_sound eigenRow)
  let a := returnTangentBall tightRow eigenRow
  let b := scaledEigenBall
  let A := lanfordWienerReturnTangent (coeffs tightRow unit) (coeffs eigenRow unit)
  let B := trialLambda • coeffs eigenRow unit
  have hsum := norm_add_le ((A-a.rep)-(B-b.rep)) (a.rep-b.rep)
  rw [show (A-a.rep)-(B-b.rep)+(a.rep-b.rep)=A-B by abel] at hsum
  have hdist : ‖a.rep-b.rep‖=(mass (subRaw a.center b.center):ℝ)/(unit:ℝ) := by
    simp only [Ball.rep,←coeffs_subRaw,norm_coeffs _ unit_pos]
  rw [hdist] at hsum
  have hh := norm_sub_le (A-a.rep) (B-b.rep)
  have hA' : ‖A-a.rep‖≤(a.radius:ℝ)/(unit:ℝ) := hA
  have hB' : ‖B-b.rep‖≤(b.radius:ℝ)/(unit:ℝ) := hB
  refine hsum.trans (((add_le_add (hh.trans (add_le_add hA' hB')) le_rfl)).trans_eq ?_)
  change ((a.radius:ℝ)/(unit:ℝ)+(b.radius:ℝ)/(unit:ℝ))+
      (mass (subRaw a.center b.center):ℝ)/(unit:ℝ)=_
  unfold eigenResidualUpper
  push_cast
  ring

#print axioms row_innerDerivative
#print axioms returnTangentBall_sound
#print axioms unweighted_eigen_residual_le

end LanfordGrid
end
end FeigenbaumTangency
