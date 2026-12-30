import NT.DynamicalSystems.BasinCrisis.NewtonStripReflection
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonCorrectionBound
import NT.DynamicalSystems.BasinCrisis.NewtonDirectionColumns

namespace BasinCrisis
namespace CoupledNewtonData

open scoped ComplexConjugate
noncomputable section

def newtonReflectDirection {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    NewtonDirections (NewtonAnalytic s) :=
  (newtonReflect p.1,newtonReflect p.2.1,newtonReflect p.2.2.1,conj p.2.2.2.1,conj p.2.2.2.2)

def NewtonDirectionReal {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) : Prop :=
  newtonReflectDirection p = p

@[simp] theorem newtonReflectDirection_add {s : ℝ} (p q : NewtonDirections (NewtonAnalytic s)) :
    newtonReflectDirection (p+q) = newtonReflectDirection p+newtonReflectDirection q := by
  rcases p with ⟨a,b,c,m,v⟩
  rcases q with ⟨d,e,f,n,w⟩
  simp only [newtonReflectDirection,Prod.mk_add_mk,newtonReflect_add,map_add]

@[simp] theorem newtonReflectDirection_smul {s : ℝ} (a : ℂ) (p : NewtonDirections (NewtonAnalytic s)) :
    newtonReflectDirection (a • p) = conj a • newtonReflectDirection p := by
  rcases p with ⟨x,y,t,m,v⟩
  simp only [newtonReflectDirection,Prod.smul_mk,newtonReflect_smul,smul_eq_mul,map_mul]

@[simp] theorem newtonReflectDirection_reflect {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    newtonReflectDirection (newtonReflectDirection p) = p := by
  rcases p with ⟨x,y,t,m,v⟩
  simp only [newtonReflectDirection,Complex.conj_conj]
  rw [newtonReflect_involutive s x,newtonReflect_involutive s y,newtonReflect_involutive s t]

theorem newtonReflectDirection_size {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    newtonDirectionSize (newtonReflectDirection p) = newtonDirectionSize p := by
  simp only [newtonDirectionSize,newtonReflectDirection,newtonReflect_norm,Complex.norm_conj]

theorem realDirection_parameters {s : ℝ} {p : NewtonDirections (NewtonAnalytic s)}
    (hp : NewtonDirectionReal p) :
    ∃ m v : ℝ, p.2.2.2.1 = (m:ℂ) ∧ p.2.2.2.2 = (v:ℂ) := by
  have h₁ : conj p.2.2.2.1 = p.2.2.2.1 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic s) => q.2.2.2.1) hp
  have h₂ : conj p.2.2.2.2 = p.2.2.2.2 :=
    congrArg (fun q : NewtonDirections (NewtonAnalytic s) => q.2.2.2.2) hp
  obtain ⟨m,hm⟩ := Complex.conj_eq_iff_real.mp h₁
  obtain ⟨v,hv⟩ := Complex.conj_eq_iff_real.mp h₂
  exact ⟨m,v,hm,hv⟩

def newtonRealDirection {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    NewtonDirections (NewtonAnalytic s) := (1/2:ℂ) • (p+newtonReflectDirection p)

def newtonRealAverage {s : ℝ} (f : NewtonAnalytic s) : NewtonAnalytic s :=
  (1/2:ℂ) • (f+newtonReflect f)

private theorem conj_half : conj (1/2:ℂ) = (1/2:ℂ) := by
  rw [map_div₀,map_one,map_ofNat]

theorem newtonRealDirection_real {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    NewtonDirectionReal (newtonRealDirection p) := by
  unfold NewtonDirectionReal newtonRealDirection
  rw [newtonReflectDirection_smul,conj_half,newtonReflectDirection_add,newtonReflectDirection_reflect,add_comm]

theorem newtonRealAverage_real {s : ℝ} (f : NewtonAnalytic s) :
    NewtonStripReal (newtonRealAverage f) := by
  unfold NewtonStripReal newtonRealAverage
  rw [newtonReflect_smul,conj_half,newtonReflect_add,newtonReflect_involutive,add_comm]

private theorem norm_half : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num [norm_div]

private theorem midpoint_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x y : V) {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    ‖(1/2:ℂ) • (x+y)‖ ≤ C := by
  refine (norm_smul_le _ _).trans ?_
  rw [norm_half]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy)) (by norm_num)).trans_eq (by ring)

theorem newtonRealDirection_size {s : ℝ} (p : NewtonDirections (NewtonAnalytic s)) :
    newtonDirectionSize (newtonRealDirection p) ≤ newtonDirectionSize p := by
  have h := (newtonDirectionSize_le p _).1 le_rfl
  have hx := (newtonDirectionSize_le (newtonReflectDirection p) _).1
    ((newtonReflectDirection_size p).le)
  exact (newtonDirectionSize_le _ _).2
    ⟨midpoint_norm p.1.val (newtonReflectDirection p).1.val h.1 hx.1,
      midpoint_norm p.2.1.val (newtonReflectDirection p).2.1.val h.2.1 hx.2.1,
      midpoint_norm p.2.2.1.val (newtonReflectDirection p).2.2.1.val h.2.2.1 hx.2.2.1,
      midpoint_norm p.2.2.2.1 (newtonReflectDirection p).2.2.2.1 h.2.2.2.1 hx.2.2.2.1,
      midpoint_norm p.2.2.2.2 (newtonReflectDirection p).2.2.2.2 h.2.2.2.2 hx.2.2.2.2⟩

theorem newtonRealAverage_norm {s : ℝ} (f : NewtonAnalytic s) : ‖(newtonRealAverage f).val‖ ≤ ‖f.val‖ :=
  midpoint_norm f.val (newtonReflect f).val le_rfl (newtonReflect_norm f).le

structure NewtonRealCoefficients {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s)) : Prop where
  U : NewtonStripReal B.U
  T : NewtonStripReal B.T
  D : NewtonStripReal B.D
  fm : NewtonStripReal B.fm
  fv : NewtonStripReal B.fv
  sm : NewtonStripReal B.sm
  sv : NewtonStripReal B.sv
  tm : NewtonStripReal B.tm
  tv : NewtonStripReal B.tv
  fastRhs : NewtonStripReal B.fastRhs
  slowRhs : NewtonStripReal B.slowRhs
  tangentRhs : NewtonStripReal B.tangentRhs

theorem reflect_newtonFast {s : ℝ} (α : ℝ) {Λ : NewtonAnalytic s}
    (hΛ : NewtonStripReal Λ) (x : NewtonAnalytic s) :
    newtonReflect (newtonFast α Λ x) = newtonFast α Λ (newtonReflect x) := by
  change newtonReflect (Λ*x-newtonShiftAlg s α x) = Λ*newtonReflect x-newtonShiftAlg s α (newtonReflect x)
  change newtonReflect Λ = Λ at hΛ
  simp only [newtonReflect_sub,newtonReflect_mul,newtonReflect_shift,hΛ]

set_option maxHeartbeats 1500000 in
theorem newton_top_rows_reflect {s α : ℝ} {B : CoupledNewtonData (NewtonAnalytic s)}
    {Λ : NewtonAnalytic s} (hΛ : NewtonStripReal Λ) (hB : NewtonRealCoefficients B)
    {p : NewtonDirections (NewtonAnalytic s)}
    (h : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology s α) p) :
    B.NewtonTopRows (newtonFast α Λ) (newtonCohomology s α) (newtonReflectDirection p) := by
  obtain ⟨hf,hs,ht⟩ := h
  have hff := congrArg newtonReflect hf
  have hss := congrArg newtonReflect hs
  have htt := congrArg newtonReflect ht
  simp only [newtonReflect_add,newtonReflect_smul,reflect_newtonFast α hΛ,(show newtonReflect B.fm = B.fm from hB.fm),(show newtonReflect B.fv = B.fv from hB.fv),(show newtonReflect B.fastRhs = B.fastRhs from hB.fastRhs)] at hff
  simp only [newtonReflect_add,newtonReflect_smul,newtonReflect_mul,newtonReflect_cohomology,
    (show newtonReflect B.D = B.D from hB.D),(show newtonReflect B.sm = B.sm from hB.sm),(show newtonReflect B.sv = B.sv from hB.sv),(show newtonReflect B.slowRhs = B.slowRhs from hB.slowRhs)] at hss
  simp only [newtonReflect_add,newtonReflect_smul,newtonReflect_mul,newtonReflect_cohomology,
    (show newtonReflect B.U = B.U from hB.U),(show newtonReflect B.T = B.T from hB.T),(show newtonReflect B.tm = B.tm from hB.tm),(show newtonReflect B.tv = B.tv from hB.tv),(show newtonReflect B.tangentRhs = B.tangentRhs from hB.tangentRhs)] at htt
  exact ⟨hff,hss,htt⟩

/-- The three retained rows, jointly as one linear map. This avoids
a change of gauges when averaging a solution with its reflection. -/
def newtonTopLinear {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s) :
    NewtonDirections (NewtonAnalytic s) →ₗ[ℂ] NewtonAnalyticVector s :=
  let m := newtonDirHeightParameter s
  let v := newtonDirAngleParameter s
  let x := newtonDirFast s
  let y := newtonDirSlow s
  let t := newtonDirPhase s
  (F.comp x + m.smulRight B.fm + v.smulRight B.fv).prod
    ((C.comp y + (LinearMap.mulLeft ℂ B.D).comp x + m.smulRight B.sm + v.smulRight B.sv).prod
      (C.comp t + (LinearMap.mulLeft ℂ B.U).comp x + (LinearMap.mulLeft ℂ B.T).comp y +
        m.smulRight B.tm + v.smulRight B.tv))

theorem newtonTopLinear_rows {s : ℝ} (B : CoupledNewtonData (NewtonAnalytic s))
    (F C : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s) (p : NewtonDirections (NewtonAnalytic s)) :
    B.NewtonTopRows F C p ↔ newtonTopLinear B F C p = (B.fastRhs,B.slowRhs,B.tangentRhs) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun x : NewtonAnalyticVector s => x.2.1) h,
      congrArg (fun x : NewtonAnalyticVector s => x.2.2) h⟩

private theorem midpoint_self {V : Type*} [AddCommMonoid V] [Module ℂ V] (a : V) :
    (1/2:ℂ) • (a+a) = a := by
  rw [← two_smul ℂ a,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- A complex solution of the actual linear Newton equations can be
replaced by a real one, without increasing either correction norm.
This uses conjugation equivariance of the log response and the
actual normalized mean, and keeps both real physical parameters. -/
theorem newton_real_correction {T H S α : ℝ} (hS : 0 < S) (hSH : S ≤ H)
    {B : CoupledNewtonData (NewtonAnalytic T)} {Λ : NewtonAnalytic T}
    (hB : NewtonRealCoefficients B) (hΛ : NewtonStripReal Λ)
    (J : NewtonDirections (NewtonAnalytic T) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ p, J (newtonReflectDirection p) = newtonReflect (J p))
    {g : NewtonAnalytic H} (hg : NewtonStripReal g)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic S)
    (htop : B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p)
    (hmean : newtonMean hS η = 0)
    (hscale : newtonCohomology S α η + newtonRestrict hSH (J p) = newtonRestrict hSH g) :
    let p' := newtonRealDirection p
    let η' := newtonRealAverage η
    NewtonDirectionReal p' ∧ NewtonStripReal η' ∧
      B.NewtonTopRows (newtonFast α Λ) (newtonCohomology T α) p' ∧
      newtonMean hS η' = 0 ∧
      newtonCohomology S α η' + newtonRestrict hSH (J p') = newtonRestrict hSH g ∧
      newtonDirectionSize p' ≤ newtonDirectionSize p ∧ ‖η'.val‖ ≤ ‖η.val‖ := by
  have htopR := newton_top_rows_reflect hΛ hB htop
  change newtonReflect g = g at hg
  have hscaleR := congrArg newtonReflect hscale
  simp only [newtonReflect_add,newtonReflect_cohomology,newtonReflect_restrict,← hJ,hg] at hscaleR
  have hmeanR := newtonReflect_mean hS η
  rw [hmean,map_zero] at hmeanR
  refine ⟨newtonRealDirection_real p,newtonRealAverage_real η,?_,?_,?_,
    newtonRealDirection_size p,newtonRealAverage_norm η⟩
  · have eq₁ := (newtonTopLinear_rows _ _ _ _).1 htop
    have eq₂ := (newtonTopLinear_rows _ _ _ _).1 htopR
    apply (newtonTopLinear_rows _ _ _ _).2
    rw [newtonRealDirection,map_smul,map_add,eq₁,eq₂,midpoint_self]
  · rw [newtonRealAverage,map_smul,map_add,hmean,hmeanR,add_zero,smul_zero]
  · simp only [newtonRealDirection,newtonRealAverage,map_smul,map_add]
    rw [← smul_add,show newtonCohomology S α η + newtonCohomology S α (newtonReflect η) +
        (newtonRestrict hSH (J p)+newtonRestrict hSH (J (newtonReflectDirection p))) =
        (newtonCohomology S α η+newtonRestrict hSH (J p))+
        (newtonCohomology S α (newtonReflect η)+newtonRestrict hSH (J (newtonReflectDirection p))) by abel,
      hscale,hscaleR,midpoint_self]

#print axioms realDirection_parameters
#print axioms newtonRealDirection_size
#print axioms newton_real_correction

end
end CoupledNewtonData
end BasinCrisis
