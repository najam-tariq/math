import NT.DynamicalSystems.BasinCrisis.NewtonGaugeUniformMeshInput
import NT.DynamicalSystems.BasinCrisis.PhysicalNewtonDifferential
import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function
open scoped Topology ComplexConjugate
noncomputable section

/-- One real sine or cosine mode in the five lifted variables.
The integer frequencies give both phase and horizontal periods;
the output direction is arbitrary. -/
structure NewtonFourierMode where
  wave : Fin 5 → ℤ
  cosine : Bool
  direction : ℝ × ℝ × ℝ

def modeComplexCoordinate : Fin 5 → NewtonParameterizedState →L[ℂ] ℂ :=
  let base := ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ)
  let center := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  let param := ContinuousLinearMap.snd ℂ NewtonFrameVec (ℂ × ℂ)
  ![((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp base),
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (center.comp base)),
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (center.comp base)),
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp param),
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp param)]

theorem modeComplexCoordinate_apply (i : Fin 5) (p : NewtonParameterizedState) :
    modeComplexCoordinate i p=newtonAmbientCoord p i := by
  fin_cases i <;> rfl

def modeRealCoordinate : Fin 5 → PhysicalSheetInput →L[ℝ] ℝ :=
  let base := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let center := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp base
  let param := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp base
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  ![fst.comp center,ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ,snd.comp center,
    fst.comp param,snd.comp param]

theorem modeComplexCoordinate_of_physical (i : Fin 5) (p : PhysicalSheetInput) :
    modeComplexCoordinate i (physicalInputNewton p)=(modeRealCoordinate i p:ℂ) := by
  fin_cases i <;> rfl

def modeComplexArgument (w : Fin 5 → ℤ) : NewtonParameterizedState →L[ℂ] ℂ :=
  (2*(Real.pi:ℂ)) • ∑ i : Fin 5, (w i:ℂ) • modeComplexCoordinate i

def modeRealArgument (w : Fin 5 → ℤ) : PhysicalSheetInput →L[ℝ] ℝ :=
  (2*Real.pi) • ∑ i : Fin 5, (w i:ℝ) • modeRealCoordinate i

theorem modeComplexArgument_of_physical (w : Fin 5 → ℤ) (p : PhysicalSheetInput) :
    modeComplexArgument w (physicalInputNewton p)=(modeRealArgument w p:ℂ) := by
  unfold modeComplexArgument modeRealArgument
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    modeComplexCoordinate_of_physical,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,
    Complex.ofReal_intCast]

private theorem modeComplexCoordinate_deck (i : Fin 5) :
    modeComplexCoordinate i newtonAmbientDeck=if i=0 then 1 else 0 := by
  fin_cases i <;> norm_num [modeComplexCoordinate,newtonAmbientDeck,newtonTangentUnit]

def newtonFastDeck : NewtonParameterizedState := ((0,1,0),0,0)

private theorem modeComplexCoordinate_fastDeck (i : Fin 5) :
    modeComplexCoordinate i newtonFastDeck=if i=1 then 1 else 0 := by
  fin_cases i <;> norm_num [modeComplexCoordinate,newtonFastDeck]

private theorem modeComplexArgument_deck (w : Fin 5→ℤ) :
    modeComplexArgument w newtonAmbientDeck=gaugeCircleFrequency*(w 0:ℂ) := by
  simp [modeComplexArgument,gaugeCircleFrequency,ContinuousLinearMap.sum_apply,
    modeComplexCoordinate_deck,smul_eq_mul,Fin.sum_univ_five]

private theorem modeComplexArgument_fastDeck (w : Fin 5→ℤ) :
    modeComplexArgument w newtonFastDeck=gaugeCircleFrequency*(w 1:ℂ) := by
  simp [modeComplexArgument,gaugeCircleFrequency,ContinuousLinearMap.sum_apply,
    modeComplexCoordinate_fastDeck,smul_eq_mul,Fin.sum_univ_five]

private theorem modeComplexArgument_star (w : Fin 5→ℤ) (p : NewtonParameterizedState) :
    modeComplexArgument w (star p)=star (modeComplexArgument w p) := by
  have h (i : Fin 5) : modeComplexCoordinate i (star p)=star (modeComplexCoordinate i p) := by
    fin_cases i <;> rfl
  unfold modeComplexArgument
  simp [ContinuousLinearMap.sum_apply,smul_eq_mul,h,Complex.star_def,map_mul]

def NewtonFourierMode.complex (u : NewtonFourierMode) (p : NewtonParameterizedState) :
    NewtonFrameVec :=
  (if u.cosine then Complex.cos (modeComplexArgument u.wave p)
    else Complex.sin (modeComplexArgument u.wave p)) •
    ((u.direction.1:ℂ),(u.direction.2.1:ℂ),(u.direction.2.2:ℂ))

/-- Output order on the real physical lift is fast, phase, height. -/
def NewtonFourierMode.physical (u : NewtonFourierMode) (p : PhysicalSheetInput) : LiftState :=
  (if u.cosine then Real.cos (modeRealArgument u.wave p)
    else Real.sin (modeRealArgument u.wave p)) •
    (u.direction.2.1,u.direction.1,u.direction.2.2)

theorem NewtonFourierMode.complex_analytic (u : NewtonFourierMode) : AnalyticOnNhd ℂ u.complex univ := by
  intro p _
  let L := modeComplexArgument u.wave
  let v : NewtonFrameVec := ((u.direction.1:ℂ),(u.direction.2.1:ℂ),(u.direction.2.2:ℂ))
  let f : ℂ→ℂ := if u.cosine then Complex.cos else Complex.sin
  have hf : AnalyticAt ℂ f (L p) := by
    by_cases h : u.cosine=true
    · simp only [f,h,if_true]
      exact Complex.analyticOnNhd_cos _ (mem_univ _)
    · simp only [f,h,if_false]
      exact Complex.analyticOnNhd_sin _ (mem_univ _)
  have he : u.complex = fun x => f (L x) • v := by
    funext x
    by_cases h : u.cosine=true <;> simp [NewtonFourierMode.complex,f,L,v,h]
  rw [he]
  exact (hf.comp (L.analyticAt p)).smul analyticAt_const

theorem NewtonFourierMode.complex_deck (u : NewtonFourierMode) (p : NewtonParameterizedState) :
    u.complex (p+newtonAmbientDeck)=u.complex p := by
  unfold NewtonFourierMode.complex
  rw [map_add,modeComplexArgument_deck]
  simp only [gaugeCircleFrequency,mul_comm (2*(Real.pi:ℂ)),Complex.sin_add_int_mul_two_pi,
    Complex.cos_add_int_mul_two_pi]

theorem NewtonFourierMode.complex_fast_deck (u : NewtonFourierMode) (p : NewtonParameterizedState) :
    u.complex (p+newtonFastDeck)=u.complex p := by
  unfold NewtonFourierMode.complex
  rw [map_add,modeComplexArgument_fastDeck]
  simp only [gaugeCircleFrequency,mul_comm (2*(Real.pi:ℂ)),Complex.sin_add_int_mul_two_pi,
    Complex.cos_add_int_mul_two_pi]

theorem NewtonFourierMode.complex_real (u : NewtonFourierMode) (p : NewtonParameterizedState) :
    u.complex (star p)=star (u.complex p) := by
  unfold NewtonFourierMode.complex
  rw [modeComplexArgument_star,star_smul]
  cases h : u.cosine <;>
    simp [h,Complex.star_def,←Complex.sin_conj,←Complex.cos_conj,Prod.star_def]

theorem NewtonFourierMode.physical_eq_read (u : NewtonFourierMode) (p : PhysicalSheetInput) :
    physicalReadNewton (u.complex (physicalInputNewton p))=u.physical p := by
  unfold NewtonFourierMode.complex NewtonFourierMode.physical
  rw [modeComplexArgument_of_physical]
  cases h : u.cosine <;>
    simp [h,←Complex.ofReal_cos,←Complex.ofReal_sin,physicalReadNewton,Prod.smul_mk,
      smul_eq_mul,←Complex.ofReal_mul]

private theorem real_trig_iterated_abs_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n Real.sin x|≤1 ∧ |iteratedDeriv n Real.cos x|≤1 := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ⟨Real.abs_sin_le_one x,Real.abs_cos_le_one x⟩
  | succ n ih =>
    rw [Real.iteratedDeriv_add_one_sin,Real.iteratedDeriv_add_one_cos,Pi.neg_apply,abs_neg]
    exact ⟨ih.2,ih.1⟩

def NewtonFourierMode.realJetBudget (u : NewtonFourierMode) : ℝ :=
  ‖(u.direction.2.1,u.direction.1,u.direction.2.2)‖ * (max 1 ‖modeRealArgument u.wave‖)^4

theorem NewtonFourierMode.realJetBudget_nonneg (u : NewtonFourierMode) : 0≤u.realJetBudget := by
  unfold NewtonFourierMode.realJetBudget
  exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

theorem NewtonFourierMode.physical_contDiff (u : NewtonFourierMode) (j : WithTop ℕ∞) :
    ContDiff ℝ j u.physical := by
  let f : ℝ→ℝ := if u.cosine then Real.cos else Real.sin
  let L := modeRealArgument u.wave
  let v : LiftState := (u.direction.2.1,u.direction.1,u.direction.2.2)
  have hf : ContDiff ℝ j f := by
    by_cases h : u.cosine=true
    · simp only [f,h,if_true]; exact Real.contDiff_cos
    · simp only [f,h,if_false]; exact Real.contDiff_sin
  have he : u.physical=fun p => f (L p) • v := by
    funext p
    by_cases h : u.cosine=true <;> simp [NewtonFourierMode.physical,f,L,v,h]
  rw [he]
  exact (hf.comp L.contDiff).smul contDiff_const

theorem NewtonFourierMode.physical_jet_bound (u : NewtonFourierMode) :
    UniformChartJets u.physical 4 u.realJetBudget := by
  intro p j hj
  let f : ℝ→ℝ := if u.cosine then Real.cos else Real.sin
  let L := modeRealArgument u.wave
  let v : LiftState := (u.direction.2.1,u.direction.1,u.direction.2.2)
  let P := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hP : ‖P‖≤‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖x • v‖≤‖v‖*‖x‖
    rw [norm_smul,mul_comm]
  have hf : ContDiff ℝ 4 f := by
    cases h : u.cosine <;> simp only [f,h,↓reduceIte,Bool.false_eq_true] <;> fun_prop
  have h1 (x : ℝ) : ‖iteratedFDeriv ℝ j f x‖≤1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    cases h : u.cosine
    · simpa [f,h] using (real_trig_iterated_abs_le j x).1
    · simpa [f,h] using (real_trig_iterated_abs_le j x).2
  have hj' : (j:WithTop ℕ∞)≤4 := by exact_mod_cast hj
  have hL : ‖iteratedFDeriv ℝ j (f ∘ L) p‖ ≤ (max 1 ‖L‖)^4 := by
    rw [L.iteratedFDeriv_comp_right hf p hj']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact ((mul_le_mul_of_nonneg_right (h1 (L p)) (pow_nonneg (norm_nonneg _) _)).trans_eq
      (one_mul _)).trans ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj))
  have he : u.physical = P ∘ (f ∘ L) := by
    funext x
    unfold P f L v NewtonFourierMode.physical
    cases h : u.cosine <;> simp [h]
  rw [he]
  change ‖iteratedFDeriv ℝ j (P ∘ (f ∘ L)) p‖≤‖v‖*(max 1 ‖L‖)^4
  exact (P.norm_iteratedFDeriv_comp_left ((hf.comp L.contDiff).contDiffAt (x:=p)) hj').trans
    (mul_le_mul hP hL (norm_nonneg _) (norm_nonneg _))

#print axioms NewtonFourierMode.complex_deck
#print axioms NewtonFourierMode.complex_fast_deck
#print axioms NewtonFourierMode.complex_real
#print axioms NewtonFourierMode.physical_eq_read
#print axioms NewtonFourierMode.physical_jet_bound

end
end CoupledNewtonData
end BasinCrisis
