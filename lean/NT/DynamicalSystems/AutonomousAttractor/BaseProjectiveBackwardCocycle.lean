import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberRates

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

/-- Exact inverse of the plane matrix at the given section phase. -/
def planeUnstep (p : Parameter) (θ : UnitAddCircle) (v : ℂ) : ℂ :=
  let u := (Circle.exp (twistAngle p θ):ℂ)⁻¹*v
  ⟨p.2.1.1*u.re,p.2.1.1⁻¹*u.im⟩

theorem planeUnstep_step (p : Parameter) (θ : UnitAddCircle) (v : ℂ) :
    planeUnstep p θ (planeStep p θ v)=v := by
  have ha : p.2.1.1≠0 := p.2.1.2.ne'
  have hr := (Circle.exp (twistAngle p θ)).coe_ne_zero
  unfold planeUnstep planeStep
  rw [← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  apply Complex.ext <;> simp [planeStretch,← mul_assoc,ha]

theorem planeStep_unstep (p : Parameter) (θ : UnitAddCircle) (v : ℂ) :
    planeStep p θ (planeUnstep p θ v)=v := by
  have ha : p.2.1.1≠0 := p.2.1.2.ne'
  have hr := (Circle.exp (twistAngle p θ)).coe_ne_zero
  have he : planeStretch p.2.1 (planeUnstep p θ v)=
      (Circle.exp (twistAngle p θ):ℂ)⁻¹*v := by
    apply Complex.ext <;> simp [planeStretch,planeUnstep,← mul_assoc,ha]
  rw [planeStep,he,← mul_assoc,mul_inv_cancel₀ hr,one_mul]

theorem planeUnstep_ne (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0) :
    planeUnstep p θ v≠0 := by
  intro h
  have he := planeStep_unstep p θ v
  rw [h] at he
  have hz : planeStretch p.2.1 0=0 := by
    apply Complex.ext <;> simp [planeStretch]
  exact hv (by simpa only [planeStep,hz,mul_zero] using he.symm)

theorem continuous_planeUnstep_phase (p : Parameter) :
    Continuous (fun z : UnitAddCircle × ℂ => planeUnstep p z.1 z.2) := by
  obtain ⟨K,hK⟩ := circleTest_lipschitz true
  have hAngle : Continuous (twistAngle p) := continuous_const.mul (hK.continuous.add continuous_const)
  have hRot : Continuous (fun θ => (Circle.exp (twistAngle p θ):ℂ)⁻¹) :=
    (continuous_subtype_val.comp (Circle.exp.continuous.comp hAngle)).inv₀
      (fun x => (Circle.exp (twistAngle p x)).coe_ne_zero)
  let u (z : UnitAddCircle × ℂ) := (Circle.exp (twistAngle p z.1):ℂ)⁻¹*z.2
  have hu : Continuous u := (hRot.comp continuous_fst).mul continuous_snd
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul (Complex.continuous_re.comp hu)).prodMk
      (continuous_const.mul (Complex.continuous_im.comp hu)))

theorem wedge_unstep (p : Parameter) (θ : UnitAddCircle) (v w : ℂ) :
    wedge (planeUnstep p θ v) (planeUnstep p θ w)=wedge v w := by
  have h := wedge_step p θ (planeUnstep p θ v) (planeUnstep p θ w)
  simpa only [planeStep_unstep] using h.symm

def backPhaseOrbit (p : Parameter) (θ : UnitAddCircle) (n : ℕ) : UnitAddCircle :=
  θ-n • (p.1:UnitAddCircle)

def planeBackOrbit (p : Parameter) (θ : UnitAddCircle) (v : ℂ) : ℕ→ℂ
  | 0 => v
  | n+1 => planeUnstep p (backPhaseOrbit p θ (n+1)) (planeBackOrbit p θ v n)

theorem planeBackOrbit_ne (p : Parameter) (θ : UnitAddCircle) {v : ℂ} (hv : v≠0) (n : ℕ) :
    planeBackOrbit p θ v n≠0 := by
  induction n with
  | zero => exact hv
  | succ n ih => exact planeUnstep_ne _ _ ih

theorem wedge_backOrbit (p : Parameter) (θ : UnitAddCircle) (v w : ℂ) (n : ℕ) :
    wedge (planeBackOrbit p θ v n) (planeBackOrbit p θ w n)=wedge v w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planeBackOrbit,planeBackOrbit,wedge_unstep,ih]

theorem planeOrbit_shift_planeStep (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (n : ℕ) :
    planeOrbit p (θ+(p.1:UnitAddCircle)) (planeStep p θ v) n=planeOrbit p θ v (n+1) := by
  induction n with
  | zero => simp only [planeOrbit,phaseOrbit,zero_nsmul,add_zero]
  | succ n ih =>
    rw [planeOrbit,ih,planeOrbit]
    congr 1
    simp only [phaseOrbit,succ_nsmul]
    abel

theorem planeBackOrbit_shift_planeStep (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (n : ℕ) :
    planeBackOrbit p (θ+(p.1:UnitAddCircle)) (planeStep p θ v) (n+1)=planeBackOrbit p θ v n := by
  induction n with
  | zero =>
    simp only [zero_add,planeBackOrbit,backPhaseOrbit,one_nsmul,add_sub_cancel_right,planeUnstep_step]
  | succ n ih =>
    rw [planeBackOrbit,ih,planeBackOrbit]
    congr 1
    simp only [backPhaseOrbit,succ_nsmul]
    abel

theorem continuous_planeBackOrbit (p : Parameter) (n : ℕ) :
    Continuous (fun z : UnitAddCircle × ℂ => planeBackOrbit p z.1 z.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have hp : Continuous (fun z : UnitAddCircle × ℂ => backPhaseOrbit p z.1 (n+1)) :=
      continuous_fst.sub continuous_const
    have hPair : Continuous (fun z : UnitAddCircle × ℂ =>
        (backPhaseOrbit p z.1 (n+1),planeBackOrbit p z.1 z.2 n)) := hp.prodMk ih
    have he : (fun z : UnitAddCircle × ℂ => planeBackOrbit p z.1 z.2 (n+1)) =
        (fun v : UnitAddCircle × ℂ => planeUnstep p v.1 v.2) ∘
        (fun z => (backPhaseOrbit p z.1 (n+1),planeBackOrbit p z.1 z.2 n)) :=
      funext (fun _ => rfl)
    rw [he]
    exact (continuous_planeUnstep_phase p).comp hPair

theorem continuous_planeOrbit (p : Parameter) (n : ℕ) :
    Continuous (fun z : UnitAddCircle × ℂ => planeOrbit p z.1 z.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have hp : Continuous (fun z : UnitAddCircle × ℂ => phaseOrbit p z.1 n) :=
      continuous_fst.add continuous_const
    have hPair : Continuous (fun z : UnitAddCircle × ℂ =>
        (phaseOrbit p z.1 n,planeOrbit p z.1 z.2 n)) := hp.prodMk ih
    have he : (fun z : UnitAddCircle × ℂ => planeOrbit p z.1 z.2 (n+1)) =
        (fun v : UnitAddCircle × ℂ => planeStep p v.1 v.2) ∘
        (fun z => (phaseOrbit p z.1 n,planeOrbit p z.1 z.2 n)) :=
      funext (fun _ => rfl)
    rw [he]
    exact (continuous_planeStep_phase p).comp hPair

theorem planeUnstep_real_mul (p : Parameter) (θ : UnitAddCircle) (c : ℝ) (v : ℂ) :
    planeUnstep p θ ((c:ℂ)*v)=(c:ℂ)*planeUnstep p θ v := by
  have he : (Circle.exp (twistAngle p θ):ℂ)⁻¹*((c:ℂ)*v) =
      (c:ℂ)*((Circle.exp (twistAngle p θ):ℂ)⁻¹*v) := by ring
  unfold planeUnstep
  rw [he]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] <;> ring

theorem planeBackOrbit_real_mul (p : Parameter) (θ : UnitAddCircle) (v : ℂ) (c : ℝ) (n : ℕ) :
    planeBackOrbit p θ ((c:ℂ)*v) n=(c:ℂ)*planeBackOrbit p θ v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planeBackOrbit,ih,planeUnstep_real_mul,planeBackOrbit]

#print axioms planeStep_unstep
#print axioms wedge_backOrbit
#print axioms planeOrbit_shift_planeStep
#print axioms planeBackOrbit_shift_planeStep

end
end AutonomousStrange.BaseProjective
