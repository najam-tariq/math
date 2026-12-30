import NT.DynamicalSystems.AutonomousAttractor.BaseSineTransversality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace AutonomousStrange

open Set Function
open scoped Topology
noncomputable section

namespace BaseProjective

abbrev Small := {t : ℝ // |t| < 1}
abbrev Pos := {a : ℝ // 0<a}
abbrev Torus := UnitAddCircle × UnitAddCircle
abbrev Parameter := ℝ × Pos × ℝ

def opposite (t : Small) : Small := ⟨-t.1,by simpa using t.2⟩

@[simp] theorem opposite_twice (t : Small) : opposite (opposite t)=t :=
  Subtype.ext (neg_neg _)

def mobiusValue (t : ℝ) (z : ℂ) : ℂ := (z+(t:ℂ))/((t:ℂ)*z+1)

theorem mobius_den_ne (t : Small) (z : Circle) : (t.1:ℂ)*(z:ℂ)+1≠0 := by
  intro h
  have hE : (t.1:ℂ)*(z:ℂ) = -1 := eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm hE
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one,norm_neg,norm_one] at hn
  exact t.2.ne hn

theorem mobius_norm (t : Small) (z : Circle) : ‖mobiusValue t.1 z‖=1 := by
  have hd := mobius_den_ne t z
  have hz := Circle.normSq_coe z
  have h : Complex.normSq ((z:ℂ)+(t.1:ℂ)) = Complex.normSq ((t.1:ℂ)*(z:ℂ)+1) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,zero_mul,
      sub_zero,add_zero] at hz ⊢
    have hmul := congrArg (fun q : ℝ => t.1^2*q) hz
    nlinarith only [hz,hmul]
  have hn : Complex.normSq (mobiusValue t.1 z)=1 := by
    rw [mobiusValue,Complex.normSq_div,h,div_self (Complex.normSq_pos.mpr hd).ne']
  rw [Complex.normSq_eq_norm_sq] at hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hn.trans (one_pow _).symm) with h1|h1
  · exact h1
  · exfalso
    linarith only [h1,norm_nonneg (mobiusValue t.1 z)]

def mobius (t : Small) (z : Circle) : Circle :=
  ⟨mobiusValue t.1 z,mem_sphere_zero_iff_norm.mpr (mobius_norm t z)⟩

@[simp] theorem mobius_coe (t : Small) (z : Circle) :
    (mobius t z:ℂ) = mobiusValue t.1 z := rfl

theorem mobius_cancel (t : Small) (z : Circle) : mobius (opposite t) (mobius t z)=z := by
  apply Subtype.ext
  let a : ℂ := t.1
  let w : ℂ := z
  have hd : a*w+1≠0 := mobius_den_ne t z
  have ha : a^2≠1 := by
    have hh : t.1^2 < 1 := by
      rw [← sq_abs]
      nlinarith only [mul_pos (sub_pos.mpr t.2) (show 0<1+|t.1| by positivity)]
    intro h
    change ((t.1:ℂ)^2=1) at h
    have hh' : t.1^2=1 := by exact_mod_cast h
    exact hh.ne hh'
  have hA : 1-a^2≠0 := sub_ne_zero.mpr ha.symm
  change mobiusValue (-t.1) (mobiusValue t.1 z)=w
  simp only [mobiusValue,Complex.ofReal_neg]
  change ((w+a)/(a*w+1)+(-a))/((-a)*((w+a)/(a*w+1))+1)=w
  have hd' : 1+w*a≠0 := by simpa [add_comm,mul_comm] using hd
  rw [show (w+a)/(a*w+1)+(-a)=(1-a^2)*w/(a*w+1) by
        apply (eq_div_iff hd).2
        rw [add_mul,div_mul_cancel₀ _ hd]
        ring,
      show (-a)*((w+a)/(a*w+1))+1=(1-a^2)/(a*w+1) by
        apply (eq_div_iff hd).2
        rw [add_mul,mul_assoc,div_mul_cancel₀ _ hd]
        ring]
  field_simp [hd,hd',hA]

theorem continuous_mobius : Continuous (fun p : Small×Circle => mobius p.1 p.2) := by
  have ht : Continuous (fun p : Small×Circle => (p.1.1:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous (fun p : Small×Circle => (p.2:ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((hz.add ht).div ((ht.mul hz).add continuous_const)
    (fun p => mobius_den_ne p.1 p.2)).subtype_mk _

def mobiusHomeomorph (t : Small) : Circle ≃ₜ Circle where
  toFun := mobius t
  invFun := mobius (opposite t)
  left_inv := mobius_cancel t
  right_inv := fun z => by simpa only [opposite_twice] using mobius_cancel (opposite t) z
  continuous_toFun := continuous_mobius.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_mobius.comp (continuous_const.prodMk continuous_id)

def stretchParameter (a : Pos) : Small :=
  ⟨(1-a.1^2)/(1+a.1^2),by
    have ha : 0<a.1^2 := sq_pos_of_pos a.2
    rw [abs_lt]
    constructor
    · apply (lt_div_iff₀ (by positivity : 0<1+a.1^2)).mpr
      linarith
    · apply (div_lt_iff₀ (by positivity : 0<1+a.1^2)).mpr
      linarith⟩

theorem continuous_stretchParameter : Continuous stretchParameter := by
  have h : Continuous (fun a : Pos => (1-a.1^2)/(1+a.1^2)) :=
    (continuous_const.sub (continuous_subtype_val.pow _)).div
      (continuous_const.add (continuous_subtype_val.pow _)) (fun a => by positivity)
  exact h.subtype_mk _

def phaseCircle : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def stretch (a : Pos) : UnitAddCircle ≃ₜ UnitAddCircle :=
  phaseCircle.trans ((mobiusHomeomorph (stretchParameter a)).trans phaseCircle.symm)

theorem continuous_stretch : Continuous (fun p : Pos×UnitAddCircle => stretch p.1 p.2) :=
  phaseCircle.symm.continuous.comp (continuous_mobius.comp
    ((continuous_stretchParameter.comp continuous_fst).prodMk (phaseCircle.continuous.comp continuous_snd)))

theorem continuous_stretch_inv : Continuous (fun p : Pos×UnitAddCircle => (stretch p.1).symm p.2) := by
  have hOpp : Continuous (fun a : Small => opposite a) :=
    continuous_subtype_val.neg.subtype_mk _
  exact phaseCircle.symm.continuous.comp (continuous_mobius.comp
    (((hOpp.comp continuous_stretchParameter).comp continuous_fst).prodMk
      (phaseCircle.continuous.comp continuous_snd)))

def runForward (p : Parameter) (z : Torus) : Torus :=
  (z.1+(p.1:UnitAddCircle), stretch p.2.1 z.2 + BaseSine.forcing z.1 + (p.2.2:UnitAddCircle))

def runBackward (p : Parameter) (z : Torus) : Torus :=
  let θ := z.1-(p.1:UnitAddCircle)
  (θ,(stretch p.2.1).symm (z.2-(p.2.2:UnitAddCircle)-BaseSine.forcing θ))

theorem continuous_forcing : Continuous BaseSine.forcing := by
  obtain ⟨L,hL⟩ := circleTest_lipschitz true
  exact (AddCircle.continuous_mk' 1).comp hL.continuous

theorem runForward_continuous : Continuous (uncurry runForward) := by
  have hCoe := AddCircle.continuous_mk' (1:ℝ)
  exact (continuous_snd.fst.add (hCoe.comp continuous_fst.fst)).prodMk
    (((continuous_stretch.comp (continuous_fst.snd.fst.prodMk continuous_snd.snd)).add
      (continuous_forcing.comp continuous_snd.fst)).add (hCoe.comp continuous_fst.snd.snd))

theorem runBackward_continuous : Continuous (uncurry runBackward) := by
  let θ (q : Parameter×Torus) := q.2.1-(q.1.1:UnitAddCircle)
  let y (q : Parameter×Torus) := q.2.2-(q.1.2.2:UnitAddCircle)-BaseSine.forcing (θ q)
  have hCoe := AddCircle.continuous_mk' (1:ℝ)
  have hθ : Continuous θ := continuous_snd.fst.sub (hCoe.comp continuous_fst.fst)
  have hy : Continuous y :=
    (continuous_snd.snd.sub (hCoe.comp continuous_fst.snd.snd)).sub
      (continuous_forcing.comp hθ)
  have ha : Continuous (fun q : Parameter×Torus => q.1.2.1) := continuous_fst.snd.fst
  have h2 : Continuous ((fun r : Pos×UnitAddCircle => (stretch r.1).symm r.2) ∘
      fun q : Parameter×Torus => (q.1.2.1,y q)) :=
    continuous_stretch_inv.comp (ha.prodMk hy)
  change Continuous (fun q : Parameter×Torus => (θ q,(stretch q.1.2.1).symm (y q)))
  exact hθ.prodMk h2

/-- The manuscript's base return as a global homeomorphism of the torus.
The Möbius representation covers the exceptional tangent chart point. -/
def baseReturn (p : Parameter) : Torus ≃ₜ Torus where
  toFun := runForward p
  invFun := runBackward p
  left_inv := by intro z; simp [runForward,runBackward]
  right_inv := by intro z; simp [runForward,runBackward,sub_add_cancel]
  continuous_toFun := runForward_continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := runBackward_continuous.comp (continuous_const.prodMk continuous_id)

theorem baseReturn_phase (p : Parameter) (z : Torus) :
    (baseReturn p z).1=z.1+(p.1:UnitAddCircle) := rfl

#print axioms mobius_cancel
#print axioms baseReturn
#print axioms runForward_continuous
#print axioms runBackward_continuous

end BaseProjective
end
end AutonomousStrange
