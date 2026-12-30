import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBackwardCocycle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Separation.CountableSeparatingOn

namespace AutonomousStrange.BaseProjective

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-- A measurable choice of real angle in the half-open fundamental interval. -/
def representativeAngle (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1:ℝ) 0 x : ℝ)

theorem representativeAngle_projects (x : UnitAddCircle) :
    ((representativeAngle x : ℝ):UnitAddCircle)=x :=
  (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply x

theorem measurable_representativeAngle : Measurable representativeAngle :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable

def representativeVector (x : UnitAddCircle) : ℂ :=
  unitVector (representativeAngle x)

theorem representativeVector_ne (x : UnitAddCircle) : representativeVector x≠0 :=
  unitVector_ne _

theorem representativeVector_line (x : UnitAddCircle) :
    circleLine (representativeVector x) (representativeVector_ne x)=x :=
  (circleLine_unitVector _).trans (representativeAngle_projects x)

theorem measurable_representativeVector : Measurable representativeVector :=
  (continuous_subtype_val.comp (Circle.exp.continuous.comp
    (continuous_const.mul continuous_id))).measurable.comp measurable_representativeAngle

theorem wedge_zero_of_circleLine_eq {u v : ℂ} (hu : u≠0) (hv : v≠0)
    (h : circleLine u hu=circleLine v hv) : wedge u v=0 := by
  have he : lineUnit u hu=lineUnit v hv := by rw [← phaseCircle_line,← phaseCircle_line,h]
  have hNorm := lineUnit_chord u v hu hv
  rw [he,sub_self,norm_zero] at hNorm
  have hden : 0<‖u‖*‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hAbs : 2*|wedge u v|=0 := by
    have h₀ := (div_eq_iff hden.ne').mp hNorm.symm
    simpa only [zero_mul] using h₀
  exact abs_eq_zero.mp ((mul_eq_zero.mp hAbs).resolve_left (by norm_num))

theorem exists_real_mul_of_wedge_zero {u v : ℂ} (hv : v≠0) (h : wedge u v=0) :
    ∃ c : ℝ, u=(c:ℂ)*v := by
  unfold wedge at h
  have hw : u.re*v.im=v.re*u.im := (sub_eq_zero.mp h).trans (mul_comm _ _)
  by_cases hr : v.re=0
  · have hi : v.im≠0 := fun him => hv (Complex.ext hr him)
    have hu : u.re=0 := (mul_eq_zero.mp (by rwa [hr,zero_mul] at hw)).resolve_right hi
    refine ⟨u.im/v.im,Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re,hr,hu]
    · simp [Complex.mul_im,hi]
  · refine ⟨u.re/v.re,Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re,hr]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hr).mpr (by rw [mul_comm u.im]; exact hw.symm)

theorem exists_real_mul_representative {v : ℂ} (hv : v≠0) (x : UnitAddCircle)
    (hx : circleLine v hv=x) : ∃ c : ℝ, representativeVector x=(c:ℂ)*v :=
  exists_real_mul_of_wedge_zero hv (wedge_zero_of_circleLine_eq (representativeVector_ne x) hv
    ((representativeVector_line x).trans hx.symm))

theorem abs_wedge_le_two_norm (u v : ℂ) : |wedge u v|≤2*(‖u‖*‖v‖) := by
  unfold wedge
  calc
    _ ≤ |u.re*v.im|+|u.im*v.re| := abs_sub _ _
    _ = |u.re| * |v.im| + |u.im| * |v.re| := by rw [abs_mul,abs_mul]
    _ ≤ ‖u‖*‖v‖+‖u‖*‖v‖ := add_le_add
      (mul_le_mul (Complex.abs_re_le_norm u) (Complex.abs_im_le_norm v) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (Complex.abs_im_le_norm u) (Complex.abs_re_le_norm v) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- Projective contraction to zero, defined through the canonical
measurable unit representative of each line. -/
def DecayingLine (A : UnitAddCircle→ℂ→ℕ→ℂ) (θ φ : UnitAddCircle) : Prop :=
  Tendsto (fun n : ℕ => ‖A θ (representativeVector φ) n‖) atTop (𝓝 0)

theorem decayingLine_measurableSet (A : UnitAddCircle→ℂ→ℕ→ℂ)
    (hA : ∀ n, Continuous (fun z : UnitAddCircle × ℂ => A z.1 z.2 n)) :
    MeasurableSet {q : Torus | DecayingLine A q.1 q.2} := by
  have h (n : ℕ) : Measurable (fun z : Torus => ‖A z.1 (representativeVector z.2) n‖) :=
    ((hA n).norm.measurable).comp (measurable_fst.prodMk (measurable_representativeVector.comp measurable_snd))
  exact measurableSet_tendsto_fun h measurable_const

theorem decayingLine_unique (A : UnitAddCircle→ℂ→ℕ→ℂ)
    (hW : ∀ θ v w n, wedge (A θ v n) (A θ w n)=wedge v w)
    {θ u v : UnitAddCircle} (hu : DecayingLine A θ u) (hv : DecayingLine A θ v) :
    u=v := by
  let a := representativeVector u
  let b := representativeVector v
  have h := (hu.mul hv).const_mul 2
  simp only [mul_zero] at h
  have he : |wedge a b|≤0 :=
    ge_of_tendsto h (Eventually.of_forall fun n => by
      simpa only [hW] using abs_wedge_le_two_norm (A θ a n) (A θ b n))
  have hw := abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  exact (representativeVector_line u).symm.trans
    ((wedge_zero_same_line (representativeVector_ne u) (representativeVector_ne v) hw).trans
      (representativeVector_line v))

/-- Select the unique contracting line measurably wherever it exists.
The graph is Borel, its base projection is injective, and the inverse
of this projection is measurable on its Borel image. -/
theorem exists_measurable_decayingLine (A : UnitAddCircle→ℂ→ℕ→ℂ)
    (hA : ∀ n, Continuous (fun z : UnitAddCircle × ℂ => A z.1 z.2 n))
    (hW : ∀ θ v w n, wedge (A θ v n) (A θ w n)=wedge v w) :
    ∃ f : UnitAddCircle→UnitAddCircle, Measurable f ∧
      ∀ θ φ, DecayingLine A θ φ → f θ=φ := by
  let S := {q : Torus | DecayingLine A q.1 q.2}
  have hS : MeasurableSet S := decayingLine_measurableSet A hA
  letI := hS.standardBorel
  have hSep : HasCountableSeparatingOn UnitAddCircle IsOpen univ := inferInstance
  letI : MeasurableSpace.CountablySeparated UnitAddCircle :=
    ⟨hSep.mono (fun _ => IsOpen.measurableSet) Subset.rfl⟩
  let project (q : S) := q.val.1
  let line (q : S) := q.val.2
  have hp : Measurable project := measurable_fst.comp measurable_subtype_coe
  have hl : Measurable line := measurable_snd.comp measurable_subtype_coe
  have hi : Injective project := by
    intro x y he
    apply Subtype.ext
    change x.1.1=y.1.1 at he
    exact Prod.ext he (decayingLine_unique A hW x.property (by
      rw [he]
      exact y.property))
  obtain ⟨f,hf,he⟩ := (hp.measurableEmbedding hi).exists_measurable_extend hl (fun _ => inferInstance)
  refine ⟨f,hf,fun θ φ h => ?_⟩
  exact congrFun he (⟨(θ,φ),h⟩ : S)

theorem decayingLine_of_vector (A : UnitAddCircle→ℂ→ℕ→ℂ)
    (hA : ∀ θ v (c : ℝ) n, A θ ((c:ℂ)*v) n=(c:ℂ)*A θ v n)
    (θ : UnitAddCircle) {v : ℂ} (hv : v≠0) {φ : UnitAddCircle}
    (hφ : circleLine v hv=φ) (hDecay : Tendsto (fun n : ℕ => ‖A θ v n‖) atTop (𝓝 0)) :
    DecayingLine A θ φ := by
  obtain ⟨c,hc⟩ := exists_real_mul_representative hv φ hφ
  have h := hDecay.const_mul ‖(c:ℂ)‖
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [hc,hA,norm_mul]

#print axioms exists_measurable_decayingLine
#print axioms decayingLine_of_vector

end
end AutonomousStrange.BaseProjective
