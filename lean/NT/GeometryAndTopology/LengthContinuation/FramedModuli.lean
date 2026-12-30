import Mathlib
import NT.GeometryAndTopology.LengthContinuation.Statement

namespace FGLength

open Matrix Set Filter Topology
open scoped MatrixGroups Matrix.Norms.Elementwise

noncomputable section

abbrev Vec := Fin 2 → ℂ
abbrev FrameAmbient := M2 × M2 × Vec

/-- A marked projective punctured-torus local system can be presented
by two determinant-one lifts and a nonzero vector in a fixed
peripheral line. No type-preservation predicate is imposed here. -/
def IsFrame (x : SLC × SLC × Vec) : Prop :=
  x.2.2 ≠ 0 ∧ ∃ c : ℂ, (comm x.1 x.2.1).val *ᵥ x.2.2 = c • x.2.2

abbrev RawFrame := {x : SLC × SLC × Vec // IsFrame x}

abbrev RawFrame.a (r : RawFrame) : SLC := r.val.1
abbrev RawFrame.b (r : RawFrame) : SLC := r.val.2.1
abbrev RawFrame.v (r : RawFrame) : Vec := r.val.2.2

def RawFrame.coordinates (r : RawFrame) : FrameAmbient := (r.a.val,r.b.val,r.v)

def cConj {G : Type*} [Group G] (g a : G) : G := g*a*g⁻¹

/-- Changes of basis, changes of the independent central lifts,
and a change of generator of the same peripheral line. -/
def FrameChange (r s : RawFrame) : Prop :=
  ∃ (g d e : SLC) (c : ℂ), project d = 1 ∧ project e = 1 ∧ c ≠ 0 ∧
    s.a = d*cConj g r.a ∧ s.b = e*cConj g r.b ∧ s.v = c • (g.val *ᵥ r.v)

def frameSetoid : Setoid RawFrame :=
  ⟨Relation.EqvGen FrameChange,
    ⟨Relation.EqvGen.refl,fun h => Relation.EqvGen.symm _ _ h,
      fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩⟩

abbrev Framed := Quotient frameSetoid

def frameClass (r : RawFrame) : Framed := @Quotient.mk' RawFrame frameSetoid r

theorem frameClass_continuous : Continuous frameClass :=
  @continuous_quotient_mk' RawFrame _ frameSetoid

theorem traceSq_central_mul (d x : SLC) (h : project d = 1) :
    traceSq (d*x).val = traceSq x.val := by
  have hcenter : d ∈ Subgroup.center SLC := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨c,hc,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hcenter
  have hc0 : c ≠ 0 := by
    have heq : c^2 = 1 := by simpa using hc
    intro e
    simp [e] at heq
  change traceSq (d.val*x.val) = _
  rw [← he]
  have hm : Matrix.scalar (Fin 2) c * x.val = c • x.val := by
    ext i j
    simp [Matrix.scalar,Matrix.diagonal_mul]
  rw [hm]
  exact traceSq_scale _ hc0

theorem traceSq_cConj (g x : SLC) : traceSq (cConj g x).val = traceSq x.val := by
  change traceSq (g.val*x.val*(g⁻¹).val) = _
  exact traceSq_conj _ _ _ (congrArg Subtype.val (inv_mul_cancel g))

theorem traceSq_change {r s : RawFrame} (h : FrameChange r s) : traceSq r.a.val = traceSq s.a.val := by
  obtain ⟨g,d,e,c,hd,he,hc,ha,hb,hv⟩ := h
  rw [ha,traceSq_central_mul _ _ hd,traceSq_cConj]

theorem traceSq_equiv {r s : RawFrame} (h : Relation.EqvGen FrameChange r s) :
    traceSq r.a.val = traceSq s.a.val := by
  induction h with
  | rel _ _ h => exact traceSq_change h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The squared projective trace of the marked generator a on the
actual framed quotient. It does not depend on the peripheral vector. -/
def framedTrace : Framed → ℂ :=
  Quotient.lift (fun r : RawFrame => traceSq r.a.val) (fun _ _ h => traceSq_equiv h)

@[simp] theorem framedTrace_class (r : RawFrame) :
    framedTrace (frameClass r) = traceSq r.a.val := rfl

theorem framedTrace_continuous : Continuous framedTrace := by
  change Continuous (Quotient.lift _ _)
  apply Continuous.quotient_lift
  have ha : Continuous (fun r : RawFrame => r.a.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hh : Continuous (traceSq ∘ fun r : RawFrame => r.a.val) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (holomorphic_traceSq (by rw [r.a.property]; norm_num)).continuousAt.comp ha.continuousAt
  exact hh

def framedDomain : Set Framed := framedTrace ⁻¹' rightHalf

def continuedLength (x : Framed) : ℂ := lengthOnHalfPlane (framedTrace x)

theorem open_framedDomain : IsOpen framedDomain := open_rightHalf.preimage framedTrace_continuous

/-- The local analytic quotient criterion: the descended function has a
holomorphic representative in the ambient matrix and flag coordinates
at every point over the specified open set. This is the invariant
analytic sheaf criterion on a geometric complex quotient. -/
def AnalyticOnFramed (F : Framed → ℂ) (U : Set Framed) : Prop :=
  ∀ r : RawFrame, frameClass r ∈ U →
    ∃ f : FrameAmbient → ℂ, AnalyticAt ℂ f r.coordinates ∧
      ∀ s : RawFrame, f s.coordinates = F (frameClass s)

theorem analytic_matrix_entry (A : M2) (i j : Fin 2) :
    AnalyticAt ℂ (fun q : M2 => q i j) A := by
  let row : M2 →L[ℂ] Vec := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Vec) i
  let ent : Vec →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j
  exact (ent.comp row).analyticAt A

theorem analytic_traceSq {A : M2} (hd : det A ≠ 0) : AnalyticAt ℂ traceSq A := by
  have h (i j : Fin 2) := analytic_matrix_entry A i j
  have ht : AnalyticAt ℂ (fun x : M2 => trace x) A := by
    simpa only [Matrix.trace_fin_two] using (h 0 0).add (h 1 1)
  have hD : AnalyticAt ℂ (fun x : M2 => det x) A := by
    simpa only [Matrix.det_fin_two] using ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  exact (ht.pow 2).div hD hd

theorem analytic_matrixLength {A : M2} (h : A ∈ matrixChart) :
    AnalyticAt ℂ matrixLength A := (analytic_scalar _ h.2).comp (analytic_traceSq h.1)

theorem continuation_descends : AnalyticOnFramed continuedLength framedDomain := by
  intro r hr
  have hm : r.a.val ∈ matrixChart := ⟨by rw [r.a.property]; norm_num,hr⟩
  refine ⟨fun x => matrixLength x.1,?_,fun _ => rfl⟩
  have h₀ : AnalyticAt ℂ matrixLength r.a.val := analytic_matrixLength hm
  have h₁ : AnalyticAt ℂ (fun x : FrameAmbient => x.1) r.coordinates := analyticAt_fst
  exact AnalyticAt.comp (g := matrixLength) (f := fun x : FrameAmbient => x.1) h₀ h₁

theorem conjugate_rep {r s : RawFrame} (h : FrameChange r s) :
    ∃ g : PLC, ∀ w : FreeGroup Bool,
      representation s.a s.b w = cConj g (representation r.a r.b w) := by
  obtain ⟨g,d,e,c,hd,he,hc,ha,hb,hv⟩ := h
  let C : PLC →* PLC := ⟨⟨cConj (project g),by simp [cConj]⟩,by intros; unfold cConj; group⟩
  have hh : representation s.a s.b = C.comp (representation r.a r.b) := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [representation,ha,hb,cConj,C,hd,he]
  exact ⟨project g,fun w => DFunLike.congr_fun hh w⟩

theorem cConj_injective {G : Type*} [Group G] (g : G) : Function.Injective (cConj g) := by
  intro a b h
  unfold cConj at h
  exact mul_left_cancel (mul_right_cancel h)

def rawFaithful (r : RawFrame) : Prop := Function.Injective (representation r.a r.b)

theorem faithful_change {r s : RawFrame} (h : FrameChange r s) : rawFaithful r ↔ rawFaithful s := by
  obtain ⟨g,hg⟩ := conjugate_rep h
  constructor
  · intro hr a b h
    rw [hg,hg] at h
    exact hr (cConj_injective g h)
  · intro hs a b h
    exact hs ((hg a).trans ((congrArg (cConj g) h).trans (hg b).symm))

theorem faithful_equiv {r s : RawFrame} (h : Relation.EqvGen FrameChange r s) :
    rawFaithful r = rawFaithful s := by
  induction h with
  | rel _ _ h => exact propext (faithful_change h)
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def framedFaithful : Framed → Prop := Quotient.lift rawFaithful (fun _ _ h => faithful_equiv h)

@[simp] theorem framedFaithful_class (r : RawFrame) :
    framedFaithful (frameClass r) = rawFaithful r := rfl

def rawFramePath (u : UnitInterval) : RawFrame :=
  ⟨(explicitA,Bpath u,fixedPeripheralVector),Bpath_fixed_frame.1,
    ⟨-1,(Bpath_fixed_frame.2 u).1⟩⟩

def framedPath (u : UnitInterval) : Framed := frameClass (rawFramePath u)

theorem continuous_rawFramePath : Continuous rawFramePath := by
  apply continuous_induced_rng.mpr
  change Continuous (fun u : UnitInterval => (explicitA,Bpath u,fixedPeripheralVector))
  have h : Continuous Bpath := continuous_induced_rng.mpr Bpath_continuous
  exact continuous_const.prodMk (h.prodMk continuous_const)

theorem continuous_framedPath : Continuous framedPath := frameClass_continuous.comp continuous_rawFramePath

theorem framedPath_mem (u : UnitInterval) : framedPath u ∈ framedDomain := explicit_chart.2

theorem framed_endpoint_not_faithful : ¬ framedFaithful (framedPath endTime) := Bpath_end_nonfaithful

#print axioms continuation_descends
#print axioms framed_endpoint_not_faithful

end
end FGLength
