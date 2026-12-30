import NT.DynamicalSystems.AutonomousAttractor.RoofQuotientTopology
import NT.DynamicalSystems.AutonomousAttractor.RoofFlowMeasure

namespace AutonomousStrange.RoofClock

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (D : RoofClock X) (C : RoofClock Y) (f : X→Y)

theorem iterate_one_base (x : X) : D.iterate 1 x=D.base x := by
  simp [iterate]

variable {μ : Measure X}

/-- An almost-everywhere section semiconjugacy holds on all signed
iterates at almost every starting point. -/
theorem ae_iterate_semiconj (hD : MeasurePreserving D.base μ μ)
    (hf : ∀ᵐ x ∂μ, f (D.base x)=C.base (f x)) :
    ∀ᵐ x ∂μ, ∀ n : ℤ, f (D.iterate n x)=C.iterate n (f x) := by
  have hAll (n : ℤ) : ∀ᵐ x ∂μ,
      f (D.base (D.iterate n x))=C.base (f (D.iterate n x)) :=
    (D.iterate_measurePreserving μ hD n).quasiMeasurePreserving.ae hf
  filter_upwards [ae_all_iff.2 hAll] with x hx
  intro n
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [D.iterate_add,C.iterate_add,D.iterate_one_base,C.iterate_one_base,hx,ih]
  | pred k ih =>
    apply C.base.injective
    rw [← hx]
    have hD' := D.iterate_add (-(k:ℤ)-1) 1 x
    have hC' := C.iterate_add (-(k:ℤ)-1) 1 (f x)
    rw [sub_add_cancel,D.iterate_one_base] at hD'
    rw [sub_add_cancel,C.iterate_one_base] at hC'
    rw [← hD',← hC']
    exact ih

/-- On a good section orbit, equality of roof lengths forces equality of
all signed heights and hence of the actual clock indices. -/
theorem height_eq_of_section_orbit {x : X}
    (hRoof : ∀ a, C.roof (f a)=D.roof a)
    (hx : ∀ n : ℤ, f (D.iterate n x)=C.iterate n (f x)) (n : ℤ) :
    C.height (f x) n=D.height x n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [C.height_succ,D.height_succ,ih,← hx,hRoof]
  | pred k ih =>
    have hC' := C.height_succ (f x) (-(k:ℤ)-1)
    have hD' := D.height_succ x (-(k:ℤ)-1)
    rw [sub_add_cancel,ih,← hx,hRoof] at hC'
    rw [sub_add_cancel] at hD'
    linarith only [hC',hD']

theorem move_eq_of_section_orbit {x : X}
    (hRoof : ∀ a, C.roof (f a)=D.roof a)
    (hx : ∀ n : ℤ, f (D.iterate n x)=C.iterate n (f x)) (s t : ℝ) :
    Prod.map f id (D.move t (x,s))=C.move t (f x,s) := by
  let n := D.indexAt x (s+t)
  have h := D.indexAt_spec x (s+t)
  have he (k : ℤ) := D.height_eq_of_section_orbit C f hRoof hx k
  have hi : C.indexAt (f x) (s+t)=n := by
    apply C.indexAt_eq
    · rw [he]
      exact h.1
    · rw [he]
      exact h.2
  change (f (D.iterate n x),s+t-D.height x n) =
    (C.iterate (C.indexAt (f x) (s+t)) (f x),
      s+t-C.height (f x) (C.indexAt (f x) (s+t)))
  rw [hi,he,hx]

theorem ae_move_semiconj [SFinite μ] (hD : MeasurePreserving D.base μ μ)
    (hf : ∀ᵐ x ∂μ, f (D.base x)=C.base (f x))
    (hRoof : ∀ a, C.roof (f a)=D.roof a) :
    ∀ᵐ z ∂((μ.prod volume).restrict (roofStrip D.roof)),
      ∀ t, Prod.map f id (D.move t z)=C.move t (Prod.map f id z) := by
  have hProj : Measure.QuasiMeasurePreserving (Prod.fst : X×ℝ→X) (μ.prod volume) μ :=
    Measure.quasiMeasurePreserving_fst
  have h : ∀ᵐ z : X×ℝ ∂(μ.prod volume).restrict (roofStrip D.roof),
      ∀ n : ℤ, f (D.iterate n z.1)=C.iterate n (f z.1) :=
    (hProj.ae (D.ae_iterate_semiconj C f hD hf)).filter_mono
      (ae_mono Measure.restrict_le_self)
  filter_upwards [h] with z hz t
  exact D.move_eq_of_section_orbit C f hRoof hz z.2 t

theorem normalize_move_eq_time {Z : Type*} [MeasurableSpace Z]
    (E : RoofClock Z) (q : Z×ℝ) (t : ℝ) :
    E.normalize (E.move t q)=E.topologicalTime t (E.normalize q) := by
  apply RoofSpace.ext
  change E.move 0 (E.move t q)=E.move t (E.move 0 q)
  rw [← E.move_add,← E.move_add,add_zero,zero_add]

#print axioms ae_iterate_semiconj
#print axioms ae_move_semiconj
#print axioms normalize_move_eq_time

end
end AutonomousStrange.RoofClock
