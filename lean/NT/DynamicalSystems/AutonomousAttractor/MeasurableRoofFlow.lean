import NT.DynamicalSystems.AutonomousAttractor.RoofReturnHeights

namespace AutonomousStrange

open MeasureTheory Set Filter Function Equiv
open scoped Topology ENNReal
noncomputable section

namespace RoofClock
variable {X : Type*} [MeasurableSpace X]

/-- The extension of the nth branch to the entire ambient product. -/
def branch (C : RoofClock X) (r : ℝ) (n : ℤ) (p : X×ℝ) : X×ℝ :=
  (C.iterate n p.1,p.2+r-C.height p.1 n)

/-- Translate time and return to the half-open roof strip. -/
def move (C : RoofClock X) (r : ℝ) (p : X×ℝ) : X×ℝ :=
  C.branch r (C.indexAt p.1 (p.2+r)) p

theorem branch_inRoof (C : RoofClock X) (r : ℝ) (n : ℤ) (p : X×ℝ)
    (hl : C.height p.1 n ≤ p.2+r) (hr : p.2+r < C.height p.1 (n+1)) :
    InRoof C.roof (C.branch r n p) := by
  rw [height_succ] at hr
  change 0≤p.2+r-C.height p.1 n ∧
    p.2+r-C.height p.1 n < C.roof (C.iterate n p.1)
  constructor <;> linarith only [hl,hr]

theorem move_inRoof (C : RoofClock X) (r : ℝ) (p : X×ℝ) :
    InRoof C.roof (C.move r p) := by
  have h := C.indexAt_spec p.1 (p.2+r)
  exact C.branch_inRoof r _ p h.1 h.2

theorem height_one (C : RoofClock X) (x : X) : C.height x 1 = C.roof x := by
  simpa only [height_zero,zero_add,iterate_zero] using C.height_succ x 0

theorem move_within (C : RoofClock X) (p : X×ℝ) (u : ℝ)
    (hu : InRoof C.roof (p.1,u)) : C.move (u-p.2) p = (p.1,u) := by
  have hi : C.indexAt p.1 (p.2+(u-p.2))=0 := by
    apply C.indexAt_eq
    · rw [height_zero]; linarith only [hu.1]
    · rw [show (0:ℤ)+1=1 from rfl,height_one]; linarith only [hu.2]
  rw [move,hi,branch,iterate_zero,height_zero]
  exact Prod.ext rfl (by ring)

theorem move_across (C : RoofClock X) (p : X×ℝ) (u : ℝ)
    (hu : InRoof C.roof (C.base p.1,u)) :
    C.move (C.roof p.1-p.2+u) p = (C.base p.1,u) := by
  have hi : C.indexAt p.1 (p.2+(C.roof p.1-p.2+u))=1 := by
    apply C.indexAt_eq
    · rw [height_one]; linarith only [hu.1]
    · rw [height_succ,height_one]
      change p.2+(C.roof p.1-p.2+u)<C.roof p.1+C.roof (C.iterate 1 p.1)
      have he : C.iterate 1 p.1=C.base p.1 := by simp [iterate]
      rw [he]
      linarith only [hu.2]
  rw [move,hi,branch,height_one]
  exact Prod.ext (by simp [iterate]) (by ring)

theorem move_zero (C : RoofClock X) (p : X×ℝ) (hp : InRoof C.roof p) : C.move 0 p=p := by
  have h := C.move_within p p.2 hp
  simpa only [sub_self] using h

/-- The time-addition law follows from the signed height cocycle. -/
theorem move_add (C : RoofClock X) (t u : ℝ) (p : X×ℝ) :
    C.move (t+u) p = C.move u (C.move t p) := by
  let n := C.indexAt p.1 (p.2+t)
  let y := C.branch t n p
  let m := C.indexAt y.1 (y.2+u)
  have hm : C.height y.1 m ≤ y.2+u ∧ y.2+u < C.height y.1 (m+1) :=
    C.indexAt_spec y.1 (y.2+u)
  have hlo : C.height p.1 (n+m) ≤ p.2+(t+u) := by
    rw [height_add]
    change C.height p.1 n + C.height y.1 m ≤ _
    have he := hm.1
    change C.height y.1 m ≤ p.2+t-C.height p.1 n+u at he
    linarith only [he]
  have hhi : p.2+(t+u)<C.height p.1 (n+m+1) := by
    rw [add_assoc,height_add]
    change _<C.height p.1 n + C.height y.1 (m+1)
    have he := hm.2
    change p.2+t-C.height p.1 n+u < C.height y.1 (m+1) at he
    linarith only [he]
  have hindex := C.indexAt_eq p.1 (p.2+(t+u)) (n+m) hlo hhi
  change C.branch (t+u) (C.indexAt p.1 (p.2+(t+u))) p = C.branch u m y
  rw [hindex]
  apply Prod.ext
  · exact C.iterate_add n m p.1
  · simp only [branch,height_add]
    change p.2+(t+u)-(C.height p.1 n+C.height y.1 m) =
      p.2+t-C.height p.1 n+u-C.height y.1 m
    ring

theorem indexAt_measurable (C : RoofClock X) :
    Measurable (fun p : X×ℝ => C.indexAt p.1 p.2) := by
  apply measurable_to_countable'
  intro n
  have he :
      (fun p : X×ℝ => C.indexAt p.1 p.2) ⁻¹' {n} =
        {p : X×ℝ | C.height p.1 n ≤ p.2} ∩ {p : X×ℝ | p.2 < C.height p.1 (n+1)} := by
    ext p
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro h
      rw [← h]
      exact C.indexAt_spec p.1 p.2
    · rintro ⟨h₁,h₂⟩
      exact C.indexAt_eq _ _ _ h₁ h₂
  rw [he]
  exact (measurableSet_le ((C.height_measurable n).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((C.height_measurable (n+1)).comp measurable_fst))

theorem move_jointly_measurable (C : RoofClock X) : Measurable (Function.uncurry C.move) := by
  let s (z : ℝ×(X×ℝ)) := z.2.2+z.1
  let q (z : ℝ×(X×ℝ)) := C.indexAt z.2.1 (s z)
  have hs : Measurable s := (measurable_snd.comp measurable_snd).add measurable_fst
  have hx : Measurable (fun z : ℝ×(X×ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  have hq : Measurable q := C.indexAt_measurable.comp (hx.prodMk hs)
  have hi : Measurable (fun p : X×ℤ => C.iterate p.2 p.1) :=
    measurable_from_prod_countable_left C.iterate_measurable
  have hh : Measurable (fun p : X×ℤ => C.height p.1 p.2) :=
    measurable_from_prod_countable_left C.height_measurable
  exact (hi.comp (hx.prodMk hq)).prodMk (hs.sub (hh.comp (hx.prodMk hq)))

theorem move_measurable (C : RoofClock X) (r : ℝ) : Measurable (C.move r) :=
  C.move_jointly_measurable.comp (measurable_const.prodMk measurable_id)

def localRoofFlow (C : RoofClock X) : LocalRoofFlow C.base C.roof where
  move := C.move
  jointly_measurable := C.move_jointly_measurable
  within := fun p u _ hu => C.move_within p u hu
  across := fun p u _ hu => C.move_across p u hu

/-- The actual measurable suspension action on the fundamental strip. -/
def suspensionAction (C : RoofClock X) : AddAction ℝ (roofStrip C.roof) where
  vadd t p := ⟨C.move t p,C.move_inRoof t p⟩
  zero_vadd p := Subtype.ext (C.move_zero p p.property)
  add_vadd t u p := Subtype.ext (by rw [add_comm t u]; exact C.move_add u t p)

end RoofClock

#print axioms RoofClock.move_add
#print axioms RoofClock.move_jointly_measurable
#print axioms RoofClock.suspensionAction

end
end AutonomousStrange
