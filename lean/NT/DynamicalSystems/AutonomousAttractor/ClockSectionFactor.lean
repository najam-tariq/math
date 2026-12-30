import NT.DynamicalSystems.AutonomousAttractor.CosineSuspension

namespace AutonomousStrange

open Function Set
open scoped Topology

/-- A dense forward orbit in the return system already gives the dense
two-circle translation required by the spectral certificate. -/
theorem dense_section_of_semiconj {X : Type*} [TopologicalSpace X]
    (F : X → X) (π : X → UnitAddCircle × UnitAddCircle) (x : X) (α β : ℝ)
    (hπ : Continuous π) (hs : Surjective π)
    (hstep : ∀ y, π (F y)=π y+((β:UnitAddCircle),(α:UnitAddCircle)))
    (hDense : DenseRange fun n : ℕ => F^[n] x) :
    DenseRange fun k : ℤ => k • ((β:UnitAddCircle),(α:UnitAddCircle)) := by
  let v : UnitAddCircle × UnitAddCircle := ((β:UnitAddCircle),(α:UnitAddCircle))
  let g := fun y => π y-π x
  have hg : Surjective g := by
    intro w
    obtain ⟨y,hy⟩ := hs (w+π x)
    exact ⟨y,by simp [g,hy]⟩
  have hd := hg.denseRange.comp hDense (hπ.sub continuous_const)
  have hiter (n : ℕ) : π (F^[n] x)=π x+n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [Function.iterate_succ_apply',hstep,ih,v,succ_nsmul,add_comm,add_left_comm]
  refine hd.mono ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨(n:ℤ),by simp [g,hiter,v,add_sub_cancel_left]⟩

#print axioms dense_section_of_semiconj

end AutonomousStrange
