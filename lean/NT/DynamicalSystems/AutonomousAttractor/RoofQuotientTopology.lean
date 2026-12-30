import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofSignedCharts
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.OpenQuotient

namespace AutonomousStrange

open Filter Function Set Topology
open scoped Topology
noncomputable section

namespace RoofClock

variable {X : Type*} [MeasurableSpace X]

/-- A separate type gives the fundamental representatives their quotient
topology, rather than the subspace topology of the half-open strip. -/
@[ext] structure RoofSpace (C : RoofClock X) where
  val : X × ℝ
  inRoof : InRoof C.roof val

def normalize (C : RoofClock X) (z : X×ℝ) : RoofSpace C := ⟨C.move 0 z,C.move_inRoof 0 z⟩

theorem normalize_surjective (C : RoofClock X) : Surjective (normalize C) := by
  intro z
  exact ⟨z.val,RoofSpace.ext (C.move_zero z.val z.inRoof)⟩

theorem normalize_eq_iff_branch (C : RoofClock X) (x y : X×ℝ) :
    normalize C x=normalize C y ↔ ∃ n : ℤ, C.branch 0 n x=y := by
  constructor
  · intro h
    exact C.same_normalization_is_branch x y (congrArg RoofSpace.val h)
  · rintro ⟨n,rfl⟩
    apply RoofSpace.ext
    exact (C.normalize_branch 0 n x).symm

section Topological
variable [TopologicalSpace X]

instance (C : RoofClock X) : TopologicalSpace (RoofSpace C) :=
  TopologicalSpace.coinduced (normalize C) inferInstance

theorem normalize_continuous (C : RoofClock X) : Continuous (normalize C) :=
  continuous_coinduced_rng

theorem isOpen_iff_normalize_preimage (C : RoofClock X) (U : Set (RoofSpace C)) :
    IsOpen U ↔ IsOpen ((normalize C) ⁻¹' U) := Iff.rfl

structure TopologicalData (C : RoofClock X) : Prop where
  base : Continuous (C.base : X→X)
  inv : Continuous (C.base.symm : X→X)
  roof : Continuous C.roof

theorem continuous_iterate (C : RoofClock X) (hC : TopologicalData C) (n : ℤ) :
    Continuous (C.iterate n) := by
  induction n using Int.induction_on with
  | zero => simpa only [iterate_zero] using (continuous_id : Continuous (id : X→X))
  | succ k ih =>
    have he : C.iterate ((k:ℤ)+1) = (C.base : X→X) ∘ C.iterate (k:ℤ) := by
      funext x
      rw [iterate_add]
      simp [iterate]
    rw [he]
    exact hC.base.comp ih
  | pred k ih =>
    have he : C.iterate (-(k:ℤ)-1) = (C.base.symm : X→X) ∘ C.iterate (-(k:ℤ)) := by
      funext x
      rw [sub_eq_add_neg,iterate_add]
      simp [iterate,Equiv.Perm.inv_def]
    rw [he]
    exact hC.inv.comp ih

theorem continuous_height (C : RoofClock X) (hC : TopologicalData C) (n : ℤ) :
    Continuous (fun x => C.height x n) := by
  induction n using Int.induction_on with
  | zero => simpa only [height_zero] using (continuous_const : Continuous (fun _ : X => (0:ℝ)))
  | succ k ih =>
    simpa only [height_succ] using ih.add (hC.roof.comp (C.continuous_iterate hC (k:ℤ)))
  | pred k ih =>
    have he : (fun x => C.height x (-(k:ℤ)-1)) =
        fun x => C.height x (-(k:ℤ))-C.roof (C.iterate (-(k:ℤ)-1) x) := by
      funext x
      have ht := C.height_succ x (-(k:ℤ)-1)
      rw [sub_add_cancel] at ht
      linarith only [ht]
    rw [he]
    exact ih.sub (hC.roof.comp (C.continuous_iterate hC (-(k:ℤ)-1)))

theorem continuous_branch (C : RoofClock X) (hC : TopologicalData C) (t : ℝ) (n : ℤ) :
    Continuous (C.branch t n) :=
  ((C.continuous_iterate hC n).comp continuous_fst).prodMk
    ((continuous_snd.add continuous_const).sub ((C.continuous_height hC n).comp continuous_fst))

theorem normalize_isOpenMap (C : RoofClock X) (hC : TopologicalData C) :
    IsOpenMap (normalize C) := by
  intro U hU
  apply (isOpen_iff_normalize_preimage C _).2
  have he : (normalize C) ⁻¹' (normalize C '' U) = ⋃ n : ℤ, (C.branch 0 n) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨n,hn⟩ := (C.normalize_eq_iff_branch x y).mp h.symm
      exact mem_iUnion.mpr ⟨n,show C.branch 0 n x ∈ U from hn.symm ▸ hy⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨C.branch 0 n x,hn,((C.normalize_eq_iff_branch x (C.branch 0 n x)).mpr ⟨n,rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion fun n => hU.preimage (C.continuous_branch hC 0 n)

theorem normalize_openQuotient (C : RoofClock X) (hC : TopologicalData C) :
    IsOpenQuotientMap (normalize C) :=
  ⟨C.normalize_surjective,C.normalize_continuous,C.normalize_isOpenMap hC⟩

theorem secondCountable_roofSpace [SecondCountableTopology X] (C : RoofClock X)
    (hC : TopologicalData C) : SecondCountableTopology (RoofSpace C) :=
  (C.normalize_openQuotient hC).isQuotientMap.secondCountableTopology (C.normalize_isOpenMap hC)

theorem abs_height_ge (C : RoofClock X) (x : X) (n : ℤ) :
    |(n:ℝ)| *C.lower≤|C.height x n| := by
  rcases le_or_gt 0 n with hn|hn
  · have hN : 0≤(n:ℝ) := by exact_mod_cast hn
    have h := C.linear_le_height x hn
    rw [abs_of_nonneg hN,abs_of_nonneg ((mul_nonneg hN C.lower_pos.le).trans h)]
    exact h
  · have hN : (n:ℝ)≤0 := by exact_mod_cast hn.le
    have h := C.height_le_linear x hn.le
    rw [abs_of_nonpos hN,abs_of_nonpos (h.trans (mul_nonpos_of_nonpos_of_nonneg hN C.lower_pos.le)),
      neg_mul]
    exact neg_le_neg h

def returnGraph (C : RoofClock X) (n : ℤ) : Set ((X×ℝ) × (X×ℝ)) :=
  {z | C.branch 0 n z.1=z.2}

theorem returnGraphs_locallyFinite (C : RoofClock X) : LocallyFinite (C.returnGraph) := by
  intro z
  let M := |z.1.2-z.2.2|+1
  let U : Set ((X×ℝ) × (X×ℝ)) := {w | |w.1.2-w.2.2|<M}
  have hCont : Continuous (fun w : (X×ℝ) × (X×ℝ) => |w.1.2-w.2.2|) :=
    (continuous_fst.snd.sub continuous_snd.snd).abs
  have hz : z∈U := by
    change |z.1.2-z.2.2| < |z.1.2-z.2.2|+1
    exact lt_add_one _
  refine ⟨U,(isOpen_lt hCont continuous_const).mem_nhds hz,?_⟩
  let N : ℤ := ⌈M/C.lower⌉
  refine (finite_Icc (-N) N).subset ?_
  rintro n ⟨w,hwA,hwU⟩
  have hw : C.branch 0 n w.1=w.2 := hwA
  have hEq : C.height w.1.1 n=w.1.2-w.2.2 := by
    have h := congrArg Prod.snd hw
    change w.1.2+0-C.height w.1.1 n=w.2.2 at h
    linarith only [h]
  have h := C.abs_height_ge w.1.1 n
  rw [hEq] at h
  have hM : |(n:ℝ)| *C.lower≤M := h.trans (show |w.1.2-w.2.2|<M from hwU).le
  have hN : |(n:ℝ)|≤(N:ℝ) := ((le_div_iff₀ C.lower_pos).mpr hM).trans (Int.le_ceil _)
  exact abs_le.mp (by exact_mod_cast hN : |n|≤N)

theorem t2_roofSpace [T2Space X] (C : RoofClock X) (hC : TopologicalData C) :
    T2Space (RoofSpace C) := by
  apply (t2Space_iff_of_isOpenQuotientMap (C.normalize_openQuotient hC)).mpr
  have he : {z : (X×ℝ) × (X×ℝ) | normalize C z.1=normalize C z.2} = ⋃ n : ℤ, C.returnGraph n := by
    ext z
    simp only [mem_setOf_eq,mem_iUnion,normalize_eq_iff_branch,returnGraph]
  rw [he]
  exact C.returnGraphs_locallyFinite.isClosed_iUnion fun n =>
    isClosed_eq ((C.continuous_branch hC 0 n).comp continuous_fst) continuous_snd

def topologicalTime (C : RoofClock X) (t : ℝ) (z : RoofSpace C) : RoofSpace C :=
  ⟨C.move t z.val,C.move_inRoof t z.val⟩

instance (C : RoofClock X) : AddAction ℝ (RoofSpace C) where
  vadd := C.topologicalTime
  zero_vadd z := RoofSpace.ext (C.move_zero z.val z.inRoof)
  add_vadd t u z := RoofSpace.ext (by
    change C.move (t+u) z.val = C.move t (C.move u z.val)
    rw [add_comm t u,RoofClock.move_add])

omit [TopologicalSpace X] in
theorem time_normalize (C : RoofClock X) (t : ℝ) (z : X×ℝ) :
    C.topologicalTime t (normalize C z)=normalize C (z.1,z.2+t) := by
  apply RoofSpace.ext
  change C.move t (C.move 0 z)=C.move 0 (z.1,z.2+t)
  rw [← C.move_add,zero_add]
  have he : C.branch t 0 z=(z.1,z.2+t) := by simp [branch]
  rw [← he]
  exact (C.normalize_branch t 0 z).symm

theorem continuous_topologicalTime (C : RoofClock X) (hC : TopologicalData C) :
    Continuous (uncurry C.topologicalTime) := by
  have hQ := (IsOpenQuotientMap.id : IsOpenQuotientMap (id : ℝ→ℝ)).prodMap
    (C.normalize_openQuotient hC)
  apply hQ.continuous_comp_iff.mp
  have he : uncurry C.topologicalTime ∘ Prod.map id (normalize C) =
      fun w : ℝ × (X×ℝ) => normalize C (w.2.1,w.2.2+w.1) := by
    funext w
    exact C.time_normalize w.1 w.2
  rw [he]
  exact C.normalize_continuous.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst))

end Topological
end RoofClock

#print axioms RoofClock.normalize_openQuotient
#print axioms RoofClock.t2_roofSpace
#print axioms RoofClock.continuous_topologicalTime

end
end AutonomousStrange
