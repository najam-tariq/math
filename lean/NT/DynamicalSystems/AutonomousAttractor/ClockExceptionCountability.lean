import NT.DynamicalSystems.AutonomousAttractor.ClockMinimalSet
import NT.DynamicalSystems.AutonomousAttractor.ClockSectionFactor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

namespace AutonomousStrange

open Function Set TopologicalSpace MeasureTheory
open scoped Topology
noncomputable section

namespace ClockMinimalSet

/-- A nonzero circle element has a positive multiple at distance at least 1/4
from zero. The centered real representative suffices until the first crossing. -/
theorem circle_has_separated_multiple {t : UnitAddCircle} (ht : t ≠ 0) :
    ∃ n : ℕ, (1/4:ℝ) ≤ ‖n • t‖ := by
  by_cases h : (1/4:ℝ) ≤ ‖t‖
  · exact ⟨1,by simpa using h⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
  let r : ℝ := x - round x
  have hr : ‖(x : UnitAddCircle)‖ = |r| := UnitAddCircle.norm_eq
  have hrpos : 0 < |r| := hr ▸ norm_pos_iff.mpr ht
  have hsmall : |r| < 1/4 := hr ▸ lt_of_not_ge h
  have hround : (((round x:ℤ):ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨round x,by simp⟩
  have hLift : (r : UnitAddCircle) = x := by
    change (↑(x-(round x:ℝ)):UnitAddCircle)=(x:UnitAddCircle)
    rw [AddCircle.coe_sub,hround,sub_zero]
  let n := ⌈(1/4:ℝ)/|r|⌉₊
  have hl : (1/4:ℝ) ≤ (n:ℝ)*|r| := (div_le_iff₀ hrpos).mp (Nat.le_ceil _)
  have hn : (n:ℝ) < (1/4:ℝ)/|r|+1 := Nat.ceil_lt_add_one (by positivity)
  have hu := mul_lt_mul_of_pos_right hn hrpos
  rw [add_mul,div_mul_cancel₀ _ hrpos.ne',one_mul] at hu
  have habs : |n • r| = (n:ℝ)*|r| := by rw [nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have he : ‖n • (x:UnitAddCircle)‖ = |n • r| := by
    rw [← hLift,← AddCircle.coe_nsmul]
    apply (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2
    rw [habs,abs_one]
    linarith only [hu,hsmall]
  exact ⟨n,by rwa [he,habs]⟩

variable {X : Type*} [TopologicalSpace X]

/-- Continuous eigenvalues in additive circle notation. -/
def circleEigenvalues (F : X→X) : Set UnitAddCircle :=
  {l | ∃ g : C(X,UnitAddCircle), ∀ x, g (F x) = g x + l}

theorem iterate_eigen {F : X→X} {g : C(X,UnitAddCircle)} {l : UnitAddCircle}
    (hg : ∀ x, g (F x)=g x+l) (x : X) (n : ℕ) :
    g (F^[n] x)=g x+n • l := by
  induction n with
  | zero => simp
  | succ n ih => simp [iterate_succ_apply',hg,ih,succ_nsmul,add_assoc,add_comm,add_left_comm]

/-- Pick the eigenfunctions to vanish at one point. Distinct eigenvalues
then give uniformly separated functions on the orbit of that point. -/
theorem circleEigenvalues_countable [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] (F : X→X) :
    (circleEigenvalues F).Countable := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let E := circleEigenvalues F
  have hSelect (l : E) :
      ∃ g : C(X,UnitAddCircle), g x₀=0 ∧ ∀ x, g (F x)=g x+l.1 := by
    obtain ⟨g,hg⟩ := l.2
    refine ⟨g-ContinuousMap.const X (g x₀),by simp,?_⟩
    intro x
    change g (F x)-g x₀ = g x-g x₀+l.1
    rw [hg]
    abel
  choose g hg0 hg using hSelect
  have hSep {l μ : E} (hne : l ≠ μ) : (1/4:ℝ) ≤ dist (g l) (g μ) := by
    have hn : l.1-μ.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
    obtain ⟨n,h⟩ := circle_has_separated_multiple hn
    have hb := ContinuousMap.dist_apply_le_dist (f := g l) (g := g μ) (F^[n] x₀)
    rw [dist_eq_norm,iterate_eigen (hg l),iterate_eigen (hg μ),hg0,hg0,zero_add,zero_add,← nsmul_sub] at hb
    exact h.trans hb
  obtain ⟨S,hSc,hSd⟩ := exists_countable_dense C(X,UnitAddCircle)
  have hNear (l : E) : ∃ p : S, dist (g l) p.1 < (1/8:ℝ) := by
    rcases Metric.mem_closure_iff.mp (hSd (g l)) _ (by norm_num : (0:ℝ)<1/8) with ⟨p,hp,hd⟩
    exact ⟨⟨p,hp⟩,hd⟩
  choose a ha using hNear
  have hi : Injective a := by
    intro l μ he
    by_contra hne
    have hl := ha l
    have hμ := ha μ
    rw [← he,dist_comm (g μ)] at hμ
    have ht := dist_triangle (g l) (a l).1 (g μ)
    linarith only [hl,hμ,ht,hSep hne]
  letI : Countable S := hSc
  exact hi.countable

theorem rotation_fiber_countable {m : ℕ} (hm : 0 < m) (l : UnitAddCircle) :
    {β : ℝ | m • (β:UnitAddCircle) = l}.Countable := by
  by_cases h : {β : ℝ | m • (β:UnitAddCircle)=l}.Nonempty
  · obtain ⟨β₀,hβ₀⟩ := h
    have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine (countable_range (fun k : ℤ => β₀+(k:ℝ)/m)).mono ?_
    intro β hβ
    change m • (β:UnitAddCircle)=l at hβ
    change m • (β₀:UnitAddCircle)=l at hβ₀
    have hz : (↑(m • (β-β₀)):UnitAddCircle)=0 := by
      rw [AddCircle.coe_nsmul,AddCircle.coe_sub,nsmul_sub,hβ,hβ₀,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
    change k • (1:ℝ) = m • (β-β₀) at hk
    rw [zsmul_eq_mul,mul_one,nsmul_eq_mul] at hk
    refine ⟨k,?_⟩
    have hD : β-β₀ = (k:ℝ)/m := (eq_div_iff hmR).2 (by rw [mul_comm,← hk])
    linarith only [hD]
  · rw [not_nonempty_iff_eq_empty] at h
    rw [h]
    exact countable_empty

/-- The exceptional rotation numbers are countable as real numbers, even
before restricting them to the compact distribution of clocks. -/
theorem bad_rotations_countable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [Nonempty X] (F : X→X) (hF : Continuous F)
    (hFmin : ∀ x, DenseRange (fun n : ℕ => F^[n] x)) :
    {β : ℝ | ¬ ∀ z, DenseRange fun n : ℕ => (turn F (β:UnitAddCircle))^[n] z}.Countable := by
  let E := circleEigenvalues F
  letI : Countable E := circleEigenvalues_countable F
  have hC : (⋃ m : {n : ℕ // 0 < n}, ⋃ l : E, {β : ℝ | m.1 • (β:UnitAddCircle)=l.1}).Countable :=
    countable_iUnion fun m => countable_iUnion fun l => rotation_fiber_countable m.2 l.1
  refine hC.mono ?_
  intro β hβ
  obtain ⟨m,hm,g,hg⟩ := eigen_from_bad_rotation F hF hFmin (β:UnitAddCircle) hβ
  exact mem_iUnion.mpr ⟨⟨m,hm⟩,mem_iUnion.mpr ⟨⟨m • (β:UnitAddCircle),g,hg⟩,rfl⟩⟩

/-- One eligible clock now works for almost every supplied parameter of a
continuous family of minimal base maps. No countable-exception hypothesis
is needed from the caller. -/
theorem select_clock_for_minimal_base {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    (μ : Measure P) [SFinite μ] (initial : ℕ) (F : P → X → X)
    (hF : Continuous (uncurry F))
    (hm : ∀ᵐ p ∂μ, ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)) :
    ∃ d : ClockDenominators, d.q 0 = initial+2 ∧ Irrational d.beta ∧
      ∀ᵐ p ∂μ, ∀ z, DenseRange (fun n : ℕ => (turn (F p) (d.beta:UnitAddCircle))^[n] z) := by
  let G (pβ : P×ℝ) := turn (F pβ.1) (pβ.2:UnitAddCircle)
  have hG : Continuous (uncurry G) := by
    exact (hF.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (continuous_snd.snd.add ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst.snd))
  apply select_clock_for_denseForward μ initial G hG
  exact hm.mono fun p hp =>
    bad_rotations_countable (F p) (hF.comp (continuous_const.prodMk continuous_id)) hp

/-- On a Borel set of positive measure of minimal base parameters, a single
eligible clock retains the entire incoming measure on a Borel subset. -/
theorem select_clock_on_positive_measure {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    (μ : Measure P) [SFinite μ] (initial : ℕ) (F : P → X → X)
    (hF : Continuous (uncurry F)) {S : Set P} (hS : MeasurableSet S) (hPos : 0 < μ S)
    (hm : ∀ p ∈ S, ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x)) :
    ∃ d : ClockDenominators, d.q 0 = initial+2 ∧ Irrational d.beta ∧
      ∃ T ⊆ S, MeasurableSet T ∧ μ T = μ S ∧ 0 < μ T ∧
        ∀ p ∈ T, ∀ z, DenseRange (fun n : ℕ => (turn (F p) (d.beta:UnitAddCircle))^[n] z) := by
  have hμ : ∀ᵐ p ∂μ.restrict S, ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x) :=
    (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hm)
  obtain ⟨d,hq,hi,ha⟩ := select_clock_for_minimal_base (μ.restrict S) initial F hF hμ
  let G (p : P) := turn (F p) (d.beta:UnitAddCircle)
  let U := {p | ∀ z, DenseRange (fun n : ℕ => (G p)^[n] z)}
  have hGc : Continuous (uncurry G) := by
    exact (hF.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (continuous_snd.snd.add continuous_const)
  have hU : MeasurableSet U := measurableSet_denseForwardParameters G hGc
  have hmass : μ (S ∩ U) = μ S := calc
    μ (S ∩ U) = (μ.restrict S) U := by rw [Measure.restrict_apply hU,inter_comm]
    _ = (μ.restrict S) univ := measure_of_measure_compl_eq_zero (ae_iff.mp ha)
    _ = μ S := Measure.restrict_apply_univ S
  exact ⟨d,hq,hi,S ∩ U,inter_subset_left,hS.inter hU,hmass,hmass.symm ▸ hPos,
    fun _ hp => hp.2⟩

/-- The same positive-measure subset supplies the dense phase rotation of the
actual spectral certificate when the base has the manuscript's phase factor. -/
theorem select_clock_with_dense_section {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X]
    (μ : Measure P) [SFinite μ] (initial : ℕ) (F : P → X → X)
    (hF : Continuous (uncurry F)) {S : Set P} (hS : MeasurableSet S) (hPos : 0 < μ S)
    (hm : ∀ p ∈ S, ∀ x, DenseRange (fun n : ℕ => (F p)^[n] x))
    (π : X → UnitAddCircle) (hπ : Continuous π) (hs : Surjective π) (α : P → ℝ)
    (hRot : ∀ p ∈ S, ∀ x, π (F p x) = π x + (α p:UnitAddCircle)) :
    ∃ d : ClockDenominators, d.q 0 = initial+2 ∧ Irrational d.beta ∧
      ∃ T ⊆ S, MeasurableSet T ∧ μ T=μ S ∧ 0 < μ T ∧
        (∀ p ∈ T, ∀ z, DenseRange (fun n : ℕ => (turn (F p) (d.beta:UnitAddCircle))^[n] z)) ∧
        ∀ p ∈ T, DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α p:UnitAddCircle))) := by
  obtain ⟨d,hq,hi,T,hTS,hT,hM,hP,hD⟩ := select_clock_on_positive_measure μ initial F hF hS hPos hm
  refine ⟨d,hq,hi,T,hTS,hT,hM,hP,hD,?_⟩
  intro p hp
  let φ (z : X×UnitAddCircle) := (z.2,π z.1)
  have hφ : Continuous φ := continuous_snd.prodMk (hπ.comp continuous_fst)
  have hφsurj : Surjective φ := by
    rintro ⟨b,a⟩
    obtain ⟨x,hx⟩ := hs a
    exact ⟨(x,b),by simp [φ,hx]⟩
  let z₀ : X×UnitAddCircle := (Classical.choice inferInstance,0)
  refine dense_section_of_semiconj (turn (F p) (d.beta:UnitAddCircle)) φ z₀
    (α p) d.beta hφ hφsurj ?_ (hD p hp z₀)
  intro z
  simp [φ,turn,hRot p (hTS hp)]

#print axioms circle_has_separated_multiple
#print axioms circleEigenvalues_countable
#print axioms rotation_fiber_countable
#print axioms bad_rotations_countable
#print axioms select_clock_for_minimal_base
#print axioms select_clock_on_positive_measure
#print axioms select_clock_with_dense_section

end ClockMinimalSet
end
end AutonomousStrange
