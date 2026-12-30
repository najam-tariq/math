import NT.QuantumInformation.BellInjection.ComplexHaarGaussian
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset

open Set Metric MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace FastScramblers
noncomputable section

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma real_volume_ball_scale (z : E) {r : ℝ} (hr : 0<r) :
    (volume : Measure E).real (ball z r) =
      r^(Module.finrank ℝ E)*(volume : Measure E).real (ball (0:E) 1) := by
  rw [Measure.real,Measure.addHaar_ball_of_pos _ _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

lemma separated_finset_via_volume {ε : ℝ≥0} (hε : 0<ε) {c : E} {R : ℝ} (hR : 0≤R)
    (N : Finset E) (hN : (N : Set E) ⊆ closedBall c R)
    (hs : Metric.IsSeparated ε (N : Set E)) :
    (N.card:ℝ)≤(1+2*R/(ε:ℝ))^(Module.finrank ℝ E) := by
  let r : ℝ := (ε:ℝ)/2
  let d := Module.finrank ℝ E
  let V := (volume : Measure E).real (ball (0:E) 1)
  have he : 0<(ε:ℝ) := by exact_mod_cast hε
  have hr : 0<r := div_pos he (by norm_num)
  have hV : 0<V :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hsep : (N : Set E).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy hxy
    have hd : (ε:ℝ≥0∞) < edist x y := hs hx hy hxy
    have hd' : (ε:ℝ)<dist x y := by
      simpa only [edist_dist,ENNReal.coe_toReal,ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_strict_mono (edist_ne_top _ _) hd
    exact ball_disjoint_ball (by unfold r; linarith)
  have hsub : (⋃ x∈N,ball x r) ⊆ ball c (R+r) := by
    intro z hz
    simp only [mem_iUnion,mem_ball,exists_prop] at hz
    obtain ⟨x,hx,hz⟩ := hz
    have hc : dist x c≤R := hN hx
    exact (dist_triangle z x c).trans_lt (by linarith)
  have hm := measureReal_mono (μ := (volume : Measure E)) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hsep (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),real_volume_ball_scale _ (add_pos_of_nonneg_of_pos hR hr)] at hm
  simp_rw [real_volume_ball_scale _ hr] at hm
  rw [Finset.sum_const, nsmul_eq_mul] at hm
  change (N.card:ℝ)*(r^d*V) ≤ (R+r)^d*V at hm
  rw [← mul_assoc] at hm
  have hp : (N.card:ℝ)*r^d≤(R+r)^d := (mul_le_mul_iff_of_pos_right hV).mp hm
  calc
    _ ≤ (R+r)^d/r^d := (le_div_iff₀ (pow_pos hr _)).mpr hp
    _ = _ := by
      rw [← div_pow,show (R+r)/r = 1+2*R/(ε:ℝ) by dsimp only [r]; field_simp; ring]

/-- Volumetric internal nets: choose a maximal separated set and
charge disjoint radius-ε/2 balls to the enlarged containing ball.
This works on any compact subset, so the net stays within the sphere
or time interval of interest. -/
theorem exists_volumetric_net {S : Set E} (hS : IsCompact S) {c : E} {R : ℝ}
    (hR : 0≤R) (hsub : S ⊆ closedBall c R) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ N : Finset E,(N : Set E) ⊆ S ∧ (∀ x∈S,∃ y∈N,dist x y≤(ε:ℝ)) ∧
      (N.card:ℝ)≤(1+2*R/(ε:ℝ))^(Module.finrank ℝ E) := by
  have hh : ε/2≠0 := (div_pos hε (by norm_num)).ne'
  obtain ⟨M,_,hfinite,hcov⟩ := Metric.exists_finite_isCover_of_isCompact hh hS
  have hpack : Metric.packingNumber ε S ≠ ⊤ := by
    have h := (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε/2) S).trans
      hcov.externalCoveringNumber_le_encard
    have he : 2*(ε/2)=ε := by
      apply NNReal.eq
      push_cast
      ring
    rw [he] at h
    exact ne_top_of_le_ne_top ((Set.encard_ne_top_iff).mpr hfinite) h
  let U := Metric.maximalSeparatedSet ε S
  have hU : U.Finite := by
    apply Set.encard_ne_top_iff.mp
    rwa [Metric.encard_maximalSeparatedSet hpack]
  let N := hU.toFinset
  have hN : (N : Set E)=U := hU.coe_toFinset
  have hNS : (N : Set E)⊆S := hN ▸ Metric.maximalSeparatedSet_subset
  have hsep : Metric.IsSeparated ε (N : Set E) := by
    rw [hN]
    exact Metric.isSeparated_maximalSeparatedSet
  refine ⟨N,hNS,?_,separated_finset_via_volume hε hR N (hNS.trans hsub) hsep⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := Metric.isCover_maximalSeparatedSet hpack hx
  refine ⟨y,by exact hU.mem_toFinset.mpr hy,?_⟩
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using
    (ENNReal.toReal_mono ENNReal.coe_ne_top hd).trans_eq (ENNReal.coe_toReal ε)

end Euclidean

/-- An internal mesh of the physical time interval of length T. -/
theorem exists_scrambling_time_net {T : ℝ} (hT : 0≤T) {ε : ℝ≥0} (hε : 0<ε) :
    ∃ N : Finset ℝ,(N : Set ℝ) ⊆ Icc T (2*T) ∧
      (∀ t∈Icc T (2*T),∃ v∈N,dist t v≤(ε:ℝ)) ∧ (N.card:ℝ)≤1+T/(ε:ℝ) := by
  have hsub : Icc T (2*T) ⊆ closedBall (3*T/2) (T/2) := by
    intro x hx
    rw [mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨N,hN,hmesh,hcard⟩ := exists_volumetric_net (E := ℝ) isCompact_Icc
    (div_nonneg hT (by norm_num)) hsub hε
  refine ⟨N,hN,hmesh,?_⟩
  rw [Module.finrank_self,pow_one] at hcard
  exact hcard.trans_eq (by ring)

section Input

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance realNetHilbert : InnerProductSpace ℝ (EuclideanSpace ℂ I) :=
  InnerProductSpace.complexToReal

local instance realNetFiniteDimensional : FiniteDimensional ℝ (EuclideanSpace ℂ I) :=
  FiniteDimensional.trans ℝ ℂ (EuclideanSpace ℂ I)

/-- Internal Euclidean nets on normalized complex inputs. For a
d-level site and a d-level reference set I has cardinality d². -/
theorem exists_complex_input_net {ε : ℝ≥0} (hε : 0<ε) :
    ∃ N : Finset (ComplexUnitSphere I),(∀ x,∃ y∈N,dist x y≤(ε:ℝ)) ∧
      (N.card:ℝ)≤(1+2/(ε:ℝ))^(2*Fintype.card I) := by
  let E := EuclideanSpace ℂ I
  obtain ⟨M,hM,hmesh,hcard⟩ := exists_volumetric_net (E := E) (isCompact_sphere (0:E) 1)
    zero_le_one (sphere_subset_closedBall (x := (0:E)) (ε := 1)) hε
  let j : {x : E // x∈M} ↪ ComplexUnitSphere I :=
    ⟨fun x => ⟨x.1,hM x.2⟩,fun x y h => Subtype.ext (congrArg (fun z : ComplexUnitSphere I => (z:E)) h)⟩
  let N : Finset (ComplexUnitSphere I) := M.attach.map j
  have hNM : N.card=M.card := by rw [Finset.card_map,Finset.card_attach]
  refine ⟨N,?_,?_⟩
  · intro x
    obtain ⟨y,hy,hd⟩ := hmesh x x.2
    refine ⟨⟨y,hM hy⟩,?_,hd⟩
    exact Finset.mem_map.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,rfl⟩
  · rw [hNM]
    rw [show Module.finrank ℝ E = 2*Fintype.card I from complexReservoir_real_dimension I,mul_one] at hcard
    exact hcard

end Input

abbrev ScramblingSites (n : ℕ) := Fin 2 ⊕ Fin n
abbrev ScramblingLargestCut (n : ℕ) := {S : Finset (ScramblingSites n) // S.card=n/2}

theorem card_scrambling_largest_cuts (n : ℕ) :
    Fintype.card (ScramblingLargestCut n)≤2^(n+2) := by
  calc
    _ ≤ Fintype.card (Finset (ScramblingSites n)) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [ScramblingSites,Fintype.card_finset,add_comm]

theorem scrambling_largest_cut_split (n : ℕ) (S : ScramblingLargestCut n) :
    S.1.toLeft.card+S.1.toRight.card=n/2 ∧ S.1.toLeft.card≤2 := by
  exact ⟨Finset.card_toLeft_add_card_toRight.trans S.2,card_finset_fin_le _⟩

#print axioms exists_volumetric_net
#print axioms exists_scrambling_time_net
#print axioms exists_complex_input_net
#print axioms card_scrambling_largest_cuts

end
end FastScramblers
