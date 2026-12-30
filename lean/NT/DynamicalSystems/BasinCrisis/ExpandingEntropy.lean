import NT.DynamicalSystems.BasinCrisis.ExpandingFactor
import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

namespace BasinCrisis

open Set Function Filter Dynamics Uniformity
open scoped SetRel Topology
noncomputable section

local instance : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩

private theorem mulCircle_iterate (m n : ℕ) (x : Circle) :
    ((fun y : Circle => m • y)^[n]) x=m^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    calc
      m • (m^n • x) = (m^n*m) • x := (mul_nsmul x (m^n) m).symm
      _ = m^(n+1) • x := by rw [pow_succ]

private theorem mulCircle_small_torsion (m : ℕ) (hm : 0 < m)
    (x : Circle) (hx : m • x=0) (hne : x ≠ 0) : 1/(m:ℝ) ≤ ‖x‖ := by
  have hfinite : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hx⟩
  have hdiv : addOrderOf x ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hx
  have hle : (addOrderOf x:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_dvd hm hdiv
  have hnorm := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hne
  rw [nsmul_eq_mul] at hnorm
  apply (div_le_iff₀ (by exact_mod_cast hm)).2
  exact hnorm.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg x)).trans_eq (mul_comm _ _))

private theorem first_mulCircle_collision {m n : ℕ} (hm : 0 < m)
    {x y : Circle} (hne : x ≠ y) (he : m^n • x=m^n • y) :
    ∃ k < n, 1/(m:ℝ) ≤ dist (((fun y : Circle => m • y)^[k]) x)
      (((fun y : Circle => m • y)^[k]) y) := by
  have hex : ∃ j, m^j • x=m^j • y := ⟨n,he⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex he
  have hj₀ : j ≠ 0 := by
    intro h
    have hh := Nat.find_spec hex
    change m^j • x=m^j • y at hh
    rw [h,pow_zero,one_nsmul,one_nsmul] at hh
    exact hne hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hklt : k < j := by omega
  have hkneq : m^k • x ≠ m^k • y := Nat.find_min hex hklt
  have hc := Nat.find_spec hex
  change m^j • x=m^j • y at hc
  rw [hk,pow_succ,mul_nsmul,mul_nsmul] at hc
  refine ⟨k,lt_of_lt_of_le hklt hj,?_⟩
  rw [mulCircle_iterate,mulCircle_iterate,dist_eq_norm]
  exact mulCircle_small_torsion m hm _ (by rw [nsmul_sub,hc,sub_self])
    (sub_ne_zero.mpr hkneq)

private def circleGrid (m n : ℕ) (j : Fin (m^n)) : Circle :=
  (((j.val:ℝ)/(m^n:ℕ) : ℝ) : Circle)

private theorem circleGrid_torsion {m n : ℕ} (hm : 0 < m) (j : Fin (m^n)) :
    (m^n) • circleGrid m n j=0 := by
  have hM : ((m^n:ℕ):ℝ) ≠ 0 := by exact_mod_cast (pow_pos hm n).ne'
  rw [circleGrid,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hM,AddCircle.coe_eq_zero_iff]
  exact ⟨(j.val:ℤ),by simp [zsmul_eq_mul]⟩

private theorem circleGrid_injective {m n : ℕ} (hm : 0 < m) :
    Injective (circleGrid m n) := by
  have hM : (0:ℝ) < (m^n:ℕ) := by exact_mod_cast pow_pos hm n
  have hmem (j : Fin (m^n)) : ((j.val:ℝ)/(m^n:ℕ)) ∈ Ico (0:ℝ) (0+1) := by
    simp only [zero_add]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hM.le,(div_lt_one hM).mpr (by exact_mod_cast j.isLt)⟩
  intro i j h
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (hmem i) (hmem j)).mp h
  exact Fin.ext (by exact_mod_cast (div_left_inj' hM.ne').mp e)

theorem mulCircle_net_card (m : ℕ) (hm : 1 < m) (n : ℕ) :
    ((m^n:ℕ):ℕ∞) ≤ netMaxcard (fun y : Circle => m • y) univ
      {p | dist p.1 p.2 < 1/(2*(m:ℝ))} n := by
  classical
  have hm₀ : 0 < m := by omega
  let grid : Fin (m^n) ↪ Circle := ⟨circleGrid m n,circleGrid_injective hm₀⟩
  let s : Finset Circle := Finset.univ.map grid
  have hnet : IsDynNetIn (fun y : Circle => m • y) univ
      {p | dist p.1 p.2 < 1/(2*(m:ℝ))} n s := by
    refine ⟨subset_univ _, fun x hx y hy hxy => disjoint_left.mpr fun z hz₁ hz₂ => ?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨k,hk,hsep⟩ := first_mulCircle_collision hm₀ hxy
      ((circleGrid_torsion hm₀ i).trans (circleGrid_torsion hm₀ j).symm)
    have hb₁ := mem_ball_dynEntourage.mp hz₁ k hk
    have hb₂ := mem_ball_dynEntourage.mp hz₂ k hk
    let T := fun a : Circle => m • a
    change dist ((T^[k]) (grid i)) ((T^[k]) z) < 1/(2*(m:ℝ)) at hb₁
    change dist ((T^[k]) (grid j)) ((T^[k]) z) < 1/(2*(m:ℝ)) at hb₂
    rw [dist_comm] at hb₂
    have ht := dist_triangle ((T^[k]) (grid i)) ((T^[k]) z) ((T^[k]) (grid j))
    have hd : 1/(2*(m:ℝ)) + 1/(2*(m:ℝ)) = 1/(m:ℝ) := by ring
    exact (not_lt_of_ge hsep) (ht.trans_lt (hd ▸ add_lt_add hb₁ hb₂))
  have h := hnet.card_le_netMaxcard
  simpa [s] using h

theorem mulCircle_log_le_entropy (m : ℕ) (hm : 1 < m) :
    (Real.log (m:ℝ):EReal) ≤ coverEntropy (fun y : Circle => m • y) univ := by
  let U : SetRel Circle Circle := {p | dist p.1 p.2 < 1/(2*(m:ℝ))}
  have hpos : 0 < 1/(2*(m:ℝ)) := by
    have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hU : U ∈ 𝓤 Circle := Metric.mem_uniformity_dist.mpr ⟨_,hpos,fun _ _ h => h⟩
  apply (netEntropyEntourage_le_coverEntropy _ _ hU).trans'
  change (Real.log (m:ℝ):EReal) ≤ ExpGrowth.expGrowthSup (fun n : ℕ => (netMaxcard (fun y : Circle => m • y) univ U n : ENNReal))
  have hg : (fun n : ℕ => (m:ENNReal)^n) ≤
      (fun n : ℕ => (netMaxcard (fun y : Circle => m • y) univ U n : ENNReal)) := by
    intro n
    simpa only [Nat.cast_pow,ENat.toENNReal_pow,ENat.toENNReal_coe,U] using
      ENat.toENNReal_mono (mulCircle_net_card m hm n)
  have he := ExpGrowth.expGrowthSup_monotone hg
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [ExpGrowth.expGrowthSup_pow,← ENNReal.ofReal_natCast,ENNReal.log_ofReal_of_pos hm₀] at he
  exact he

private theorem trapCore_restrict_preimage {X : Type*} {F : X→X} {B : Set X}
    (hb : MapsTo F B B) :
    trapCore (hb.restrict F B B) univ = (Subtype.val : B→X) ⁻¹' trapCore F B := by
  ext x
  change x ∈ trapCore (hb.restrict F B B) univ ↔ x.val ∈ trapCore F B
  simp only [mem_trapCore,forwardImage]
  have hs : Semiconj (Subtype.val : B→X) (hb.restrict F B B) F := fun _ => rfl
  constructor
  · intro h n
    obtain ⟨y,_,e⟩ := h n
    refine ⟨y.val,y.property,?_⟩
    rw [← hs.iterate_right n y,e]
  · intro h n
    obtain ⟨y,hy,e⟩ := h n
    refine ⟨⟨y,hy⟩,mem_univ _,Subtype.ext ?_⟩
    rw [hs.iterate_right n ⟨y,hy⟩]
    exact e

/-- On a compact forward invariant trap only the values of the
lift defect on that trap matter. A degree-one loop gives the
surjection on the maximal invariant core. -/
theorem compact_trap_entropy_of_expanding_lift {X : Type*} [UniformSpace X] [T2Space X]
    {F : X→X} {B : Set X} (hF : Continuous F) (hB : IsCompact B)
    (hTrap : MapsTo F B B) (m : ℕ) (hm : 1 < m) {φ : X→ℝ} (hφ : Continuous φ)
    {base : X→Circle} (hbaseC : Continuous base)
    (hbase : ∀ x ∈ B, base (F x)=m • base x+(φ x:Circle))
    (L : ℝ→X) (hL : ContinuousOn L (Icc 0 1)) (hloop : L 1=L 0)
    (hLbase : ∀ t∈Icc 0 1, base (L t)=(t:Circle)) (hLB : MapsTo L (Icc 0 1) B) :
    (Real.log (m:ℝ):EReal) ≤ coverEntropy F (trapCore F B) := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let f := hTrap.restrict F B B
  let b := base ∘ (Subtype.val : B→X)
  let d := φ ∘ (Subtype.val : B→X)
  have hf : Continuous f := (hF.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := hbaseC.comp continuous_subtype_val
  have hd : Continuous d := hφ.comp continuous_subtype_val
  obtain ⟨M,hM⟩ := (isCompact_univ.image hd.abs).bddAbove
  have hBound (s : B) : |d s| ≤ M := hM (mem_image_of_mem _ (mem_univ s))
  let π := expandingFactor f m d b
  have hπ := expandingFactor_continuous b hb hf hm hd hBound
  have hs := expanding_factor_semiconj (F:=f) b hm hBound (fun p : B => hbase p.1 p.2)
  let j (t : ℝ) : B := if ht : t∈Icc 0 1 then ⟨L t,hLB ht⟩ else ⟨L 0,hLB (by norm_num)⟩
  have hj (t : ℝ) (ht : t∈Icc 0 1) : (j t).val=L t := by unfold j; rw [dif_pos ht]
  have hjc : ContinuousOn j (Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hL.congr (fun t ht => hj t ht)
  have h₀ : (0:ℝ)∈Icc 0 1 := by norm_num
  have h₁ : (1:ℝ)∈Icc 0 1 := by norm_num
  have hjloop : j 1=j 0 := Subtype.ext ((hj 1 h₁).trans (hloop.trans (hj 0 h₀).symm))
  have hbasej : ∀ t∈Icc 0 1, b (j t)=(t:Circle) := fun t ht => by
    change base (j t).val=_
    rw [hj t ht,hLbase t ht]
  have hi : π '' (univ : Set B)=univ :=
    correction_image_onto_on_loop b hf hm hd hBound j hjc hjloop hbasej (mapsTo_univ _ _)
  have ho := factor_onto_core (F:=f) (m:=m) hπ hf isCompact_univ (mapsTo_univ _ _) hs (by omega) hi
  suffices e : coverEntropy (fun y : Circle => m • y) univ ≤ coverEntropy F (trapCore F B) from
    (mulCircle_log_le_entropy m hm).trans e
  rw [← coverEntropy_restrict_subset (trapCore_subset F B) hTrap,←trapCore_restrict_preimage hTrap,←ho]
  exact coverEntropy_image_le_of_uniformContinuous hs
    (CompactSpace.uniformContinuous_of_continuous hπ) _

/-- The real horizontal displacement after subtracting the lift's
integer degree. Its value is independent of the quotient representative. -/
def horizontalLiftDefect (L : LiftState→LiftState) (m : ℕ) (q : State) : ℝ :=
  let p := (liftProjection_openQuotient.surjective q).choose
  (L p).1-(m:ℝ)*p.1

theorem horizontalLiftDefect_projection {L : LiftState→LiftState} {m : ℕ}
    (hD : ExactPhysicalDeck L (m:ℤ)) (p : LiftState) :
    horizontalLiftDefect L m (liftProjection p)=(L p).1-(m:ℝ)*p.1 := by
  let q := (liftProjection_openQuotient.surjective (liftProjection p)).choose
  have hq : liftProjection q=liftProjection p :=
    (liftProjection_openQuotient.surjective (liftProjection p)).choose_spec
  obtain ⟨j,l,e⟩ := liftProjection_fiber_translation hq
  change (L q).1-(m:ℝ)*q.1=_
  rw [e,hD j l]
  simp only [deckTranslation,Prod.fst_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem horizontalLiftDefect_continuous {L : LiftState→LiftState} {m : ℕ}
    (hD : ExactPhysicalDeck L (m:ℤ)) (hL : Continuous L) :
    Continuous (horizontalLiftDefect L m) := by
  apply liftProjection_openQuotient.continuous_comp_iff.mp
  have e : horizontalLiftDefect L m ∘ liftProjection = fun p : LiftState => (L p).1-(m:ℝ)*p.1 :=
    funext (horizontalLiftDefect_projection hD)
  rw [e]
  exact hL.fst.sub (continuous_const.mul continuous_fst)

theorem horizontalLiftDefect_base_law {L : LiftState→LiftState} {m : ℕ}
    (hD : ExactPhysicalDeck L (m:ℤ)) (q : State) :
    (quotientPhysicalLift L q).1=m • q.1+(horizontalLiftDefect L m q:Circle) := by
  obtain ⟨p,rfl⟩ := liftProjection_openQuotient.surjective q
  rw [horizontalLiftDefect_projection hD,← quotientPhysicalLift_semiconj hD]
  change ((L p).1:Circle)=m • (p.1:Circle)+(((L p).1-(m:ℝ)*p.1 : ℝ):Circle)
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul,←AddCircle.coe_add]
  congr 1
  ring

/-- A degree-m horizontal lift gives an entropy lower bound on
the actual upper trapping core with the moving lower edge. -/
theorem moving_upper_core_log_entropy {L : LiftState→LiftState} {m : ℕ}
    (hm : 1 < m) (hD : ExactPhysicalDeck L (m:ℤ)) (hL : Continuous L)
    {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l)
    (hTrap : MapsTo (quotientPhysicalLift L) (movingUpperBand l) (movingUpperBand l)) :
    (Real.log (m:ℝ):EReal) ≤ coverEntropy (quotientPhysicalLift L)
      (trapCore (quotientPhysicalLift L) (movingUpperBand l)) := by
  let J (t : ℝ) : State := movingBarrierUnshiftQuotient l ((t:Circle),0,0)
  have hJ : Continuous J := (movingBarrierUnshiftQuotient_continuous hl hls).comp
    ((AddCircle.continuous_mk' (p:=1)).prodMk
      (continuous_const : Continuous (fun _ : ℝ => ((0:Circle),(0:ℝ)))))
  apply compact_trap_entropy_of_expanding_lift (base:=Prod.fst)
    (quotientPhysicalLift_continuous hL hD) (movingUpperBand_compact hl hls) hTrap m hm
    (horizontalLiftDefect_continuous hD hL) continuous_fst
    (fun q _ => horizontalLiftDefect_base_law hD q) J hJ.continuousOn
  · unfold J
    have e : ((1:ℝ):Circle)=0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨1,by simp⟩
    rw [e,AddCircle.coe_zero]
  · intro t _
    change (movingBarrierUnshiftQuotient l (liftProjection (t,0,0))).1=(t:Circle)
    unfold movingBarrierUnshiftQuotient
    rw [←quotientPhysicalLift_semiconj (movingBarrierUnshift_exactDeck hl)]
    rfl
  · intro t _
    change movingBarrierShiftQuotient l (movingBarrierUnshiftQuotient l ((t:Circle),0,0))∈upperBand
    rw [movingBarrierQuotient_left hl]
    change (0:ℝ)∈Icc 0 highTop
    constructor <;> norm_num

theorem compact_trap_core_entropy_le_conjugate {X Z : Type*}
    [UniformSpace X] [UniformSpace Z] (P : X ≃ₜ Z)
    {F : X→X} {G : Z→Z} (hP : Semiconj P F G) {B : Set X} (hB : IsCompact B)
    (hTrap : MapsTo F B B) :
    coverEntropy F (trapCore F B) ≤ coverEntropy G (trapCore G (P '' B)) := by
  have hS : Semiconj P.symm G F := by
    intro p
    apply P.injective
    rw [P.apply_symm_apply, hP (P.symm p), P.apply_symm_apply]
  have hIn : MapsTo G (P '' B) (P '' B) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨F p,hTrap hp,hP p⟩
  have hCore := Homeomorph.image_trapCore_semiconj P hP B
  have hInv : P.symm '' trapCore G (P '' B) = trapCore F B := by
    rw [←hCore,image_image]
    simp only [P.symm_apply_apply,image_id']
  rw [←hInv]
  exact coverEntropy_image_le_of_uniformContinuousOn_invariant hS
    ((hB.image P.continuous).uniformContinuousOn_of_continuous P.symm.continuous.continuousOn)
    (trapCore_subset G (P '' B)) hIn

namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The same entropy bound holds for the upper trapping core of
the original physical map. The upper trapping test can be
either strict precritically or the critical closed-band test. -/
theorem actual_physical_moving_upper_core_entropy {k : ℕ} (hk : 0 < k)
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D) (hSmall : newtonAxisJetFactor 3 s*D ≤ 1/2)
    (L : PhysicalSheetInput→LiftState) (hLC : Continuous L) {g : PhysicalSheetCenter→ℝ}
    (hg : ContDiff ℝ 3 g) (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (hX : ∀ p, L (p+(0,1))=L p+((((4*(k:ℤ)+1):ℤ):ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (μ : ℝ) {l : ℝ→ℝ} (hl : Periodic l 1) (hls : ContDiff ℝ 2 l) :
    let f := Y.frozenNormalizedLift hs hd hRoom L g μ
    let G := quotientPhysicalLift (barrierFixedMap (μ,Y.criticalAngleParameter) (physicalSheetMap L))
    let P := Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck μ
    (∀ x θ w, w∈Icc 0 highTop →
      shiftedFeedbackHeight f (movingBarrierGraph l) x θ w ∈ Icc 0 highTop) →
    (Real.log ((4*k+1:ℕ):ℝ):EReal) ≤ coverEntropy G (trapCore G (P '' movingUpperBand l)) := by
  dsimp only
  intro hTrap
  let f := Y.frozenNormalizedLift hs hd hRoom L g μ
  let m := 4*k+1
  have hCast : (m:ℤ)=4*(k:ℤ)+1 := by simp only [m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hD : ExactPhysicalDeck f (m:ℤ) := by
    rw [hCast]
    exact Y.frozenNormalizedLift_exact_deck hs hd hRoom L g (4*(k:ℤ)+1) μ hgDeck hX
      (physicalSheetMap_phase_unit_of_lift hΘ)
  have hC := Y.frozenNormalizedLift_continuous_of_lift hs hd hRoom L hLC g hg.continuous μ
  have hIn := movingUpperBand_map_of_height hD hl hTrap
  have hP := Y.physicalQuotientNormalization_semiconj hs hd hReal hRoom hSmall hg hgDeck μ L
    (4*(k:ℤ)+1) hX hΘ
  have he := moving_upper_core_log_entropy (by dsimp [m]; omega) hD hC hl hls hIn
  exact he.trans (compact_trap_core_entropy_le_conjugate _ hP (movingUpperBand_compact hl hls) hIn)

#print axioms actual_physical_moving_upper_core_entropy

end NewtonLimitState.AnalyticRead
end CoupledNewtonData

#print axioms mulCircle_net_card
#print axioms mulCircle_log_le_entropy
#print axioms horizontalLiftDefect_projection
#print axioms compact_trap_core_entropy_le_conjugate
#print axioms compact_trap_entropy_of_expanding_lift
#print axioms moving_upper_core_log_entropy

end
end BasinCrisis
