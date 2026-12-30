import NT.MetricGeometry.SparseBranches.InverseLimitSections
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
namespace SparseBranching
noncomputable section

def edgeInterval (n : ℕ) (i : Fin (2^n)) : Set RealPosition :=
  {x | (i.val:ℝ)≤(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val≤(i.val:ℝ)+1}

def edgeArc (n : ℕ) (e : Edges n) : Set (Point n) :=
  (fun x => pointAt x e.2) '' edgeInterval n e.1

def edgeFiber (n : ℕ) (e : Edges n) : Set TowerLimit := project n ⁻¹' edgeArc n e

theorem edgeIntervals_cover (n : ℕ) (x : RealPosition) :
    ∃ i, x∈edgeInterval n i := by
  let N := 2^n
  let X := (N:ℝ)*x.val
  let q := min ⌊X⌋₊ (N-1)
  have hN : 0<N := by unfold N; positivity
  have hNR : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hX : 0≤X := mul_nonneg hNR.le x.property.1
  have hXN : X≤(N:ℝ) := by
    unfold X
    exact (mul_le_mul_of_nonneg_left x.property.2 hNR.le).trans_eq (mul_one _)
  have hq : q<N := lt_of_le_of_lt (min_le_right _ _) (by omega)
  refine ⟨⟨q,hq⟩,?_⟩
  change (q:ℝ)≤(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val≤(q:ℝ)+1
  have he : (2:ℝ)^n*x.val=X := by simp only [X,N,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  by_cases hm : ⌊X⌋₊≤N-1
  · dsimp only [q]
    rw [min_eq_left hm]
    exact ⟨Nat.floor_le hX,(Nat.lt_floor_add_one _).le⟩
  · dsimp only [q]
    rw [min_eq_right (by omega)]
    have hh : 1≤N := by omega
    rw [Nat.cast_sub hh,Nat.cast_one]
    have hf := Nat.floor_le hX
    have hle : (N:ℝ)≤(⌊X⌋₊:ℝ) := by exact_mod_cast (by omega : N≤⌊X⌋₊)
    exact ⟨by linarith only [hf,hle],by linarith only [hXN]⟩

theorem edgeArcs_cover (n : ℕ) (p : Point n) : ∃ e, p∈edgeArc n e := by
  obtain ⟨i,hi⟩ := edgeIntervals_cover n (pointRaw p).1
  exact ⟨(i,(pointRaw p).2),(pointRaw p).1,hi,pointAt_pointRaw p⟩

theorem edgeFiber_cover (n : ℕ) : (univ : Set TowerLimit) ⊆ ⋃ e, edgeFiber n e := by
  intro p _
  obtain ⟨e,he⟩ := edgeArcs_cover n (project n p)
  exact mem_iUnion.mpr ⟨e,he⟩

theorem edgeArc_dist_le (n : ℕ) (e : Edges n) {p q : Point n}
    (hp : p∈edgeArc n e) (hq : q∈edgeArc n e) : dist p q≤radius n := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  rw [(pointAt_isometry e.2).dist_eq]
  change |x.val-y.val|≤radius n
  have hN : 0<(2:ℝ)^n := by positivity
  have h : |(2:ℝ)^n*x.val-(2:ℝ)^n*y.val|≤1 := by
    rw [abs_le]
    change (e.1.val:ℝ)≤(2:ℝ)^n*x.val ∧ (2:ℝ)^n*x.val≤(e.1.val:ℝ)+1 at hx
    change (e.1.val:ℝ)≤(2:ℝ)^n*y.val ∧ (2:ℝ)^n*y.val≤(e.1.val:ℝ)+1 at hy
    exact ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  rw [← mul_sub,abs_mul,abs_of_pos hN] at h
  unfold radius
  rw [one_div,inv_pow,← one_div]
  exact (le_div_iff₀ hN).mpr (by simpa only [mul_comm] using h)

theorem edgeFiber_ediam (n : ℕ) (e : Edges n) :
    Metric.ediam (edgeFiber n e)≤ENNReal.ofReal (3*radius n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro p hp q hq
  have h₁ := project_dist_error n p q
  have h₂ := edgeArc_dist_le n e hp hq
  have h₃ := distortionBudget_le n
  linarith only [h₁,h₂,h₃]

lemma scale_cover_weight (s : ℝ) (n : ℕ) :
    (Fintype.card (Edges n):ℝ)*(3*radius n)^s =
      (3:ℝ)^s*Real.exp (Real.log 2*((n.sqrt:ℝ)-(s-1)*(n:ℝ))) := by
  have h2 : 0<(2:ℝ) := by norm_num
  have hrad : radius n=(2:ℝ)^(-(n:ℝ)) := by
    rw [Real.rpow_neg h2.le,Real.rpow_natCast,radius,one_div,inv_pow]
  rw [edges_card,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (radius_pos n).le,hrad,
    ← Real.rpow_mul h2.le,← Real.rpow_def_of_pos h2,← Real.rpow_natCast]
  rw [mul_left_comm,← Real.rpow_add h2]
  push_cast
  congr 2
  ring

local instance limitMeasurableSpace : MeasurableSpace TowerLimit := borel TowerLimit
local instance limitBorelSpace : BorelSpace TowerLimit := ⟨rfl⟩

theorem towerLimit_hausdorffMeasure_eq_zero {s : ℝ} (hs : 1<s) :
    μH[s] (univ : Set TowerLimit)=0 := by
  have hr : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => ENNReal.ofReal (3*radius n)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,ENNReal.coe_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(3:ℝ))).mul hr)
  have hb : Tendsto (fun n => ENNReal.ofReal ((Fintype.card (Edges n):ℝ)*(3*radius n)^s))
      atTop (𝓝 0) := by
    simpa only [scale_cover_weight,ENNReal.ofReal_zero,ENNReal.coe_zero] using ENNReal.tendsto_ofReal (coverBudget_tends_zero hs)
  have hle : ∀ᶠ n in atTop, (∑ e : Edges n, Metric.ediam (edgeFiber n e)^s) ≤
      ENNReal.ofReal ((Fintype.card (Edges n):ℝ)*(3*radius n)^s) := by
    apply Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ _ : Edges n, ENNReal.ofReal (3*radius n)^s :=
        Finset.sum_le_sum fun e _ => ENNReal.rpow_le_rpow (edgeFiber_ediam n e) (by linarith)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (radius_pos n).le) (by linarith),
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact le_antisymm ((Measure.hausdorffMeasure_le_liminf_sum s univ _ ht edgeFiber
    (Eventually.of_forall edgeFiber_ediam) (Eventually.of_forall edgeFiber_cover)).trans
      ((liminf_le_liminf hle).trans_eq hb.liminf_eq)) bot_le

theorem towerLimit_dimH : dimH (univ : Set TowerLimit)=1 := by
  apply le_antisymm
  · apply dimH_le
    intro d hd
    by_contra! h
    have hd' : (1:ℝ)<(d:ℝ) := by exact_mod_cast h
    rw [towerLimit_hausdorffMeasure_eq_zero hd'] at hd
    exact ENNReal.zero_ne_top hd
  · let i : RealPosition → TowerLimit :=
      fun x => levelSection 0 (pointAt x (fun _ => false))
    have hi : Isometry i :=
      (levelSection_isometry 0).comp (pointAt_isometry (fun _ : BranchBit 0 => false))
    have hI : dimH (Icc (0:ℝ) 1)=1 := by
      rw [Real.dimH_of_nonempty_interior,Module.finrank_self,Nat.cast_one]
      rw [interior_Icc]
      exact nonempty_Ioo.mpr (by norm_num)
    have hp : (Subtype.val : RealPosition → ℝ) '' univ = Icc 0 1 := by
      rw [image_univ,Subtype.range_coe]
    have hr : dimH (univ : Set RealPosition)=1 := by
      rw [← isometry_subtype_coe.dimH_image,hp,hI]
    rw [← hr,← hi.dimH_image]
    exact dimH_mono (subset_univ _)

#print axioms edgeFiber_ediam
#print axioms towerLimit_dimH

end
end SparseBranching
