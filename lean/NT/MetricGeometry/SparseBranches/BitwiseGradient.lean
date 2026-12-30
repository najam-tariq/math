import NT.MetricGeometry.SparseBranches.UpperGradient

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SparseBranching
noncomputable section

/-- The first k bits have already been replaced from c; the
remaining stream is still read from b. -/
def spliceBits (b c : BitStream) (k : ℕ) : BitStream :=
  fun j => if j<k then c j else b j

@[simp] lemma spliceBits_zero (b c : BitStream) : spliceBits b c 0=b := by
  funext j
  simp [spliceBits]

lemma spliceBits_update (b c : BitStream) (k : ℕ) :
    spliceBits b c (k+1)=Function.update (spliceBits b c k) k (c k) := by
  funext j
  by_cases hj : j=k
  · subst j
    simp [spliceBits]
  · have hiff : j<k+1 ↔ j<k := by omega
    simp [spliceBits,hiff,hj]

lemma finiteBits_splice_at_square (b c : BitStream) (k : ℕ) :
    finiteBits (k^2) (spliceBits b c k)=finiteBits (k^2) c := by
  funext j
  have hj : j.val<k := by simpa only [Nat.sqrt_eq'] using j.isLt
  simp [finiteBits,spliceBits,hj]

theorem spliceBits_horizontal_tendsto (b c : BitStream) (x : RealPosition) :
    Tendsto (fun k => horizontalSheet (spliceBits b c k) x) atTop (𝓝 (horizontalSheet c x)) := by
  have hn : Tendsto (fun k : ℕ => k^2) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      change k≤k^2
      cases k with
      | zero => simp
      | succ k => nlinarith only [Nat.zero_le k]) tendsto_id
  have hδ := distortionBudget_tendsto_zero.comp hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk
  have he : project (k^2) (horizontalSheet (spliceBits b c k) x)=
      project (k^2) (horizontalSheet c x) := by
    change pointAt x (finiteBits (k^2) (spliceBits b c k))=pointAt x (finiteBits (k^2) c)
    rw [finiteBits_splice_at_square]
  have h := project_dist_error (k^2) (horizontalSheet (spliceBits b c k) x) (horizontalSheet c x)
  rw [he,dist_self,zero_add] at h
  exact h.trans_lt hk

lemma sum_birth_radii : Summable (fun j : ℕ => radius (birthLevel j)) := by
  have hmono : Antitone radius := by
    intro a b hab
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  apply Summable.of_nonneg_of_le (fun j => (radius_pos _).le) _ radius_summable
  intro j
  apply hmono
  unfold birthLevel
  nlinarith only [Nat.zero_le j]

theorem horizontalSheet_prefix_dist_bound (b c : BitStream) (x : RealPosition) :
    dist (horizontalSheet b x) (horizontalSheet c x)≤∑' j, 2*radius (birthLevel j) := by
  have hs : Summable (fun j : ℕ => 2*radius (birthLevel j)) := sum_birth_radii.mul_left _
  have hf (k : ℕ) :
      dist (horizontalSheet b x) (horizontalSheet (spliceBits b c k) x)≤
        ∑ j∈Finset.range k, 2*radius (birthLevel j) := by
    induction k with
    | zero => simp
    | succ k hk =>
      refine (dist_triangle _ (horizontalSheet (spliceBits b c k) x) _).trans ?_
      rw [Finset.sum_range_succ]
      refine add_le_add hk ?_
      rw [spliceBits_update]
      exact horizontalSheet_oneBit_dist_le (spliceBits b c k) k (c k) x
  apply le_of_tendsto' (tendsto_const_nhds.dist (spliceBits_horizontal_tendsto b c x))
  intro k
  exact (hf k).trans (hs.sum_le_tsum (Finset.range k) fun j _ => mul_nonneg (by norm_num) (radius_pos (birthLevel j)).le)

def chosenWormhole (x : RealPosition) (j : ℕ) : RealPosition :=
  Classical.choose (nearby_bitWormhole j x)

lemma chosenWormhole_mem (x : RealPosition) (j : ℕ) :
    chosenWormhole x j∈bitWormholes j :=
  (Classical.choose_spec (nearby_bitWormhole j x)).1

lemma chosenWormhole_near (x : RealPosition) (j : ℕ) :
    |x.val-(chosenWormhole x j).val|≤radius (birthLevel j) :=
  (Classical.choose_spec (nearby_bitWormhole j x)).2

def bitLegCost (g : TowerLimit→ℝ≥0∞) (x : RealPosition) (j : ℕ) (b : BitStream) : ℝ≥0∞ :=
  ∫⁻ t in uIcc x.val (chosenWormhole x j).val, g (horizontalCurve b t)

def spliceCost (g : TowerLimit→ℝ≥0∞) (x : RealPosition) (b c : BitStream) (j : ℕ) : ℝ≥0∞ :=
  if b j=c j then 0 else bitLegCost g x j (spliceBits b c j)+bitLegCost g x j (spliceBits b c (j+1))

lemma splice_bit_current (b c : BitStream) (j : ℕ) : spliceBits b c j j=b j := by
  simp [spliceBits]

lemma spliceBits_eq_next_of_same (b c : BitStream) {j : ℕ} (h : b j=c j) :
    spliceBits b c (j+1)=spliceBits b c j := by
  rw [spliceBits_update,← h,← splice_bit_current b c j,Function.update_eq_self]

theorem switch_splice_cost {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hg : IsArcUpperGradient f g) (x : RealPosition) (b c : BitStream) (j : ℕ) :
    edist (f (horizontalSheet (spliceBits b c j) x))
      (f (horizontalSheet (spliceBits b c (j+1)) x))≤spliceCost g x b c j := by
  by_cases he : b j=c j
  · rw [spliceBits_eq_next_of_same b c he,edist_self,spliceCost,if_pos he]
  · rw [spliceCost,if_neg he,spliceBits_update]
    exact switch_upperGradient hg (spliceBits b c j) j (c j) x (chosenWormhole x j)
      (chosenWormhole_mem x j)

/-- The entire infinite sheet change has an upper-gradient estimate
obtained by paying the two horizontal legs for each changed bit. -/
theorem splice_upperGradient_bound {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsArcUpperGradient f g) (x : RealPosition) (b c : BitStream) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet c x))≤∑' j, spliceCost g x b c j := by
  have h (k : ℕ) : edist (f (horizontalSheet b x)) (f (horizontalSheet (spliceBits b c k) x))≤
      ∑ j∈Finset.range k, spliceCost g x b c j := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ]
      exact (edist_triangle _ (f (horizontalSheet (spliceBits b c k) x)) _).trans
        (add_le_add hk (switch_splice_cost hg x b c k))
  have ht := hf.continuousAt.tendsto.comp (spliceBits_horizontal_tendsto b c x)
  apply le_of_tendsto' (tendsto_const_nhds.edist ht)
  intro k
  exact (h k).trans (ENNReal.sum_le_tsum (Finset.range k))

#print axioms spliceBits_horizontal_tendsto
#print axioms splice_upperGradient_bound

end
end SparseBranching
