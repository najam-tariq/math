import NT.NetworkScience.SynchronizationScore.Flow

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

theorem inverseLevel_nonneg (n : ℕ) : 0 ≤ inverseLevel n :=
  inv_nonneg.mpr (leaves_pos _).le

theorem inverseLevel_le_one (n : ℕ) : inverseLevel n≤1 :=
  (inv_le_one₀ (leaves_pos _)).2 (leaves_ge_one _)

theorem path_linear_bound {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h)
    (j : Fin (pathLength k)) :
    |pathForce k j.val-bridgeDrop h k/leaves h|<1 := by
  have hD : 0≤bridgeDrop h k/leaves h := div_nonneg (bridgeDrop_nonneg _ _) (leaves_pos _).le
  have hm : (3:ℝ)*(k:ℝ)≤leaves h := by
    have hl : (3:ℝ)*(k:ℝ)≤(pathLength k:ℝ) := by
      unfold pathLength
      push_cast
      linarith
    exact hl.trans hM
  have hl : bridgeDrop h k/leaves h≤deficit/3 := by
    apply (div_le_iff₀ (leaves_pos _)).2
    have hh := mul_le_mul_of_nonneg_left hm deficit_pos.le
    have hd := bridgeDrop_upper h k
    linarith only [hh,hd]
  have hF := pathForce_bounds j.isLt
  have hr : Real.sqrt 3/2<1 := by
    have hh := deficit_pos
    unfold deficit at hh
    linarith only [hh]
  apply abs_lt.mpr
  unfold deficit at hl
  exact ⟨by linarith only [hl,hF.1,hr],by linarith only [hD,hF.2]⟩

theorem edgeMax_eq {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) (hD : 1<bridgeDrop h k) :
    edgeMax (linearFlow h k)=bridgeDrop h k := by
  have hn := (bridgeDrop_nonneg h k)
  apply le_antisymm
  · apply edgeMax_le
    intro e
    rcases e with e|⟨s,c⟩|⟨a,j⟩
    · cases e
      change |drop tail head (linearPotential h k) bridge|≤_
      rw [linear_bridge,abs_of_nonneg hn]
    · change |drop tail head (linearPotential h k) (treeArc s c)|≤_
      rw [linear_tree,abs_mul,abs_neg,abs_of_nonneg hn,abs_of_nonneg (inverseLevel_nonneg _)]
      exact mul_le_of_le_one_right hn (inverseLevel_le_one _)
    · change |drop tail head (linearPotential h k) (pathArc a j)|≤_
      rw [linear_path]
      exact ((path_linear_bound hM j).trans hD).le
  · have hh := edgeMax_ge (linearFlow h k) bridge
    change |drop tail head (linearPotential h k) bridge|≤_ at hh
    rwa [linear_bridge,abs_of_nonneg hn] at hh

def companion (h k : ℕ) : Vertex h k→ℝ :=
  laplace tail head (spike (root h k false) (bridgeDrop h k))

theorem root_incident (h k : ℕ) : (incident tail head (root h k false)).Nonempty := by
  exact ⟨bridge,Finset.mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩

theorem companion_bad (h k : ℕ) (hD : 1<bridgeDrop h k) :
    ¬Synchronized tail head (companion h k) :=
  spike_not_synchronized tail head distinct_endpoints (root_incident h k) hD

theorem companion_score (h k : ℕ) :
    HasScore tail head (companion h k) (bridgeDrop h k) :=
  spike_score tail head distinct_endpoints (root_incident h k) (bridgeDrop_nonneg h k)

theorem witness_sync (h k : ℕ) : Synchronized tail head (omega h k) :=
  ⟨truePhase h k,0,fun _=>sub_self _⟩

theorem witness_score {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) (hD : 1<bridgeDrop h k) :
    HasScore tail head (omega h k) (bridgeDrop h k) :=
  ⟨linearPotential h k,witness_laplace h k,edgeMax_eq hM hD⟩

theorem bounded_arc_phase (h k : ℕ) (u v : Vertex h k) :
    |truePhase h k u-truePhase h k v|≤Real.pi/3 := by
  exact abs_le.mpr ⟨by linarith only [(truePhase_arc_bound h k u).1,(truePhase_arc_bound h k v).2],
    by linarith only [(truePhase_arc_bound h k u).2,(truePhase_arc_bound h k v).1]⟩

theorem matching_score_pair {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) (hD : 1<bridgeDrop h k) :
    HasScore tail head (omega h k) (bridgeDrop h k) ∧
    HasScore tail head (companion h k) (bridgeDrop h k) ∧
    Synchronized tail head (omega h k) ∧ ¬Synchronized tail head (companion h k) := by
  exact ⟨witness_score hM hD,companion_score _ _,witness_sync _ _,companion_bad _ _ hD⟩

theorem no_graph_threshold {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h) (hD : 1<bridgeDrop h k) :
    ¬∃ C : ℝ, ∀ (ω : Vertex h k→ℝ) (s : ℝ), HasScore tail head ω s →
      (Synchronized tail head ω ↔ s<C) := by
  rintro ⟨C,hC⟩
  obtain ⟨hS,hT,hgood,hbad⟩ := matching_score_pair hM hD
  exact hbad ((hC _ _ hT).mpr ((hC _ _ hS).mp hgood))

theorem literal_counterexample :
    ¬∃ C : ℝ, ∀ (ω : Vertex 7 32→ℝ) (s : ℝ), HasScore tail head ω s →
      (Synchronized tail head ω ↔ s<C) := by
  have hM : (pathLength 32:ℝ)≤leaves 7 := by norm_num [pathLength,leaves]
  exact no_graph_threshold hM (bridgeDrop_gt_one _ hM)

private theorem lt_two_pow_nat (n : ℕ) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

theorem power_two_cover (m : ℕ) (hm : 1<m) :
    ∃ h, m≤2^h ∧ 2^h<2*m := by
  let H : ∃ h : ℕ,m≤2^h := ⟨m,(lt_two_pow_nat m).le⟩
  let h := Nat.find H
  have hh : m≤2^h := Nat.find_spec H
  cases he : h with
  | zero =>
    rw [he,pow_zero] at hh
    omega
  | succ i =>
    have hlt : 2^i<m := by
      have hih : i < Nat.find H := by change i<h; omega
      exact lt_of_not_ge (Nat.find_min H hih)
    refine ⟨h,hh,?_⟩
    rw [he,pow_succ]
    omega

theorem unbounded_scores (C : ℝ) :
    ∃ h k : ℕ, 32≤k ∧ pathLength k≤2^h ∧ 2^h<2*pathLength k ∧
      C<bridgeDrop h k ∧ HasScore tail head (omega h k) (bridgeDrop h k) ∧
      Synchronized tail head (omega h k) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*C/deficit)
  let k := n+32
  have hk : 32≤k := by omega
  have hkC : 4*C/deficit < (k:ℝ) := by
    exact hn.trans_le (by exact_mod_cast (show n≤k by omega))
  obtain ⟨h,h₀,h₁⟩ := power_two_cover (pathLength k) (by unfold pathLength; omega)
  have hm : (pathLength k:ℝ)≤leaves h := by unfold leaves; exact_mod_cast h₀
  have hb := bridgeDrop_lower hm
  have hD : 1<bridgeDrop h k := by
    have hs : Real.sqrt 3<7/4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hk' : (32:ℝ)≤k := by exact_mod_cast hk
    have hK := mul_le_mul_of_nonneg_right hk' deficit_pos.le
    unfold deficit at hK hb
    linarith only [hs,hK,hb]
  have hq : 4*C < (k:ℝ)*deficit := (div_lt_iff₀ deficit_pos).1 hkC
  exact ⟨h,k,hk,h₀,h₁,by linarith only [hq,hb],witness_score hm hD,witness_sync _ _⟩

private theorem vertex_bounds {h k : ℕ} (hk : 1≤k) (h0 : pathLength k≤2^h)
    (h1 : 2^h<2*pathLength k) :
    (9:ℝ)*(k:ℝ)^2 ≤ Fintype.card (Vertex h k) ∧
      (Fintype.card (Vertex h k):ℝ)≤81*(k:ℝ)^2 := by
  have hm₀ : (pathLength k:ℝ)≤leaves h := by unfold leaves; exact_mod_cast h0
  have hm₁ : leaves h<(2:ℝ)*(pathLength k:ℝ) := by unfold leaves; exact_mod_cast h1
  have hh : (1:ℝ)≤k := by exact_mod_cast hk
  have hp : (0:ℝ)≤pathLength k := Nat.cast_nonneg _
  have hP : (0:ℝ)≤(pathLength k:ℝ)+3 := by positivity
  have hlow := mul_le_mul_of_nonneg_right hm₀ hP
  have hhigh := mul_le_mul_of_nonneg_right hm₁.le hP
  have he : (Fintype.card (Vertex h k):ℝ)=leaves h*((pathLength k:ℝ)+3)-2 := by
    rw [vertex_count]
    have hp2 : 1≤(2:ℕ)^(h+1) := Nat.one_le_two_pow
    have hp1 : 1≤pathLength k := pathLength_pos _
    push_cast [Nat.cast_sub hp2,Nat.cast_sub hp1]
    unfold leaves
    rw [pow_succ]
    ring
  unfold pathLength at *
  push_cast at *
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg _
  constructor <;> nlinarith only [he,hlow,hhigh,hh,sq_nonneg ((k:ℝ)-1),
    mul_nonneg hk0 (sub_nonneg.mpr hh)]

theorem estimated_size_order {h k : ℕ} (hk : 32≤k) (h0 : pathLength k≤2^h)
    (h1 : 2^h<2*pathLength k) :
    (deficit/36)*Real.sqrt (Fintype.card (Vertex h k):ℝ)≤bridgeDrop h k ∧
      bridgeDrop h k≤(deficit/3)*Real.sqrt (Fintype.card (Vertex h k):ℝ) := by
  have hn := vertex_bounds (by omega : 1≤k) h0 h1
  have hm : (pathLength k:ℝ)≤leaves h := by unfold leaves; exact_mod_cast h0
  have h₁ := bridgeDrop_lower hm
  have h₂ := bridgeDrop_upper h k
  let n : ℝ := Fintype.card (Vertex h k)
  have hN : 0≤n := Nat.cast_nonneg _
  have hn₁ : 3*(k:ℝ)≤Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) hN).2
    nlinarith only [hn.1]
  have hn₂ : Real.sqrt n≤9*(k:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [hn.2]
  have hl := mul_le_mul_of_nonneg_left hn₂ (show 0≤deficit/36 by positivity [deficit_pos])
  have hu := mul_le_mul_of_nonneg_left hn₁ (show 0≤deficit/3 by positivity [deficit_pos])
  exact ⟨by linarith only [hl,h₁],by linarith only [hu,h₂]⟩

#print axioms literal_counterexample
#print axioms unbounded_scores
#print axioms estimated_size_order

end
end DCB
