/- Frozen reference for family 032. Keep separate from the candidate import graph. -/
import NT.NetworkScience.SynchronizationScore.Frequencies
import NT.NetworkScience.SynchronizationScore.Degree
import NT.NetworkScience.SynchronizationScore.SharpBound
import NT.NetworkScience.SynchronizationScore.WeightedStability
import NT.NetworkScience.SynchronizationScore.Poisson

namespace DCB
open Finset Set Filter
open scoped BigOperators Topology
noncomputable section

def CohesiveSync {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ta he : E→V) (w : V→ℝ) (γ : ℝ) : Prop :=
  ∃ p : V→ℝ, ∃ ν : ℝ,
    (∀ v,w v-divFlow ta he (fun e=>Real.sin (drop ta he p e)) v=ν) ∧
      ∀ e, |drop ta he p e|≤γ

theorem rotation_invariance {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ta he : E→V) (ω p : V→ℝ) (a : E→ℝ) (c : ℝ) :
    weightedField ta he ω a (p+fun _=>c)=weightedField ta he ω a p := by
  have hh : drop ta he (p+fun _=>c)=drop ta he p := by
    funext e
    simp only [drop,Pi.add_apply]
    ring
  simp only [weightedField,hh]

theorem cohesive_sync (h k : ℕ) :
    CohesiveSync tail head (omega h k) (Real.pi/3) :=
  ⟨truePhase h k,0,fun _=>sub_self _,fun e=>bounded_arc_phase h k (tail e) (head e)⟩

theorem witness_height {h k : ℕ} (hM : pathLength k≤2^h) : 0<h := by
  by_contra! hh
  have he : h=0 := by omega
  rw [he,pow_zero,pathLength] at hM
  omega

/-- The source's cohesion test fails for a concrete angle as well as
for mere frequency synchronization. The companion cannot lock in any
winding class. -/
theorem cohesive_threshold_false {h k : ℕ} (hM : (pathLength k:ℝ)≤leaves h)
    (hD : 1<bridgeDrop h k) :
    ¬∃ C : ℝ, ∀ (w : Vertex h k→ℝ) (s : ℝ), (∑ v,w v)=0 →
      HasScore tail head w s → (CohesiveSync tail head w (Real.pi/3) ↔ s<C) := by
  rintro ⟨C,hC⟩
  obtain ⟨hS,hT,_,hbad⟩ := matching_score_pair hM hD
  have h₁ := (hC _ _ (zero_sum_divFlow tail head _) hS).mp (cohesive_sync h k)
  obtain ⟨p,ν,hh, _⟩ := (hC _ _ (zero_sum_divFlow tail head _) hT).mpr h₁
  exact hbad ⟨p,ν,hh⟩

theorem source_threshold_false :
    ¬∃ C : ℝ, ∀ (w : Vertex 7 32→ℝ) (s : ℝ), (∑ v,w v)=0 →
      HasScore tail head w s → (CohesiveSync tail head w (Real.pi/3) ↔ s<C) := by
  have hM : (pathLength 32:ℝ)≤leaves 7 := by norm_num [pathLength,leaves]
  exact cohesive_threshold_false hM (bridgeDrop_gt_one _ hM)

/-- The same graph family combines bounded forcing, cohesive states,
equal-score obstruction and the optimal order on degree-three graphs. -/
theorem synchronized_family (C : ℝ) :
    ∃ h k : ℕ, 32≤k ∧ pathLength k≤2^h ∧ 2^h<2*pathLength k ∧
      (network h k).Connected ∧ (∀ v : Vertex h k,(incident tail head v).card≤3) ∧
      (∀ v, |omega h k v|≤(1+Real.sqrt 3)/2) ∧
      CohesiveSync tail head (omega h k) (Real.pi/3) ∧
      C<bridgeDrop h k ∧ HasScore tail head (omega h k) (bridgeDrop h k) ∧
      HasScore tail head (companion h k) (bridgeDrop h k) ∧
      ¬Synchronized tail head (companion h k) ∧
      (deficit/36)*Real.sqrt (Fintype.card (Vertex h k):ℝ)≤bridgeDrop h k ∧
      bridgeDrop h k≤(deficit/3)*Real.sqrt (Fintype.card (Vertex h k):ℝ) := by
  obtain ⟨h,k,hk,h₀,h₁,hC,hs,_⟩ := unbounded_scores C
  have hM : (pathLength k:ℝ)≤leaves h := by unfold leaves; exact_mod_cast h₀
  have hD : 1<bridgeDrop h k := by
    have hs : Real.sqrt 3<7/4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hk' : (32:ℝ)≤k := by exact_mod_cast hk
    have hK := mul_le_mul_of_nonneg_right hk' deficit_pos.le
    have hb := bridgeDrop_lower hM
    unfold deficit at hK hb
    linarith only [hs,hK,hb]
  exact ⟨h,k,hk,h₀,h₁,network_connected h k,incidence_card_at_most_three (witness_height h₀),
    omega_bounded h k,cohesive_sync h k,hC,hs,companion_score h k,companion_bad h k hD,
    estimated_size_order hk h₀ h₁⟩

/-- Relative openness in the balanced frequency space, with all
couplings kept equal to one. -/
theorem open_synchronized_high_scores (C : ℝ) :
    ∃ h k : ℕ, ∀ᶠ f : MeanZero (Vertex h k) in
      𝓝 (⟨omega h k,zero_sum_divFlow tail head _⟩ : MeanZero (Vertex h k)),
        CohesiveSync tail head (f:Vertex h k→ℝ) (Real.pi/2) ∧
          ∃ s : ℝ, C<s ∧ HasScore tail head (f:Vertex h k→ℝ) s := by
  obtain ⟨h,k,_,_,_,hC,_,_⟩ := unbounded_scores C
  let w : MeanZero (Vertex h k) := ⟨omega h k,zero_sum_divFlow tail head _⟩
  have hh : C < |drop tail head (linearPotential h k) bridge| := by
    rwa [linear_bridge,abs_of_nonneg (bridgeDrop_nonneg h k)]
  have hscore := open_high_score (tail : Arc h k→_) head (fun _=>drop_zero_constant _)
    (linearPotential h k) w bridge (witness_laplace h k) hh
  obtain ⟨_,_,hstab⟩ := stable_perturbations h k
  let g (f : MeanZero (Vertex h k)) : (Vertex h k→ℝ)×(Arc h k→ℝ) := (f,fun _=>1)
  have hg : Continuous g := continuous_subtype_val.prodMk continuous_const
  have hnear := (hg.continuousAt (x:=w)).eventually hstab
  refine ⟨h,k,?_⟩
  filter_upwards [hscore,hnear] with f hf hstab
  obtain ⟨q,_,hq,hq0,_⟩ := hstab f.property
  refine ⟨⟨q,0,?_,fun e=>(hq (tail e) (head e)).le⟩,hf⟩
  have heq : field tail head (f:Vertex h k→ℝ) q=0 := by
    simpa [g,weightedField,field] using hq0
  exact fun v=>congrFun heq v

#print axioms source_threshold_false
#print axioms synchronized_family
#print axioms open_synchronized_high_scores

end
end DCB
