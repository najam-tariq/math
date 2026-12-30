import NT.StatisticsAndLearning.GibbsFilter.Readings

namespace ParticleGibbs
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

def complementPath : (t : ℕ) → Path t ≃ Path t
  | 0 => Equiv.refl _
  | t+1 => (complementPath t).prodCongr Equiv.boolNot

theorem trans_complement (t : ℕ) (θ : Bool) (x : Path t) (y : Bool) :
    transProb t (!θ) (complementPath t x) (!y)=transProb t θ x y := by
  cases t with
  | zero => cases θ <;> cases y <;> norm_num [transProb]
  | succ n =>
    have hEq : last (n+1) (complementPath (n+1) x) = !(last (n+1) x) := rfl
    cases θ <;> cases y <;> cases h : last (n+1) x <;>
      norm_num [transProb,bit,hEq,h]

theorem weight_complement (z v : ℕ → Bool) (t : ℕ) (θ y : Bool) :
    obsWeight (positiveData (fun i => !(z i)) (fun i => !(v i))) t (!θ) (!y) =
      obsWeight (positiveData z v) t θ y := by
  cases θ <;> cases y <;> cases hz : z t <;> cases hv : v t <;>
    norm_num [obsWeight,positiveData,hz,hv,sensorProb,bit]

theorem marginal_complement (z v : ℕ → Bool) (t : ℕ) (θ : Bool) :
    marginalJoint (positiveData (fun i => !(z i)) (fun i => !(v i))) t (!θ) =
      marginalJoint (positiveData z v) t θ := by
  have h (x : Path t) :
      pathJoint (positiveData (fun i => !(z i)) (fun i => !(v i))) t (complementPath t x) (!θ) =
        pathJoint (positiveData z v) t x θ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rcases x with ⟨x,y⟩
      change pathJoint (positiveData (fun i => !(z i)) (fun i => !(v i))) t (complementPath t x) (!θ)*
        transProb t (!θ) (complementPath t x) (!y)*
        obsWeight (positiveData (fun i => !(z i)) (fun i => !(v i))) t (!θ) (!y) =
        pathJoint (positiveData z v) t x θ*transProb t θ x y*obsWeight (positiveData z v) t θ y
      rw [ih,trans_complement,weight_complement]
  unfold marginalJoint
  rw [←(complementPath t).sum_comp]
  simp_rw [h]

theorem post_complement (z v : ℕ → Bool) (t : ℕ) (θ : Bool) :
    post (positiveData (fun i => !(z i)) (fun i => !(v i))) t (!θ) =
      post (positiveData z v) t θ := by
  unfold post
  rw [marginal_complement,evidence_marginal,evidence_marginal,Fintype.sum_bool,Fintype.sum_bool]
  have hf := marginal_complement z v t false
  have ht := marginal_complement z v t true
  simp only [Bool.not_false,Bool.not_true] at hf ht
  rw [hf,ht,add_comm]

theorem squaredOdds_complement (z v : ℕ → Bool) (s t : ℕ) :
    squaredOdds (positiveData (fun i => !(z i)) (fun i => !(v i))) s t =
      squaredOdds (positiveData z v) s t := by
  unfold squaredOdds
  rw [Fintype.sum_bool,Fintype.sum_bool]
  have hf (i : ℕ) := post_complement z v i false
  have ht (i : ℕ) := post_complement z v i true
  simp only [Bool.not_false,Bool.not_true] at hf ht
  rw [hf s,hf t,ht s,ht t,add_comm]

def wrongReading (θ z : Bool) : Bool := if θ then !z else z

theorem both_frequency_ratios (θ : Bool) (z v : ℕ → Bool)
    (h : Tendsto (observedFrequency (fun t => wrongReading θ (z t))) atTop (𝓝 (1/5))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, s ≤ t → squaredOdds (positiveData z v) s t ≤ C := by
  cases θ
  · exact squared_odds_of_frequency z v h
  · obtain ⟨C,hC,hB⟩ := squared_odds_of_frequency (fun i => !(z i)) (fun i => !(v i)) h
    exact ⟨C,hC,fun s t he => squaredOdds_complement z v s t ▸ hB s t he⟩

end
end ParticleGibbs
