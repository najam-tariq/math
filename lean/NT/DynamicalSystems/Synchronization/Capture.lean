import NT.DynamicalSystems.Synchronization.ClusterCycle
import NT.DynamicalSystems.Synchronization.ClockCoordinates

namespace Mirollo

open Finset
noncomputable section

def renormalize (q : ℝ) (t : Voltages) : Voltages := fun i => t i/q

/-- Initial timers one short free drift before the center of the
first cascade. The interval box makes no equality assumptions. -/
def timerCenter (i : V) : ℝ :=
  if i=leader then 6/5
  else if i∈bClique then 108/25
  else if i=hub then 177/25
  else 39/25

def timerBox (t : Voltages) : Prop := ∀ i, |t i-timerCenter i|<(1:ℝ)/100000

theorem box_nonempty : timerBox timerCenter := by
  intro i
  norm_num

private theorem leader_a : leader∈aClique := by decide
private theorem leader_not_b : leader∉bClique := by decide
private theorem hub_not_b : hub∉bClique := by decide
private theorem leader_ne_hub : leader≠hub := by decide

private theorem center_leader : timerCenter leader=6/5 := by simp [timerCenter]

private theorem center_b (i : V) (hi : i∈bClique) : timerCenter i=108/25 := by
  have hn : i≠leader := fun h => leader_not_b (h ▸ hi)
  simp [timerCenter,hn,hi]

private theorem center_hub_eq : timerCenter hub=177/25 := by
  simp [timerCenter,Ne.symm leader_ne_hub,hub_not_b]

private theorem center_other_a (i : V) (ha : i∈aClique) (hn : i≠leader) :
    timerCenter i=39/25 := by
  have h' : i∉bClique ∧ i≠hub := by
    rcases memberships i with r | r | r
    · exact r.2
    · exact (r.2.1 ha).elim
    · exact (r.2.1 ha).elim
  simp [timerCenter,hn,h'.1,h'.2]

private theorem inequalities_of_box (t : Voltages) (h : timerBox t) (i : V) :
    timerCenter i-(1:ℝ)/100000<t i ∧ t i<timerCenter i+(1:ℝ)/100000 := by
  rcases abs_lt.mp (h i) with ⟨hl,hr⟩
  exact ⟨by linarith only [hl],by linarith only [hr]⟩

theorem box_valid (t : Voltages) (h : timerBox t) :
    ∀ i, 1<t i ∧ t i<α := by
  intro i
  have hi := inequalities_of_box t h i
  rcases memberships i with r | r | r
  · by_cases hl : i=leader
    · subst i
      rw [center_leader] at hi
      norm_num [α] at *
      exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
    · rw [center_other_a i r.1 hl] at hi
      norm_num [α] at *
      exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  · rw [center_b _ r.1] at hi
    norm_num [α] at *
    exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
  · obtain ⟨rfl,_,_⟩ := r
    rw [center_hub_eq] at hi
    norm_num [α] at *
    exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩

theorem capture_box (t : Voltages) (h : timerBox t) :
    Event 1 t (t leader) aHub (post t (t leader) aHub) ∧
      BStart (renormalize (t leader) (post t (t leader) aHub)) := by
  let q := t leader
  have hq := inequalities_of_box t h leader
  rw [center_leader] at hq
  have h1 : 1<q := by dsimp [q]; linarith only [hq.1]
  have h0 : 0≤q := (zero_lt_one.trans h1).le
  have hb (i : V) (hi : i∈bClique) : (108:ℝ)/25-(1:ℝ)/100000<t i ∧
      t i<(108:ℝ)/25+(1:ℝ)/100000 := by
    simpa only [center_b i hi] using inequalities_of_box t h i
  have hh := inequalities_of_box t h hub
  rw [center_hub_eq] at hh
  have ha (i : V) (hi : i∈aClique) (hn : i≠leader) :
      (39:ℝ)/25-(1:ℝ)/100000<t i ∧ t i<(39:ℝ)/25+(1:ℝ)/100000 := by
    simpa only [center_other_a i hi hn] using inequalities_of_box t h i
  have hmin : ∀ i, q≤t i := by
    intro i
    rcases memberships i with hA | hB | hC
    · by_cases hl : i=leader
      · subst i
        rfl
      · dsimp [q]; linarith only [hq.2,(ha i hA.1 hl).1]
    · dsimp [q]; linarith only [hq.2,(hb i hB.1).1]
    · rw [hC.1]
      dsimp [q]; linarith only [hq.2,hh.1]
  have hseed : leader∈rounds t q 1 := by
    change leader∈grow t q ∅
    exact grow_mem.mpr (Or.inr (by dsimp [q]; simp [received]))
  have stepA : aClique⊆rounds t q 2 := by
    intro i hi
    by_cases he : i=leader
    · subst i
      exact (rounds_monotone t q (by norm_num : (1:ℕ)≤2)) hseed
    · change i∈rounds t q (1+1)
      rw [rounds_succ]
      apply grow_mem.mpr
      refine Or.inr ?_
      have hm := received_mono (singleton_subset_iff.mpr hseed) i
      rw [receiving_leader,if_pos (Or.inl ⟨hi,he⟩)] at hm
      have hc : (1:ℝ)≤(received (rounds t q 1) i:ℝ) := by exact_mod_cast hm
      have hd := mul_le_mul_of_nonneg_left hc (mul_nonneg β_nonneg h0)
      dsimp [q] at *
      unfold β at hd ⊢
      linarith only [(ha i hi he).2,hq.1,hd]
  have stepHub : hub∈rounds t q 3 := by
    change hub∈rounds t q (2+1)
    rw [rounds_succ]
    apply grow_mem.mpr
    refine Or.inr ?_
    have hm := received_mono stepA hub
    rw [receiving_a,if_pos rfl] at hm
    have hc : (9:ℝ)≤(received (rounds t q 2) hub:ℝ) := by exact_mod_cast hm
    have hd := mul_le_mul_of_nonneg_left hc (mul_nonneg β_nonneg h0)
    dsimp [q] at *
    unfold β at hd ⊢
    linarith only [hh.2,hq.1,hd]
  have hevents : fires t q=aHub := by
    apply fire_exact t h0 aHub (k:=3) (by norm_num)
    · intro i hi
      rw [aHub,Finset.mem_union,hubSet,Finset.mem_singleton] at hi
      rcases hi with hi|rfl
      · exact (rounds_monotone t q (by norm_num : (2:ℕ)≤3)) (stepA hi)
      · exact stepHub
    · intro i hi
      have ib : i∈bClique := by
        by_contra hn
        exact hi ((aHub_not_b i).mpr hn)
      have hn : i≠hub := fun hh' => hub_not_b (hh' ▸ ib)
      have ha' : i∉aClique := fun ha' => hi (Finset.mem_union_left _ ha')
      rw [receiving_ahub,if_neg hn,if_neg ha']
      dsimp [q]
      unfold β
      linarith only [(hb i ib).1,hq.2]
  have hp : 0<q := zero_lt_one.trans h1
  refine ⟨⟨h1,hmin,⟨leader,rfl⟩,hevents,rfl⟩,?_,?_⟩
  · intro i ib
    have hn : i≠hub := fun he => hub_not_b (he ▸ ib)
    have hna : i∉aClique := by
      intro hx
      exact ((aHub_not_b i).mp (Finset.mem_union_left _ hx)) ib
    have hi : i∉aHub := fun he => ((aHub_not_b i).mp he) ib
    unfold renormalize
    rw [post,if_neg hi,receiving_ahub,if_neg hn,if_neg hna]
    change J ((t i-β*q*(1:ℕ))/q)
    simp only [Nat.cast_one,mul_one]
    constructor
    · apply (le_div_iff₀ hp).mpr
      dsimp [q]
      unfold β
      linarith only [(hb i ib).1,hq.2]
    · apply (div_le_iff₀ hp).mpr
      dsimp [q]
      unfold β
      linarith only [(hb i ib).2,hq.1]
  · intro i hi
    have ha' := (aHub_not_b i).mpr hi
    unfold renormalize
    rw [post,if_pos ha']
    exact mul_div_cancel_right₀ _ hp.ne'

#print axioms capture_box

end
end Mirollo
