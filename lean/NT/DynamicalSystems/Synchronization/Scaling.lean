import NT.DynamicalSystems.Synchronization.Capture

namespace Mirollo

open Finset
noncomputable section

theorem grow_scale (t : Voltages) {q c : ℝ} (hc : 0<c) (S : Finset V) :
    grow (c•t) (c*q) S=grow t q S := by
  ext i
  rw [grow_mem,grow_mem]
  rw [show c*q+β*(c*q)*(received S i:ℝ)=c*(q+β*q*(received S i:ℝ)) by ring]
  simp [Pi.smul_apply,smul_eq_mul,mul_le_mul_iff_right₀ hc]

theorem rounds_scale (t : Voltages) {q c : ℝ} (hc : 0<c) (n : ℕ) :
    rounds (c•t) (c*q) n=rounds t q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds_succ,rounds_succ,ih,grow_scale _ hc]

theorem post_scale (t : Voltages) (q c : ℝ) (S : Finset V) :
    post (c•t) (c*q) S=c•post t q S := by
  funext i
  by_cases hi : i∈S <;> simp [post,hi,Pi.smul_apply,smul_eq_mul] <;> ring

theorem Event.scale {clock q : ℝ} {t t' : Voltages} {S : Finset V}
    (h : Event clock t q S t') {c : ℝ} (hc : 0<c) :
    Event (c*clock) (c•t) (c*q) S (c•t') := by
  refine ⟨mul_lt_mul_of_pos_left h.tpos hc,?_,?_,?_,?_⟩
  · intro i
    exact mul_le_mul_of_nonneg_left (h.next i) hc.le
  · obtain ⟨i,hi⟩ := h.natural
    exact ⟨i,by change c*t i=c*q; rw [hi]⟩
  · exact (rounds_scale t hc 14).trans h.closure
  · rw [post_scale,h.reset]

theorem Event.deterministic {clock q v : ℝ} {t a b : Voltages} {S T : Finset V}
    (h : Event clock t q S a) (h' : Event clock t v T b) : q=v ∧ S=T ∧ a=b := by
  obtain ⟨i,hi⟩ := h.natural
  obtain ⟨j,hj⟩ := h'.natural
  have hq : q=v := by
    have hi' := h'.next i
    have hj' := h.next j
    rw [hi] at hi'
    rw [hj] at hj'
    exact le_antisymm hj' hi'
  have he : Event clock t q T b := hq.symm ▸ h'
  have hS := h.closure.symm.trans he.closure
  rw [←hS] at he
  exact ⟨hq,hS,h.reset.symm.trans he.reset⟩

def sectionState (u : ℝ) : Voltages := clusterState α u α

theorem section_BStart {u : ℝ} (h : J u) : BStart (sectionState u) := by
  constructor
  · intro i hi
    simpa [sectionState,clusterState,hi] using h
  · intro i hi
    simp only [sectionState,clusterState,if_neg hi,ite_self]

structure Cycle (t : Voltages) (u : ℝ) : Prop where
  window : J u
  first : Event 1 t u bClique (clusterState α (α*u) (hubClock u))
  second : Event u (clusterState α (α*u) (hubClock u)) (hubClock u) hubSet
    (clusterState (aClock u) (bAfterHub u) (α*hubClock u))
  third : Event (hubClock u) (clusterState (aClock u) (bAfterHub u) (α*hubClock u))
    (aClock u) aHub (aClock u • sectionState (nextParameter u))

theorem cycle_of_min {t : Voltages} (h : BStart t) {j : V} (hj : j∈bClique)
    (hm : ∀ i∈bClique,t j≤t i) : Cycle t (t j) := by
  have hu := h.1 j hj
  refine ⟨hu,b_event t h j hj hm,hub_event hu,?_⟩
  have heq : clusterState (α*aClock (t j)) (bAfterReturn (t j)) (α*aClock (t j)) =
      aClock (t j) • sectionState (nextParameter (t j)) := by
    funext i
    by_cases hi : i∈bClique
    · simp [clusterState,sectionState,hi,Pi.smul_apply,smul_eq_mul,nextParameter]
      field_simp [(aClock_pos hu).ne']
    · simp only [sectionState,clusterState,if_neg hi,ite_self,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [← heq]
  exact return_event hu

theorem cycle_of_start {t : Voltages} (h : BStart t) : ∃ u, Cycle t u := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image bClique t b_nonempty
  exact ⟨t j,cycle_of_min h hj hm⟩

theorem canonical_cycle {u : ℝ} (hu : J u) : Cycle (sectionState u) u := by
  have hj : (9:V)∈bClique := by decide
  have he (i : V) (hi : i∈bClique) : sectionState u i=u := by
    simp [sectionState,clusterState,hi]
  simpa only [he _ hj] using
    (cycle_of_min (section_BStart hu) hj (fun i hi => by rw [he _ hj,he _ hi]))

#print axioms Event.scale
#print axioms Event.deterministic
#print axioms cycle_of_start

end
end Mirollo
