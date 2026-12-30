import NT.NetworkScience.SynchronizationScore.Topology
import NT.NetworkScience.SynchronizationScore.Operators

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

/-- An incident edge occupies one of three slots. At a tree vertex the
two child slots are distinguished by the last address bit. -/
def slot {h k : ℕ} (v : Vertex h k) (e : Arc h k) : ℕ :=
  if e=bridge then 0
  else if rank v<h then
    if tail e=v then 1+address (head e)%2 else 0
  else if h+pathLength k<rank v then
    if head e=v then 1+address (tail e)%2 else 0
  else
    if tail e=v then 1 else 0

theorem slot_lt_three {h k : ℕ} (v : Vertex h k) (e : Arc h k) :
    slot v e<3 := by
  unfold slot
  split
  · omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · split <;> omega

private theorem slot_nonbridge_ne_bridge {h k : ℕ} (hpos : 0<h) {v : Vertex h k} {e : Arc h k}
    (hb : v=root h k false ∨ v=root h k true)
    (hne : e≠bridge) (hi : tail e=v ∨ head e=v) :
    slot v e≠0 := by
  have hs := rank_nonbridge hne
  rcases hb with hv | hv
  · have hr : rank v=0 := by rw [hv]; rfl
    have ht : tail e=v := by
      rcases hi with ht|hh
      · exact ht
      · rw [hh,hr] at hs
        omega
    simp [slot,hne,hr,hpos,ht]
  · have hr : rank v=h+pathLength k+h := by
      rw [hv]
      change h+pathLength k+(h-0)=_
      omega
    have hh : head e=v := by
      rcases hi with ht|hh
      · have h := rank_bounded (head e)
        rw [ht,hr] at hs
        omega
      · exact hh
    have hl : ¬rank v<h := by omega
    have hr' : h+pathLength k<rank v := by omega
    simp [slot,hne,hl,hr',hh]

private theorem slots_same_tail {h k : ℕ} {v : Vertex h k} {e f : Arc h k}
    (he : e≠bridge) (hf : f≠bridge) (ht : tail e=v) (ht' : tail f=v)
    (hslot : slot v e=slot v f) : e=f := by
  have hre := rank_nonbridge he
  have hrf := rank_nonbridge hf
  rw [ht] at hre
  rw [ht'] at hrf
  have ha := nonbridge_addresses he
  have hb := nonbridge_addresses hf
  rw [ht] at ha
  rw [ht'] at hb
  have heq : address (head e)=address (head f) := by
    by_cases hl : rank v<h
    · rw [if_pos hl] at ha hb
      have hmod : address (head e)%2=address (head f)%2 := by
        have h := hslot
        simp [slot,he,hf,ht,ht',hl] at h
        exact h
      omega
    · rw [if_neg hl] at ha hb
      by_cases hm : rank v<h+pathLength k
      · rw [if_pos hm] at ha hb
        exact ha.trans hb.symm
      · rw [if_neg hm] at ha hb
        exact ha.symm.trans hb
  have hh : head e=head f :=
    rank_address_injective h k (Prod.ext (hre.trans hrf.symm) heq)
  exact endpoints_injective h k (Prod.ext (ht.trans ht'.symm) hh)

private theorem slots_same_head {h k : ℕ} {v : Vertex h k} {e f : Arc h k}
    (he : e≠bridge) (hf : f≠bridge) (hh : head e=v) (hh' : head f=v)
    (hslot : slot v e=slot v f) : e=f := by
  have hre := rank_nonbridge he
  have hrf := rank_nonbridge hf
  rw [hh] at hre
  rw [hh'] at hrf
  have hr : rank (tail e)=rank (tail f) := by omega
  have ha := nonbridge_addresses he
  have hb := nonbridge_addresses hf
  rw [hh] at ha
  rw [hh',←hr] at hb
  have heq : address (tail e)=address (tail f) := by
    by_cases hl : rank (tail e)<h
    · rw [if_pos hl] at ha hb
      exact ha.symm.trans hb
    · rw [if_neg hl] at ha hb
      by_cases hm : rank (tail e)<h+pathLength k
      · rw [if_pos hm] at ha hb
        exact ha.symm.trans hb
      · rw [if_neg hm] at ha hb
        have hv : h+pathLength k<rank v := by omega
        have hL : ¬rank v<h := by omega
        have hmod : address (tail e)%2=address (tail f)%2 := by
          simpa [slot,he,hf,hh,hh',hL,hv] using hslot
        omega
  have ht : tail e=tail f := rank_address_injective h k (Prod.ext hr heq)
  exact endpoints_injective h k (Prod.ext ht (hh.trans hh'.symm))

private theorem slots_opposite {h k : ℕ} {v : Vertex h k} {e f : Arc h k}
    (he : e≠bridge) (hf : f≠bridge) (ht : tail e=v) (hh : head f=v) :
    slot v e≠slot v f := by
  have hte : head e≠v := fun he' => distinct_endpoints e (ht.trans he'.symm)
  have htf : tail f≠v := fun hf' => distinct_endpoints f (hf'.trans hh.symm)
  by_cases hl : rank v<h
  · simp [slot,he,hf,ht,hh,hte,htf,hl]
  · by_cases hr : h+pathLength k<rank v
    · simp [slot,he,hf,hh,hte,hl,hr] <;> omega
    · simp [slot,he,hf,ht,hh,hte,htf,hl,hr]

theorem slot_injective_incident {h k : ℕ} (hpos : 0<h) {v : Vertex h k}
    {e f : Arc h k} (he' : e∈incident tail head v) (hf' : f∈incident tail head v)
    (hslot : slot v e=slot v f) : e=f := by
  have he := (mem_filter.mp he').2
  have hf := (mem_filter.mp hf').2
  by_cases heb : e=bridge
  · subst e
    by_contra hne
    have hb : v=root h k false ∨ v=root h k true :=
      he.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
    have hz := slot_nonbridge_ne_bridge hpos hb (Ne.symm hne) hf
    apply hz
    simpa [slot] using hslot.symm
  by_cases hfb : f=bridge
  · subst f
    have hb : v=root h k false ∨ v=root h k true :=
      hf.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
    have hz := slot_nonbridge_ne_bridge hpos hb heb he
    exfalso
    apply hz
    simpa [slot] using hslot
  rcases he with ht|hh <;> rcases hf with ht'|hh'
  · exact slots_same_tail heb hfb ht ht' hslot
  · exact (slots_opposite heb hfb ht hh' hslot).elim
  · exact (slots_opposite hfb heb ht' hh hslot.symm).elim
  · exact slots_same_head heb hfb hh hh' hslot

theorem incidence_card_at_most_three {h k : ℕ} (hh : 0<h) (v : Vertex h k) :
    (incident tail head v).card≤3 := by
  let f : ↥(incident tail head v) → Fin 3 :=
    fun e => ⟨slot v e.1,slot_lt_three v e.1⟩
  have hf : Function.Injective f := fun a b he =>
    Subtype.ext (slot_injective_incident hh a.2 b.2 (congrArg Fin.val he))
  simpa using Fintype.card_le_of_injective f hf

theorem network_degree_at_most_three {h k : ℕ} (hh : 0<h) (v : Vertex h k) :
    letI : DecidableRel (network h k).Adj := Classical.decRel _
    (network h k).degree v≤3 := by
  classical
  let opposite : Arc h k→Vertex h k := fun e => if tail e=v then head e else tail e
  have hs : (network h k).neighborFinset v ⊆ (incident tail head v).image opposite := by
    intro w hw
    obtain ⟨e,he|he⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    · refine Finset.mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl he.1⟩,?_⟩
      simp [opposite,he.1,he.2]
    · have hn : tail e≠v := fun h=>distinct_endpoints e (h.trans he.2.symm)
      refine Finset.mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inr he.2⟩,?_⟩
      rw [show opposite e=tail e from if_neg hn,he.1]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (incidence_card_at_most_three hh v))

#print axioms network_degree_at_most_three

end
end DCB
