import NT.NetworkScience.DeletionOrdering.MatchingSwitchWeights

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {A : Type*} [Fintype A]

def swapBareEquiv (b c : A) : Bare A ≃ Bare A where
  toFun p := swapBare p b c
  invFun p := swapBare p b c
  left_inv p := swapBare_cancel p b c
  right_inv p := swapBare_cancel p b c

lemma swapBare_partner {p : Bare A} {a b : A} (h : p.1 a=b) (c : A)
    (hab : a≠b) (hac : a≠c) :
    (swapBare p b c).1 a=c := by
  rw [swapBare_apply,Equiv.swap_apply_of_ne_of_ne hab hac,h,Equiv.swap_apply_left]

def matchingSet (P : Bare A→Prop) : Finset (Bare A) := Finset.univ.filter P

@[simp] lemma mem_matchingSet (P : Bare A→Prop) (p : Bare A) :
    p∈matchingSet P ↔ P p := by simp [matchingSet]

def restrictedWeight (K : A→A→ℝ) (P : Bare A→Prop) : ℝ :=
  ∑ p ∈ matchingSet P, kernelWeight K p

def partnerWeight (K : A→A→ℝ) (P : Bare A→Prop) (a b : A) : ℝ :=
  restrictedWeight K (fun p => P p ∧ p.1 a=b)

lemma partnerWeight_sum (K : A→A→ℝ) (P : Bare A→Prop) (a : A) (B : Finset A)
    (hB : ∀ p, P p → p.1 a∈B) :
    (∑ b ∈ B, partnerWeight K P a b)=restrictedWeight K P := by
  have hS : ((matchingSet P).filter fun p => p.1 a∈B)=matchingSet P := by
    ext p
    simp only [Finset.mem_filter,mem_matchingSet]
    exact ⟨And.left,fun h => ⟨h,hB p h⟩⟩
  have h := Finset.sum_fiberwise_eq_sum_filter (matchingSet P) B (fun p : Bare A => p.1 a)
    (kernelWeight K)
  rw [hS] at h
  unfold restrictedWeight at *
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  unfold partnerWeight restrictedWeight
  congr 1
  ext p
  simp only [mem_matchingSet,Finset.mem_filter]

/-- Compare two specified partners by a bijection of the underlying
matching fibers. This also works after fixing any pairs disjoint from
the exposed and candidate stubs. -/
theorem partnerWeight_le_other (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (P : Bare A→Prop) {a b c : A} (hab : a≠b) (hac : a≠c)
    (hP : ∀ p, P p → P (swapBare p b c)) :
    partnerWeight K P a b ≤ (u/l)^4*partnerWeight K P a c := by
  let e := swapBareEquiv b c
  let S := matchingSet (fun p : Bare A => P p ∧ p.1 a=b)
  let T := matchingSet (fun p : Bare A => P p ∧ p.1 a=c)
  have hS : S.map e.toEmbedding=T := by
    ext q
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hpP,hpab⟩ := (mem_matchingSet _ _).mp hp
      exact (mem_matchingSet _ _).mpr ⟨hP p hpP,swapBare_partner hpab c hab hac⟩
    · intro hq
      obtain ⟨hqP,hqac⟩ := (mem_matchingSet _ _).mp hq
      let p := e.symm q
      have hp : p∈S := by
        apply (mem_matchingSet _ _).mpr
        refine ⟨hP q hqP,?_⟩
        change (swapBare q b c).1 a=b
        rw [swapBare_apply,Equiv.swap_apply_of_ne_of_ne hab hac,hqac,Equiv.swap_apply_right]
      exact Finset.mem_map.mpr ⟨p,hp,e.apply_symm_apply q⟩
  have hw : (∑ p ∈ S, kernelWeight K p)≤(u/l)^4*(∑ p ∈ T, kernelWeight K p) := by
    rw [← hS,Finset.sum_map,Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => kernelWeight_switch_le K hl hlu hK p b c
  exact hw

/-- Every fixed partner has mass at most a constant times the reciprocal
of the number of candidates. The constant is independent of the size. -/
theorem partnerWeight_bound (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (P : Bare A→Prop) {a b : A} (hab : a≠b) (B : Finset A)
    (hB : ∀ p, P p → p.1 a∈B) (ha : a∉B)
    (hP : ∀ c∈B, ∀ p, P p → P (swapBare p b c)) :
    (B.card:ℝ)*partnerWeight K P a b≤(u/l)^4*restrictedWeight K P := by
  have h := Finset.sum_le_sum (fun c hc =>
    partnerWeight_le_other K hl hlu hK P hab (fun h => ha (h ▸ hc)) (hP c hc))
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [← Finset.mul_sum,partnerWeight_sum K P a B hB] at h
  exact h

#print axioms partnerWeight_bound

end Match
end
end Newman
