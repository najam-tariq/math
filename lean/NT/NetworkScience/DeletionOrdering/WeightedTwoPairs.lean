import NT.NetworkScience.DeletionOrdering.WeightedPartnerBound

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {A : Type*} [Fintype A]

def totalKernelWeight (K : A→A→ℝ) : ℝ :=
  restrictedWeight K (fun _ => True)

lemma restrictedWeight_nonneg (K : A→A→ℝ) (hK : ∀ a b, 0<K a b) (P : Bare A→Prop) :
    0≤restrictedWeight K P :=
  Finset.sum_nonneg fun p _ => (kernelWeight_pos K hK p).le

lemma partnerWeight_nonneg (K : A→A→ℝ) (hK : ∀ a b, 0<K a b) (P : Bare A→Prop) (a b : A) :
    0≤partnerWeight K P a b :=
  restrictedWeight_nonneg K hK _

lemma partnerWeight_scaled (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (P : Bare A→Prop) {a b : A} (hab : a≠b) (B : Finset A)
    (hB : ∀ p, P p → p.1 a∈B) (ha : a∉B)
    (hP : ∀ c∈B, ∀ p, P p → P (swapBare p b c))
    (hN : 0 < Fintype.card A) (hhalf : Fintype.card A≤2*B.card) :
    partnerWeight K P a b≤(2*(u/l)^4/(Fintype.card A:ℝ))*restrictedWeight K P := by
  have hcard : 0 < (Fintype.card A:ℝ) := by exact_mod_cast hN
  have hhalf' : (Fintype.card A:ℝ)≤2*(B.card:ℝ) := by exact_mod_cast hhalf
  have h := partnerWeight_bound K hl hlu hK P hab B hB ha hP
  rw [div_mul_eq_mul_div,le_div_iff₀ hcard,mul_assoc,mul_comm _ (Fintype.card A:ℝ)]
  calc
    _ ≤ (2*(B.card:ℝ))*partnerWeight K P a b :=
      mul_le_mul_of_nonneg_right hhalf' (partnerWeight_nonneg K (fun a b => hl.trans_le (hK a b).1) P a b)
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)

theorem onePairWeight_le (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (hN : 2≤Fintype.card A) (a b : A) :
    partnerWeight K (fun _ => True) a b≤(2*(u/l)^4/(Fintype.card A:ℝ))*totalKernelWeight K := by
  by_cases hab : a=b
  · subst b
    have hz : matchingSet (fun p : Bare A => True ∧ p.1 a=a)=∅ := by
      ext p
      simp [p.2.noFixed a]
    unfold partnerWeight restrictedWeight
    rw [hz,Finset.sum_empty]
    exact mul_nonneg (by positivity) (restrictedWeight_nonneg K (fun a b => hl.trans_le (hK a b).1) _)
  · refine partnerWeight_scaled K hl hlu hK _ hab (Finset.univ \ {a})
      (fun p _ => by simp [p.2.noFixed a]) (by simp) (fun _ _ _ _ => trivial) (by omega) ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Finset.card_singleton]
    omega

lemma partner_locked {p : Bare A} {a b x : A} (h : p.1 a=b) (hxa : x≠a) (hxb : x≠b) :
    p.1 x≠a ∧ p.1 x≠b := by
  have hb : p.1 b=a := by rw [← h,p.2.involutive]
  constructor
  · intro hx
    exact hxb (p.1.injective (hx.trans hb.symm))
  · intro hb
    exact hxa (p.1.injective (hb.trans h.symm))

lemma swapBare_keeps_pair {p : Bare A} {a b x y : A} (h : p.1 a=b)
    (hax : a≠x) (hay : a≠y) (hbx : b≠x) (hby : b≠y) :
    (swapBare p x y).1 a=b := by
  rw [swapBare_apply,Equiv.swap_apply_of_ne_of_ne hax hay,h,Equiv.swap_apply_of_ne_of_ne hbx hby]

/-- A two-pair event with disjoint specified endpoints has probability
at most a constant times the inverse square of the stub population. -/
theorem twoPairWeight_le (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b, l≤K a b ∧ K a b≤u)
    (hN : 6≤Fintype.card A) {a b x y : A}
    (hxa : x≠a) (hxb : x≠b) (hya : y≠a) (hyb : y≠b) :
    partnerWeight K (fun p => p.1 a=b) x y≤
      (2*(u/l)^4/(Fintype.card A:ℝ))^2*totalKernelWeight K := by
  let L := 2*(u/l)^4/(Fintype.card A:ℝ)
  have hL : 0≤L := by positivity
  by_cases hxy : x=y
  · subst y
    have hz : matchingSet (fun p : Bare A => p.1 a=b ∧ p.1 x=x)=∅ := by
      ext p
      simp [p.2.noFixed x]
    unfold partnerWeight restrictedWeight
    rw [hz,Finset.sum_empty]
    exact mul_nonneg (sq_nonneg L) (restrictedWeight_nonneg _ (fun a b => hl.trans_le (hK _ _).1) _)
  let B : Finset A := Finset.univ \ {a,b,x}
  have hB : ∀ (p : Bare A), p.1 a=b → p.1 x∈B := by
    intro p hp
    have h := partner_locked hp hxa hxb
    simp [B,h.1,h.2,p.2.noFixed x]
  have hcard : Fintype.card A≤2*B.card := by
    have hs : ({a,b,x} : Finset A).card≤3 := Finset.card_le_three
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  have hstep := partnerWeight_scaled K hl hlu hK (fun p : Bare A => p.1 a=b) hxy B hB
    (by simp [B]) (fun c hc p hp => by
      have hn := Finset.mem_sdiff.mp hc
      have hca : c≠a := fun h => hn.2 (by simp [h])
      have hcb : c≠b := fun h => hn.2 (by simp [h])
      exact swapBare_keeps_pair hp hya.symm hca.symm hyb.symm hcb.symm) (by omega) hcard
  have he : restrictedWeight K (fun p : Bare A => p.1 a=b)=partnerWeight K (fun _ => True) a b := by
    simp only [partnerWeight,restrictedWeight,true_and]
  rw [he] at hstep
  calc
    _ ≤ L*partnerWeight K (fun _ => True) a b := hstep
    _ ≤ L*(L*totalKernelWeight K) :=
      mul_le_mul_of_nonneg_left (onePairWeight_le K hl hlu hK (by omega) a b) hL
    _ = _ := by rw [sq,mul_assoc]

#print axioms onePairWeight_le
#print axioms twoPairWeight_le

end Match
end
end Newman
