import NT.GroupTheory.CosetPartitions.CommonDisplacement

namespace HS.Fibres

open scoped BigOperators

variable {I J : Type*} [Fintype I] [LinearOrder I] {A : I → Type*}

abbrev OrderedPair (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

abbrev DoubleChange (v : ∀ i, A i) :=
  Σ p : OrderedPair I, {x : A p.1.1 // x ≠ v p.1.1} × {x : A p.1.2 // x ≠ v p.1.2}

def placeDouble (v : ∀ i, A i) (e : DoubleChange v) : ∀ i, A i :=
  Function.update (Function.update v e.1.1.1 e.2.1.1) e.1.1.2 e.2.2.1

private theorem placeDouble_sites [∀ i, DecidableEq (A i)] (v : ∀ i, A i) (e : DoubleChange v) :
    (Finset.univ.filter fun i => v i ≠ placeDouble v e i) = {e.1.1.1, e.1.1.2} := by
  ext j
  by_cases h₂ : j = e.1.1.2
  · subst j
    simp [placeDouble, e.2.2.2.symm]
  · by_cases h₁ : j = e.1.1.1
    · subst j
      simp [placeDouble, Function.update_of_ne h₂, e.2.1.2.symm]
    · simp [placeDouble, h₂, h₁]

private theorem placeDouble_dist [∀ i, DecidableEq (A i)] (v : ∀ i, A i) (e : DoubleChange v) :
    hammingDist v (placeDouble v e) = 2 := by
  unfold hammingDist
  rw [placeDouble_sites, Finset.card_pair (ne_of_lt e.1.2)]

omit [Fintype I] in
private theorem ordered_pair_eq {p q : OrderedPair I}
    (he : ({p.1.1,p.1.2} : Finset I) = {q.1.1,q.1.2}) : p = q := by
  have hp : p.1.1 ∈ ({q.1.1,q.1.2} : Finset I) := by rw [← he]; simp
  have hq : q.1.1 ∈ ({p.1.1,p.1.2} : Finset I) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hfirst : p.1.1 = q.1.1 := le_antisymm
    (hq.elim (fun h => h.ge) (fun h => h ▸ p.2.le))
    (hp.elim (fun h => h.ge) (fun h => h ▸ q.2.le))
  have hsecond : p.1.2 ∈ ({q.1.1,q.1.2} : Finset I) := by rw [← he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, ← hfirst] at hsecond
  exact Subtype.ext (Prod.ext hfirst (hsecond.resolve_left (ne_of_gt p.2)))

private theorem placeDouble_injective [∀ i, DecidableEq (A i)] (v : ∀ i, A i) :
    Function.Injective (placeDouble v) := by
  rintro ⟨p,x₁,x₂⟩ ⟨q,y₁,y₂⟩ h
  have he := placeDouble_sites v ⟨p,x₁,x₂⟩
  rw [h, placeDouble_sites] at he
  have hpq := ordered_pair_eq he.symm
  change p = q at hpq
  subst q
  have h₁ := congrFun h p.1.1
  have h₂ := congrFun h p.1.2
  simp only [placeDouble, Function.update_of_ne (ne_of_lt p.2), Function.update_self] at h₁
  simp only [placeDouble, Function.update_self] at h₂
  exact congrArg (Sigma.mk p) (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

def placeUpToTwo (v : ∀ i, A i) : Change v ⊕ DoubleChange v → ∀ i, A i
  | .inl e => placeChange v e
  | .inr e => placeDouble v e

theorem placeUpToTwo_dist [∀ i, DecidableEq (A i)] (v : ∀ i, A i)
    (e : Change v ⊕ DoubleChange v) : hammingDist v (placeUpToTwo v e) ≤ 2 := by
  rcases e with e | e
  · exact (placeChange_dist v e).trans (by decide)
  · exact (placeDouble_dist v e).le

theorem placeUpToTwo_injective [∀ i, DecidableEq (A i)] (v : ∀ i, A i) :
    Function.Injective (placeUpToTwo v) := by
  rintro (e | e) (g | g) he
  · exact congrArg Sum.inl (placeChange_injective v he)
  · have h₁ := placeChange_dist v e
    change placeChange v e = placeDouble v g at he
    rw [he, placeDouble_dist] at h₁
    omega
  · have h₁ := placeChange_dist v g
    change placeDouble v e = placeChange v g at he
    rw [← he, placeDouble_dist] at h₁
    omega
  · exact congrArg Sum.inr (placeDouble_injective v he)

/-- Count the unchanged word, every one-coordinate change, and every
unordered pair of changed coordinates (represented in increasing
order) with both new letters different from the original. -/
theorem radius_two_bound [Fintype J] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (code : J → ∀ i, A i) (hsep : ∀ x y, x ≠ y → 5 ≤ hammingDist (code x) (code y)) :
    let d := fun i => Fintype.card (A i) - 1
    Fintype.card J * (1 + (∑ i, d i) + ∑ p : OrderedPair I, d p.1.1 * d p.1.2) ≤
      ∏ i, Fintype.card (A i) := by
  classical
  let f : (Σ j : J, Change (code j) ⊕ DoubleChange (code j)) → ∀ i, A i :=
    fun x => placeUpToTwo (code x.1) x.2
  have hf : Function.Injective f := by
    rintro ⟨i,e⟩ ⟨j,g⟩ he
    have hij : i = j := by
      by_contra hn
      have ht := hammingDist_triangle_right (code i) (code j) (f ⟨i,e⟩)
      have hi : hammingDist (code i) (f ⟨i,e⟩) ≤ 2 := placeUpToTwo_dist (code i) e
      have hj : hammingDist (code j) (f ⟨i,e⟩) ≤ 2 := he.symm ▸ placeUpToTwo_dist (code j) g
      have hs := hsep i j hn
      omega
    subst j
    exact congrArg (Sigma.mk i) (placeUpToTwo_injective (code i) he)
  have hc (i : J) (j : I) : Fintype.card {x : A j // x ≠ code i j} = Fintype.card (A j) - 1 := by
    rw [Fintype.card_subtype_compl]
    congr 1
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi] using h

theorem original_coset_code_sphere_bound
    {G : Type*} [Group G] [Finite G] (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) :
    let d := fun i => (H i).index - 1
    (⨅ i, H i).index * (1 + (∑ i, d i) + ∑ p : OrderedPair I, d p.1.1 * d p.1.2) ≤
      ∏ i, (H i).index := by
  classical
  let C := G ⧸ (⨅ i, H i)
  letI : Fintype C := Fintype.ofFinite _
  letI (i : I) : Fintype (G ⧸ H i) := Fintype.ofFinite _
  let word := Subgroup.quotientiInfEmbedding H
  have hsep (x y : C) (hne : x ≠ y) : 5 ≤ hammingDist (word x) (word y) := by
    have h := original_coset_code_distance_five H a part distinct x y hne
    change 5 ≤ Nat.card {i // word x i ≠ word y i} at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  simpa only [Subgroup.index, Nat.card_eq_fintype_card] using radius_two_bound word hsep

#print axioms radius_two_bound
#print axioms original_coset_code_sphere_bound

end HS.Fibres
