import NT.GroupTheory.CosetPartitions.QuotientSublevels

namespace HS.Fibres

open scoped BigOperators

variable {I J : Type*} [Fintype I] {A : I → Type*}

abbrev Change (v : ∀ i, A i) := Unit ⊕ (Σ i, {x : A i // x ≠ v i})

def placeChange [DecidableEq I] (v : ∀ i, A i) (e : Change v) : ∀ i, A i :=
  match e with
  | .inl _ => v
  | .inr ⟨i,x⟩ => Function.update v i x.1

theorem placeChange_dist [DecidableEq I] [∀ i, DecidableEq (A i)] (v : ∀ i, A i) (e : Change v) :
    hammingDist v (placeChange v e) ≤ 1 := by
  rcases e with (_ | ⟨i, x⟩)
  · simp [placeChange]
  · have hs : (Finset.univ.filter (fun j => v j ≠ Function.update v i x.1 j)) = {i} := by
      ext j
      by_cases h : j = i
      · subst j
        simp [x.2.symm]
      · simp [h, Function.update_of_ne]
    change (Finset.univ.filter (fun j => v j ≠ Function.update v i x.1 j)).card ≤ 1
    rw [hs, Finset.card_singleton]

omit [Fintype I] in
theorem placeChange_injective [DecidableEq I] (v : ∀ i, A i) :
    Function.Injective (placeChange v) := by
  rintro (e | ⟨i,x⟩) (f | ⟨j,y⟩) he
  · exact congrArg Sum.inl (Subsingleton.elim e f)
  · have h := congrFun he j
    simp only [placeChange, Function.update_self] at h
    exact (y.2 h.symm).elim
  · have h := congrFun he i
    simp only [placeChange, Function.update_self] at h
    exact (x.2 h).elim
  · have hij : i = j := by
      by_contra hn
      have h := congrFun he i
      simp only [placeChange, Function.update_self, Function.update_of_ne hn] at h
      exact x.2 h
    subst j
    have hx := congrFun he i
    simp only [placeChange, Function.update_self] at hx
    exact congrArg (fun z => Sum.inr (Sigma.mk i z)) (Subtype.ext hx)

/-- Sphere packing at radius one for a code in a product with possibly
different alphabet sizes. The domain enumerates the unchanged word
and all nontrivial one-coordinate changes. -/
theorem radius_one_bound [Fintype J] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (code : J → ∀ i, A i)
    (hsep : ∀ x y, x ≠ y → 3 ≤ hammingDist (code x) (code y)) :
    Fintype.card J * (1 + ∑ i, (Fintype.card (A i) - 1)) ≤ ∏ i, Fintype.card (A i) := by
  classical
  let f : (Σ j, Change (code j)) → ∀ i, A i := fun x => placeChange (code x.1) x.2
  have hf : Function.Injective f := by
    rintro ⟨i,e⟩ ⟨j,g⟩ he
    have hij : i = j := by
      by_contra hn
      have hdist := hammingDist_triangle_right (code i) (code j) (f ⟨i,e⟩)
      have hi : hammingDist (code i) (f ⟨i,e⟩) ≤ 1 := placeChange_dist (code i) e
      have hj : hammingDist (code j) (f ⟨i,e⟩) ≤ 1 := he.symm ▸ placeChange_dist (code j) g
      have h := hsep i j hn
      omega
    subst j
    exact congrArg (Sigma.mk i) (placeChange_injective (code i) he)
  have hc (i : J) (j : I) : Fintype.card {x : A j // x ≠ code i j} = Fintype.card (A j) - 1 := by
    rw [Fintype.card_subtype_compl]
    congr 1
  have hb := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_unit, hc,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi] using hb

/-- The literal radius-one sphere bound from the manuscript, at every
valuation sublevel of a prime-power kernel. -/
theorem p_kernel_sublevel_sphere_bound
    {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    {p m b : ℕ} [Fact p.Prime]
    (π : G →* Q) (surj : Function.Surjective π) (hK : Nat.card π.ker = p^m)
    (H : I → Subgroup G) (a : I → G)
    (part : ∀ x : G, ∃! i, x ∈ cell (H i) (a i))
    (distinct : Function.Injective fun i => (H i).index) :
    let S := {i : I // padicValNat p (Nat.card (H i ⊓ π.ker : Subgroup G)) ≤ b}
    let D : S → Subgroup Q := fun i => (H i.1).map π
    let _ : Fintype S := Fintype.ofFinite _
    (⨅ i, D i).index * (1 + ∑ i : S, ((D i).index - 1)) ≤ ∏ i : S, (D i).index := by
  classical
  dsimp only
  let S := {i : I // padicValNat p (Nat.card (H i ⊓ π.ker : Subgroup G)) ≤ b}
  let D : S → Subgroup Q := fun i => (H i.1).map π
  let C := Q ⧸ (⨅ i, D i)
  letI : Fintype S := Fintype.ofFinite _
  letI : Fintype C := Fintype.ofFinite _
  letI (i : S) : Fintype (Q ⧸ D i) := Fintype.ofFinite _
  let word := Subgroup.quotientiInfEmbedding D
  have hsep (x y : C) (hne : x ≠ y) : 3 ≤ hammingDist (word x) (word y) := by
    have h := p_kernel_coset_code_distance (b := b) π surj hK H a part distinct x y hne
    change 3 ≤ Nat.card {i : S // word x i ≠ word y i} at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  have e := radius_one_bound word hsep
  change (⨅ i, D i).index * (1 + ∑ i : S, ((D i).index - 1)) ≤ ∏ i : S, (D i).index
  simpa only [Subgroup.index, Nat.card_eq_fintype_card] using e

#print axioms radius_one_bound
#print axioms p_kernel_sublevel_sphere_bound

end HS.Fibres
