module

public import Witness.SporadicDivisors
public import Witness.QuotientsTwentyFour
public import Witness.SimpleOrder168

@[expose] public section

/-! A second bound for small indices. In a disjoint collection every
other index must share a prime with the least one. This applies with
the same certificate to all group orders dividing the envelope D. -/
namespace HS.AlmostSimple

noncomputable section
open Function

def forbidden (m d : ℕ) : Bool := decide (d < m ∨ Nat.Coprime m d)

def screens (D m limit : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  factorSigma fs < D + prefixTotal D (forbidden m) limit

instance (D m limit : ℕ) (fs : List (ℕ × ℕ)) : Decidable (screens D m limit fs) := by
  unfold screens
  infer_instance

theorem no_excluded_sum {D limit : ℕ} {bad : ℕ → Bool} {fs : List (ℕ × ℕ)}
    (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = D) (hcheck : factorSigma fs < D + prefixTotal D bad limit)
    {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i ∣ D)
    (hb : ∀ i, bad (a i) = false)
    (hSum : ∑ i, D / a i = D) (hinj : Injective a) : False := by
  let X := Finset.univ.image fun i => D / a i
  have hpos : 0 < D := hs ▸ factorValue_pos hf
  have hx (i) := complementary_divisor hpos (ha i)
  have hj : Injective (fun i => D / a i) := by
    intro i j he
    exact hinj ((hx i).2.2.symm.trans ((congrArg (D / ·) he).trans (hx j).2.2))
  have hsub : X ⊆ D.divisors := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hx i).1
  have hbad : ∀ d ∈ excluded D limit bad, D/d ∉ X := by
    intro d hd hx'
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx'
    obtain ⟨_,hmod,hb'⟩ := Finset.mem_filter.mp hd
    have hh : a i = d := (hx i).2.2.symm.trans ((congrArg (D / ·) he).trans
      (complementary_divisor hpos (Nat.dvd_of_mod_eq_zero hmod)).2.2)
    subst d
    simp [hb i] at hb'
  have h := residual_bound hf hs hsub hbad
  unfold X at h
  rw [Finset.sum_image hj.injOn,prefix_exact] at h
  simp only [id_eq,hSum] at h
  exact (not_lt_of_ge h) hcheck

theorem no_sieved_sum {D m limit : ℕ} {fs : List (ℕ × ℕ)}
    (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = D) (hcheck : screens D m limit fs)
    {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i ∣ D)
    (hb : ∀ i, m ≤ a i ∧ ¬ Nat.Coprime m (a i))
    (hSum : ∑ i, D / a i = D) (hinj : Injective a) : False := by
  apply no_excluded_sum (bad:=forbidden m) hf hs hcheck a ha _ hSum hinj
  intro i
  obtain ⟨hle,hcop⟩ := hb i
  simp [forbidden,not_lt_of_ge hle,hcop]

#print axioms no_excluded_sum

variable {G : Type} [Group G] [Finite G] {n : ℕ}
    (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)

include hp in
theorem scaled_sum {D : ℕ} (hdiv : Nat.card G ∣ D) :
    ∑ i, D / (H i).index = D := by
  classical
  haveI := Fintype.ofFinite G
  obtain ⟨c,rfl⟩ := hdiv
  rw [←sum_card_parts H g hp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_mul,sum_card_parts H g hp,←(H i).index_mul_card,mul_assoc,Nat.mul_div_cancel_left]
  exact Nat.card_pos

#print axioms no_sieved_sum
#print axioms scaled_sum
include hp in
theorem sieved_partition (hn : 2 ≤ n)
    {D a : ℕ} (hdiv : Nat.card G ∣ D) (ha : 1 < a) (hfloor : ∀ i, a ≤ (H i).index)
    {fs : List (ℕ × ℕ)} (hf : ∀ pe ∈ fs, pe.1.Prime) (hs : factorValue fs = D)
    (cover : ∀ m : ℕ, a ≤ m → m ∣ D → ∃ k, screens D m k fs) :
    ∃ i j, i ≠ j ∧ (H i).index = (H j).index := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => (H j).index)
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hd j := (H j).index_dvd_card.trans hdiv
  obtain ⟨k,hk⟩ := cover _ (hfloor i) (hd i)
  by_contra! h
  have hinj : Injective (fun j => (H j).index) := fun u v he => by_contra fun ne => h u v ne he
  refine no_sieved_sum hf hs hk _ hd ?_ (scaled_sum H g hp hdiv) hinj
  intro j
  refine ⟨hi _ (Finset.mem_univ j),?_⟩
  intro hc
  by_cases he : i = j
  · subst j
    have heq : (H i).index = 1 := by simpa [Nat.Coprime] using hc
    have hh := hfloor i
    omega
  obtain ⟨x,h1,h2⟩ := cosets_intersect_of_coprime_indices (H i) (H j) hc (g i) (g j)
  exact partition_disjoint_mem H g hp he h1 h2

#print axioms sieved_partition

end

end HS.AlmostSimple
