module

public import Witness.Arithmetic

@[expose] public section

open scoped BigOperators Function
open Function Set

set_option linter.unusedSectionVars false

namespace HS.AlmostSimple
noncomputable section

/-- The ordinary Herzog–Schönheim property, expressed with a finite list
of left cosets and the exact partition predicate used in the dossier. -/
def CosetIndexRepetition (G : Type) [Group G] : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (H : Fin n → Subgroup G) (g : Fin n → G),
    (∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i) →
    ∃ i j : Fin n, i ≠ j ∧ (H i).index = (H j).index

section Counting
variable {G : Type} [Group G] [Finite G]

/-- Left translation identifies a part with its subgroup, not a quotient. -/
def partEquiv (H : Subgroup G) (g : G) :
    H ≃ {x : G // g⁻¹*x ∈ H} where
  toFun h := ⟨g * h, by simp⟩
  invFun x := ⟨g⁻¹*x, x.property⟩
  left_inv h := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

variable [Fintype G] [DecidableEq G]

def parts (H : Subgroup G) (g : G) : Finset G :=
  by classical exact Finset.univ.filter (fun x => g⁻¹*x ∈ H)

@[simp] theorem mem_parts {H : Subgroup G} {g x : G} :
    x ∈ parts H g ↔ g⁻¹*x ∈ H := by classical simp [parts]

theorem parts_card (H : Subgroup G) (g : G) :
    (parts H g).card = Nat.card H := by
  classical
  have he : ({x : G // x ∈ parts H g}) ≃ {x : G // g⁻¹*x ∈ H} :=
    Equiv.subtypeEquiv (Equiv.refl G) (fun _ => mem_parts)
  have hf := Nat.card_congr (he.trans (partEquiv H g).symm)
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hf

theorem parts_disjoint {I : Type*} (H : I → Subgroup G) (g : I → G)
    (hp : ∀ x : G, ∃! i : I, (g i)⁻¹*x ∈ H i) :
    Pairwise (Disjoint on (fun i => parts (H i) (g i))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hi hj
  obtain ⟨k,_,hk⟩ := hp x
  exact hij ((hk i (mem_parts.mp hi)).trans (hk j (mem_parts.mp hj)).symm)

theorem sum_card_parts {I : Type*} [Fintype I] (H : I → Subgroup G) (g : I → G)
    (hp : ∀ x : G, ∃! i : I, (g i)⁻¹*x ∈ H i) :
    (∑ i, Nat.card (H i)) = Nat.card G := by
  classical
  have hU : Finset.univ.biUnion (fun i => parts (H i) (g i)) = (Finset.univ : Finset G) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_parts, iff_true]
    exact (hp x).exists
  have hD : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint (fun i => parts (H i) (g i)) :=
    (parts_disjoint H g hp).set_pairwise _
  have h := Finset.card_biUnion hD
  rw [hU, Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  simpa only [parts_card] using h.symm

end Counting

section Quotient
variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

def row (H : Subgroup G) : ℕ := Nat.card (H.map (QuotientGroup.mk' N))
def cell (H : Subgroup G) : ℕ := H.relIndex N

theorem row_pos (H : Subgroup G) : 0 < row N H := Nat.card_pos

theorem row_dvd (H : Subgroup G) : row N H ∣ Nat.card (G ⧸ N) :=
  Subgroup.card_subgroup_dvd_card _

theorem cell_pos (H : Subgroup G) : 0 < cell N H := Nat.card_pos

theorem cell_eq_one (H : Subgroup G) : cell N H = 1 ↔ N ≤ H :=
  Subgroup.relIndex_eq_one

theorem row_mul_index (H : Subgroup G) : row N H * H.index = cell N H * Nat.card (G ⧸ N) := by
  have hL := Subgroup.relIndex_mul_index (show H ⊓ N ≤ H from inf_le_left)
  have hR := Subgroup.relIndex_mul_index (show H ⊓ N ≤ N from inf_le_right)
  rw [Subgroup.inf_relIndex_left] at hL
  rw [Subgroup.inf_relIndex_right] at hR
  have hK := Subgroup.relIndex_ker (K := H) (QuotientGroup.mk' N)
  rw [QuotientGroup.ker_mk'] at hK
  unfold row cell
  rw [← hK, hL, ← hR]
  rfl

theorem card_mul_cell (H : Subgroup G) : Nat.card H * cell N H = row N H * Nat.card N := by
  apply Nat.eq_of_mul_eq_mul_left (Subgroup.index_ne_zero_of_finite (H := H)).bot_lt
  have hH := H.index_mul_card
  have hN := N.index_mul_card
  have he := row_mul_index N H
  change row N H * H.index = cell N H * N.index at he
  calc
    H.index * (Nat.card H * cell N H) = cell N H * (N.index * Nat.card N) := by
      rw [← mul_assoc, hH, hN]; ac_rfl
    _ = H.index * (row N H * Nat.card N) := by
      rw [← mul_assoc, ← he]; ac_rfl

theorem mem_image_iff_exists (H : Subgroup G) (g : G) (q : G ⧸ N) :
    (QuotientGroup.mk' N g)⁻¹*q ∈ H.map (QuotientGroup.mk' N) ↔
      ∃ x : G, g⁻¹*x ∈ H ∧ QuotientGroup.mk' N x = q := by
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨g*h, by simpa, ?_⟩
    rw [map_mul, he]
    simp
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g⁻¹*x, hx, by rw [map_mul, map_inv]⟩

theorem mem_image_iff_of_whole (H : Subgroup G) (g x : G) (hN : N ≤ H) :
    (QuotientGroup.mk' N g)⁻¹*QuotientGroup.mk' N x ∈ H.map (QuotientGroup.mk' N) ↔
      g⁻¹*x ∈ H := by
  rw [mem_image_iff_exists N H g]
  constructor
  · rintro ⟨z, hz, he⟩
    have hn : z⁻¹*x ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    simpa [← mul_assoc] using H.mul_mem hz (hN hn)
  · intro h
    exact ⟨x,h,rfl⟩

theorem whole_image_unique {n : ℕ} (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    {i k : Fin n} (hk : N ≤ H k) {q : G ⧸ N}
    (hi : (QuotientGroup.mk' N (g i))⁻¹*q ∈ (H i).map (QuotientGroup.mk' N))
    (hq : (QuotientGroup.mk' N (g k))⁻¹*q ∈ (H k).map (QuotientGroup.mk' N)) :
    i = k := by
  obtain ⟨x,hx,rfl⟩ := (mem_image_iff_exists N (H i) (g i) q).mp hi
  have hxk := (mem_image_iff_of_whole N (H k) (g k) x hk).mp hq
  obtain ⟨j,_,hU⟩ := hp x
  exact (hU i hx).trans (hU k hxk).symm

theorem repeat_if_all_whole {n : ℕ} (hn : 2 ≤ n) (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    (hQ : CosetIndexRepetition (G ⧸ N)) (hWhole : ∀ i, N ≤ H i) :
    ∃ i k : Fin n, i ≠ k ∧ (H i).index = (H k).index := by
  let π := QuotientGroup.mk' N
  have hpart (q : G ⧸ N) : ∃! i : Fin n, (π (g i))⁻¹*q ∈ (H i).map π := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨i,hi,hu⟩ := hp x
    exact ⟨i,(mem_image_iff_of_whole N (H i) (g i) x (hWhole i)).mpr hi,
      fun k hk => hu k ((mem_image_iff_of_whole N (H k) (g k) x (hWhole k)).mp hk)⟩
  have hindex (i : Fin n) : ((H i).map π).index=(H i).index :=
    (H i).index_map_eq (QuotientGroup.mk'_surjective N) (by dsimp only [π]; rw [QuotientGroup.ker_mk']; exact hWhole i)
  obtain ⟨i,k,hne,h⟩ := hQ n hn (fun i => (H i).map π) (fun i => π (g i)) hpart
  exact ⟨i,k,hne,(hindex i).symm.trans (h.trans (hindex k))⟩

section Finsets
variable [Fintype G] [DecidableEq G] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
variable {n : ℕ} (H : Fin n → Subgroup G) (g : Fin n → G)

def wholeIndices : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun i => N ≤ H i)

def splitIndices : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun i => ¬N ≤ H i)

@[simp] theorem mem_wholeIndices {i : Fin n} : i ∈ wholeIndices N H ↔ N ≤ H i := by
  classical simp [wholeIndices]

@[simp] theorem mem_splitIndices {i : Fin n} : i ∈ splitIndices N H ↔ ¬N ≤ H i := by
  classical simp [splitIndices]

def imagePart (i : Fin n) : Finset (G ⧸ N) :=
  parts ((H i).map (QuotientGroup.mk' N)) ((QuotientGroup.mk' N) (g i))

def uncovered : Finset (G ⧸ N) :=
  Finset.univ \ (wholeIndices N H).biUnion (imagePart N H g)

theorem imagePart_card (i : Fin n) : (imagePart N H g i).card = row N (H i) :=
  parts_card _ _

theorem imagePart_subset_uncovered {i : Fin n} (hi : i ∈ splitIndices N H)
    (hp : ∀ x : G, ∃! k : Fin n, (g k)⁻¹*x ∈ H k) :
    imagePart N H g i ⊆ uncovered N H g := by
  intro q hq
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hu
  obtain ⟨k,hk,hqk⟩ := Finset.mem_biUnion.mp hu
  have hW := (mem_wholeIndices N H).mp hk
  have he := whole_image_unique N H g hp hW (mem_parts.mp hq) (mem_parts.mp hqk)
  exact ((mem_splitIndices N H).mp hi) (he.symm ▸ hW)

theorem uncovered_card_add_whole
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i) :
    (uncovered N H g).card + (∑ i ∈ wholeIndices N H, row N (H i)) = Nat.card (G ⧸ N) := by
  classical
  let w := wholeIndices N H
  have hD : (w : Set (Fin n)).PairwiseDisjoint (imagePart N H g) := by
    intro i hi k hk hne
    apply Finset.disjoint_left.mpr
    intro q hqi hqk
    exact hne (whole_image_unique N H g hp ((mem_wholeIndices N H).mp hk) (mem_parts.mp hqi) (mem_parts.mp hqk))
  have hcard := Finset.card_biUnion hD
  simp only [imagePart_card] at hcard
  rw [← hcard]
  unfold uncovered
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hup := Finset.card_le_univ (s := w.biUnion (imagePart N H g))
  rw [← Nat.card_eq_fintype_card] at hup
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.sub_add_cancel hup

theorem mass_of_split_parts
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i) :
    ((uncovered N H g).card : ℚ) =
      ∑ i ∈ splitIndices N H, (row N (H i) : ℚ) * (1 / (cell N (H i) : ℚ)) := by
  classical
  let k : ℚ := Nat.card N
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Nat.card_pos (α := N))
  have he (i : Fin n) :
      (Nat.card (H i) : ℚ) = k * ((row N (H i) : ℚ) * (1 / (cell N (H i) : ℚ))) := by
    have h : (Nat.card (H i) : ℚ) * (cell N (H i) : ℚ) = (row N (H i) : ℚ)*k := by
      dsimp [k]; exact_mod_cast card_mul_cell N (H i)
    have hpos : (0:ℚ)<cell N (H i) := by exact_mod_cast cell_pos N (H i)
    rw [← div_eq_mul_one_div, ← mul_div_assoc]
    exact (eq_div_iff hpos.ne').mpr (h.trans (mul_comm _ _))
  have hsum : (∑ i, (Nat.card (H i) : ℚ)) = (Nat.card G : ℚ) := by exact_mod_cast sum_card_parts H g hp
  have hcard : (Nat.card G : ℚ)= k*(Nat.card (G ⧸ N) : ℚ) := by
    change (Nat.card G : ℚ)=(Nat.card N : ℚ)*(N.index : ℚ)
    exact_mod_cast N.card_mul_index.symm
  have hsplit : (∑ i ∈ wholeIndices N H, (Nat.card (H i) : ℚ)) +
      (∑ i ∈ splitIndices N H, (Nat.card (H i) : ℚ)) = ∑ i, (Nat.card (H i) : ℚ) := by
    simpa only [wholeIndices, splitIndices] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => N ≤ H i) (fun i => (Nat.card (H i):ℚ))
  have hwhole : (∑ i ∈ wholeIndices N H, (Nat.card (H i) : ℚ)) =
      k * ∑ i ∈ wholeIndices N H, (row N (H i) : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i, (cell_eq_one N _).mpr ((mem_wholeIndices N H).mp hi)]
    simp
  have hrest : (∑ i ∈ splitIndices N H, (Nat.card (H i) : ℚ)) =
      k * ∑ i ∈ splitIndices N H, (row N (H i) : ℚ) * (1 / (cell N (H i) : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => he i)
  have hu : ((uncovered N H g).card : ℚ) + (∑ i ∈ wholeIndices N H, (row N (H i) : ℚ)) =
      (Nat.card (G ⧸ N) : ℚ) := by exact_mod_cast uncovered_card_add_whole N H g hp
  have h := congrArg (k * ·) hu
  apply mul_left_cancel₀ hk.ne'
  rw [hwhole,hrest,hsum,hcard] at hsplit
  linarith only [h,hsplit]

end Finsets

end Quotient

#print axioms row_mul_index
#print axioms card_mul_cell
#print axioms mem_image_iff_of_whole

end
end HS.AlmostSimple

namespace HS.AlmostSimple
noncomputable section
open scoped BigOperators

section Bounds
variable (X : Type) [Group X] [Finite X]

def properIndices : Finset ℕ := by
  classical
  letI := Fintype.ofFinite (Subgroup X)
  exact (Finset.univ.image (fun H : Subgroup X => H.index)).filter (1 < ·)

theorem mem_properIndices (a : ℕ) :
    a ∈ properIndices X ↔ 1 < a ∧ ∃ H : Subgroup X, H.index = a := by
  classical
  simp [properIndices, and_comm]

/-- The manuscript's j(X): each proper subgroup index is counted once. -/
def kernelMass : ℚ := ∑ a ∈ properIndices X, (1 : ℚ) / a

theorem kernelMass_nonneg : 0 ≤ kernelMass X :=
  Finset.sum_nonneg (fun _ _ => by positivity)

end Bounds

def smallDivisors (t u : ℕ) : Finset ℕ := t.divisors.filter (· ≤ u)

def divisorSum (t u : ℕ) : ℚ := ((smallDivisors t u).sum id : ℕ)

def divisorRating (t v : ℕ) : ℚ := divisorSum t v / (v : ℚ)

/-- Exact maximum M(t) used in the manuscript, with an irrelevant zero
extension at t=0. -/
def quotientMassBound (t : ℕ) : ℚ :=
  if ht : t = 0 then 0 else
    t.divisors.sup' ⟨1, Nat.one_mem_divisors.mpr ht⟩ (divisorRating t)

theorem divisorSum_le_mul_bound {t u : ℕ} (ht : t ≠ 0) (hu : 0 < u) :
    divisorSum t u ≤ (u : ℚ) * quotientMassBound t := by
  have hx : 1 ∈ smallDivisors t u := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr ht,hu⟩
  let v := (smallDivisors t u).max' ⟨1,hx⟩
  have hv : v ∈ smallDivisors t u := Finset.max'_mem _ _
  have hv1 : 1 ≤ v := Finset.le_max' _ _ hx
  obtain ⟨hvt,hvu⟩ := Finset.mem_filter.mp hv
  have hEq : smallDivisors t u = smallDivisors t v := by
    ext a
    constructor
    · intro ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,Finset.le_max' _ _ ha⟩
    · intro ha
      obtain ⟨h,t⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h,t.trans hvu⟩
  have hM : divisorRating t v ≤ quotientMassBound t := by
    unfold quotientMassBound
    rw [dif_neg ht]
    exact Finset.le_sup' _ hvt
  have h0 : 0 ≤ quotientMassBound t := (by
    unfold divisorRating divisorSum
    exact div_nonneg (Nat.cast_nonneg _) (by positivity) : 0 ≤ divisorRating t v).trans hM
  have hvp : (0:ℚ) < v := by exact_mod_cast (show 0<v from hv1)
  have h := (div_le_iff₀ hvp).mp hM
  unfold divisorSum at h ⊢
  rw [hEq]
  exact (h.trans (mul_le_mul_of_nonneg_left (show (v:ℚ) ≤ u by exact_mod_cast hvu) h0)).trans_eq (mul_comm _ _)

section Rows
variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
variable [Fintype G] [DecidableEq G] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
variable {n : ℕ} (H : Fin n → Subgroup G) (g : Fin n → G)

def cellsInRow (d : ℕ) : Finset ℕ :=
  ((splitIndices N H).filter (fun i => row N (H i) = d)).image (fun i => cell N (H i))

theorem cellsInRow_subset (d : ℕ) : cellsInRow N H d ⊆ properIndices N := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  have hs := (mem_splitIndices N H).mp (Finset.mem_filter.mp hi).1
  have h : 1 < cell N (H i) := by
    have h1 := cell_pos N (H i)
    have h2 := mt (cell_eq_one N (H i)).mp hs
    omega
  exact (mem_properIndices N _).mpr ⟨h, (H i).subgroupOf N, rfl⟩

theorem row_cells_injective (hDistinct : Injective (fun i => (H i).index)) (d : ℕ) :
    (↑((splitIndices N H).filter (fun i => row N (H i) = d)) : Set (Fin n)).InjOn
      (fun i => cell N (H i)) := by
  intro i hi k hk he
  have hi' := (Finset.mem_filter.mp (show i ∈ _ from hi)).2
  have hk' := (Finset.mem_filter.mp (show k ∈ _ from hk)).2
  have h1 := row_mul_index N (H i)
  have h2 := row_mul_index N (H k)
  have hd : 0 < d := hi' ▸ row_pos N (H i)
  change cell N (H i) = cell N (H k) at he
  rw [hi', he] at h1
  rw [hk'] at h2
  exact hDistinct (Nat.eq_of_mul_eq_mul_left hd (h1.trans h2.symm))

theorem mass_in_rows
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹*x ∈ H i)
    (hDistinct : Injective (fun i => (H i).index))
    {t : ℕ} (ht : t ≠ 0) (hdvd : Nat.card (G ⧸ N) ∣ t) :
    ((uncovered N H g).card : ℚ) =
      ∑ d ∈ smallDivisors t (uncovered N H g).card, (d : ℚ) *
        ∑ a ∈ cellsInRow N H d, (1 : ℚ) / a := by
  classical
  let R := splitIndices N H
  let D := smallDivisors t (uncovered N H g).card
  let rr (i : Fin n) := row N (H i)
  let aa (i : Fin n) := cell N (H i)
  let W (i : Fin n) : ℚ := (rr i : ℚ) * (1 / (aa i : ℚ))
  have hMaps : ∀ i ∈ R, rr i ∈ D := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(row_dvd N (H i)).trans hdvd,ht⟩,?_⟩
    change row N (H i) ≤ _
    rw [← imagePart_card N H g i]
    exact Finset.card_le_card (imagePart_subset_uncovered N H g hi hp)
  rw [mass_of_split_parts N H g hp]
  change ∑ i ∈ R, W i = ∑ d ∈ D, (d : ℚ) * ∑ a ∈ cellsInRow N H d, (1 : ℚ) / a
  rw [← Finset.sum_fiberwise_of_maps_to hMaps W]
  apply Finset.sum_congr rfl
  intro d _
  unfold cellsInRow
  rw [Finset.sum_image (row_cells_injective N H hDistinct d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : rr i = d := (Finset.mem_filter.mp hi).2
  simp [W, rr, aa, he]

end Rows

/-- The actual manuscript's normal extension lemma, independent of the
almost-simple classification: the quotient repetition and the strict
numerical bound imply repetition in the original group. -/
theorem normal_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {t : ℕ} (ht : t ≠ 0) (hDiv : Nat.card (G ⧸ N) ∣ t)
    (hQ : CosetIndexRepetition (G ⧸ N)) (hSmall : kernelMass N * quotientMassBound t < 1) :
    CosetIndexRepetition G := by
  classical
  haveI := Fintype.ofFinite G
  haveI := Fintype.ofFinite (G ⧸ N)
  intro n hn H g hp
  by_cases hW : ∀ i, N ≤ H i
  · exact repeat_if_all_whole N hn H g hp hQ hW
  by_contra! h
  have hDistinct : Injective (fun i => (H i).index) := by
    intro i k he
    by_contra hne
    exact h i k hne he
  obtain ⟨i,hi⟩ := not_forall.mp hW
  have hi' : i ∈ splitIndices N H := (mem_splitIndices N H).mpr hi
  let u := (uncovered N H g).card
  have hu : 0 < u := by
    have hh := Finset.card_le_card (imagePart_subset_uncovered N H g hi' hp)
    rw [imagePart_card] at hh
    exact (row_pos N (H i)).trans_le hh
  have hMass := mass_in_rows N H g hp hDistinct ht hDiv
  apply extension_fibre_contradiction (cellsInRow N H) (properIndices N) (smallDivisors t u)
    (fun a => (1:ℚ)/a) (fun d => (d:ℚ)) (u:ℚ) (kernelMass N) (quotientMassBound t)
  · exact_mod_cast hu
  · exact kernelMass_nonneg N
  · intro i; positivity
  · intro i; positivity
  · intro d _; exact cellsInRow_subset N H d
  · exact hMass
  · exact le_rfl
  · rw [← Nat.cast_sum]
    exact divisorSum_le_mul_bound ht hu
  · exact hSmall

#print axioms mass_in_rows
#print axioms divisorSum_le_mul_bound
#print axioms normal_extension

end
end HS.AlmostSimple
