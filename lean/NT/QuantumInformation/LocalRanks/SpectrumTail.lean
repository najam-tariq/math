import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace SeparableVolume
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev N (I : Type*) [Fintype I] : ℕ := Fintype.card I

def tailSet (lam : I→ℝ) : Finset I :=
  Finset.univ.filter fun i => lam i≤4/(N I:ℝ)

def tailMean (lam : I→ℝ) : ℝ :=
  (∑ i∈tailSet lam,lam i)/((tailSet lam).card:ℝ)

def tailDeviation (lam : I→ℝ) : ℝ :=
  ∑ i∈tailSet lam,|lam i-tailMean lam|

theorem tail_card_lower [Nonempty I] {lam : I→ℝ} (hlam : lam∈stdSimplex ℝ I) :
    3*(N I:ℝ)/4≤((tailSet lam).card:ℝ) := by
  have hN : 0<(N I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let B := Finset.univ.filter fun i : I => 4/(N I:ℝ)<lam i
  have hB : B=Finset.univ \ tailSet lam := by
    ext i
    simp [B,tailSet,not_le]
  have hcard : B.card+(tailSet lam).card=N I := by
    rw [hB,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    rfl
  have h := calc
    ((B.card:ℝ)*(4/(N I:ℝ))) = ∑ i∈B,4/(N I:ℝ) := by simp
    _ ≤ ∑ i∈B,lam i := Finset.sum_le_sum fun i hi => ((Finset.mem_filter.mp hi).2).le
    _ ≤ ∑ i,lam i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hlam.1 i
    _ = 1 := hlam.2
  have hb : (B.card:ℝ)*4≤(N I:ℝ) := by
    rw [← mul_div_assoc] at h
    simpa only [one_mul] using (div_le_iff₀ hN).mp h
  have hc : (B.card:ℝ)+(tailSet lam).card=N I := by exact_mod_cast hcard
  linarith only [hb,hc]

theorem tailMean_mem [Nonempty I] {lam : I→ℝ} (hlam : lam∈stdSimplex ℝ I) :
    0≤tailMean lam ∧ tailMean lam≤4/(N I:ℝ) := by
  have hN : 0<(N I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hJ : 0<((tailSet lam).card:ℝ) := (by positivity : 0<3*(N I:ℝ)/4).trans_le
    (tail_card_lower hlam)
  unfold tailMean
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => hlam.1 i) hJ.le,?_⟩
  apply (div_le_iff₀ hJ).mpr
  calc
    _ ≤ ∑ i∈tailSet lam,4/(N I:ℝ) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ = _ := by simp [mul_comm]

/-- A small L¹ tail deviation forces a large set of clustered eigenvalues. -/
theorem clustered_tail_half [Nonempty I] {lam : I→ℝ} (hlam : lam∈stdSimplex ℝ I)
    {ε : ℝ} (hε : 0<ε) (hδ : tailDeviation lam≤ε) :
    ∃ G : Finset I, N I/2≤G.card ∧
      ∀ i∈G, |lam i-tailMean lam|≤8*ε/(N I:ℝ) := by
  let J := tailSet lam
  let G := J.filter fun i => |lam i-tailMean lam|≤8*ε/(N I:ℝ)
  let B := J \ G
  have hN : 0<(N I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (B.card:ℝ)+G.card=J.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J)
  have hB := calc
    ((B.card:ℝ)*(8*ε/(N I:ℝ))) = ∑ i∈B,8*ε/(N I:ℝ) := by simp
    _ ≤ ∑ i∈B,|lam i-tailMean lam| := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hij,hig⟩ := Finset.mem_sdiff.mp hi
      exact (lt_of_not_ge (fun h => hig (Finset.mem_filter.mpr ⟨hij,h⟩))).le
    _ ≤ tailDeviation lam := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : B⊆J)
      fun i _ _ => abs_nonneg _
    _ ≤ ε := hδ
  have hb' : (B.card:ℝ)*8*ε≤ε*(N I:ℝ) := by
    apply (div_le_iff₀ hN).mp
    convert hB using 1
    ring
  have hb : (B.card:ℝ)*8≤(N I:ℝ) :=
    le_of_mul_le_mul_right (by simpa [mul_comm ε] using hb') hε
  have hJ : 3*(N I:ℝ)/4≤(J.card:ℝ) := tail_card_lower hlam
  have hg : (N I:ℝ)/2≤G.card := by linarith only [hb,hJ,hcard]
  have hi : 2*(G.card:ℝ)≥N I := by linarith only [hg]
  have hnat : N I≤2*G.card := by exact_mod_cast hi
  exact ⟨G,by omega,fun i hi => (Finset.mem_filter.mp hi).2⟩

/-- The cluster can be covered by a fixed grid of spacing ε/N.
The resulting interval has length 18 ε/N. -/
theorem clustered_tail_grid [Nonempty I] {lam : I→ℝ} (hlam : lam∈stdSimplex ℝ I)
    {ε : ℝ} (hε : 0<ε) (hδ : tailDeviation lam≤ε) :
    ∃ m : ℕ, m≤⌊4/ε⌋₊ ∧ ∃ G : Finset I,N I/2≤G.card ∧
      ∀ i∈G,|lam i-(m:ℝ)*ε/(N I:ℝ)|≤9*ε/(N I:ℝ) := by
  obtain ⟨G,hG,hnear⟩ := clustered_tail_half hlam hε hδ
  obtain ⟨hμ₀,hμ⟩ := tailMean_mem hlam
  have hN : 0<(N I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q := tailMean lam*(N I:ℝ)/ε
  have hq₀ : 0≤q := div_nonneg (mul_nonneg hμ₀ hN.le) hε.le
  have hq : q≤4/ε := by
    apply div_le_div_of_nonneg_right _ hε.le
    exact (le_div_iff₀ hN).mp hμ
  let m := ⌊q⌋₊
  refine ⟨m,Nat.floor_mono hq,G,hG,fun i hi => ?_⟩
  have hm := Nat.floor_le hq₀
  have hm' := Nat.lt_floor_add_one q
  have hm₀ : 0≤tailMean lam-(m:ℝ)*ε/(N I:ℝ) := by
    have h := (le_div_iff₀ hε).mp (show (m:ℝ)≤q from hm)
    exact sub_nonneg.mpr ((div_le_iff₀ hN).mpr h)
  have hclose : tailMean lam-(m:ℝ)*ε/(N I:ℝ)≤ε/(N I:ℝ) := by
    have h := (div_lt_iff₀ hε).mp (show q<(m:ℝ)+1 from hm')
    apply (le_div_iff₀ hN).mpr
    rw [sub_mul,div_mul_cancel₀ _ hN.ne']
    linarith only [h]
  calc
    _ ≤ |lam i-tailMean lam|+|tailMean lam-(m:ℝ)*ε/(N I:ℝ)| := abs_sub_le _ _ _
    _ ≤ 8*ε/(N I:ℝ)+ε/(N I:ℝ) :=
      add_le_add (hnear i hi) (by rwa [abs_of_nonneg hm₀])
    _ = _ := by ring

theorem bounded_tail_square_sum [Nonempty I] {lam : I→ℝ} (hlam : lam∈stdSimplex ℝ I) :
    (∑ i∈tailSet lam,(lam i)^2)≤4/(N I:ℝ) := by
  have hN : 0<(N I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ i∈tailSet lam,lam i)≤1 := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun i _ _ => hlam.1 i).trans_eq hlam.2
  calc
    _ ≤ ∑ i∈tailSet lam,(4/(N I:ℝ))*lam i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (hlam.1 i)
    _ = (4/(N I:ℝ))*(∑ i∈tailSet lam,lam i) := by rw [Finset.mul_sum]
    _ ≤ 4/(N I:ℝ) := by
      have hprod := mul_le_mul_of_nonneg_left hsum (show 0≤4/(N I:ℝ) by positivity)
      rwa [mul_one] at hprod

#print axioms tail_card_lower
#print axioms clustered_tail_grid
#print axioms bounded_tail_square_sum
end
end SeparableVolume
