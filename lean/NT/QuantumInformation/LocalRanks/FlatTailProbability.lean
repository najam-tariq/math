import NT.QuantumInformation.LocalRanks.SimplexMarginal
import Mathlib.Data.Nat.Factorial.Basic

open Finset Set MeasureTheory
open scoped BigOperators ENNReal
namespace SeparableVolume
noncomputable section

/-- Retaining all but the omitted chart coordinate reduces a cardinal
guarantee by at most one. -/
lemma card_succ_labels (m : ℕ) (G : Finset (Fin (m+1))) :
    G.card≤(Finset.univ.filter (fun i : Fin m => i.succ∈G)).card+1 := by
  classical
  have h₁ : G.card=(∑ i : Fin (m+1),if i∈G then (1:ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp
  have h₂ : (Finset.univ.filter (fun i : Fin m => i.succ∈G)).card =
      (∑ i : Fin m,if i.succ∈G then (1:ℕ) else 0) := by rw [← Finset.sum_filter]; simp
  rw [h₁,h₂,Fin.sum_univ_succ]
  split <;> omega

def chartBox {m : ℕ} (S : Finset (Fin m)) (z r : ℝ) : Set (Fin m→ℝ) :=
  {x | ∀ i∈S,x i∈Icc (z-r) (z+r)}

theorem uniformSimplexChart_box_pow (m : ℕ) (S : Finset (Fin m)) (z : ℝ)
    {r : ℝ} (hr : 0≤r) :
    uniformSimplexChart m (chartBox S z r) ≤ (ENNReal.ofReal ((m:ℝ)*(2*r)))^S.card := by
  have hc : S.card≤m := by simpa using Finset.card_le_univ S
  have h := uniformSimplexChart_box_bound m S (a:=z-r) (b:=z+r) (by linarith)
  have hdiff : z+r-(z-r)=2*r := by ring
  unfold chartBox
  rw [hdiff] at h
  refine h.trans ?_
  have hfac : (m.factorial:ℝ≥0∞)*((m-S.card).factorial:ℝ≥0∞)⁻¹ =
      (m.descFactorial S.card:ℝ≥0∞) := by
    nth_rw 1 [← Nat.factorial_mul_descFactorial hc]
    rw [Nat.cast_mul,mul_comm (↑((m-S.card).factorial) : ℝ≥0∞),mul_assoc,
      ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp),mul_one]
  rw [← mul_assoc,mul_comm (↑(m.factorial) : ℝ≥0∞),mul_assoc,hfac,
    ENNReal.ofReal_mul (by positivity : 0≤(m:ℝ)),mul_pow,ENNReal.ofReal_natCast,mul_comm ((m:ℝ≥0∞)^S.card)]
  exact mul_le_mul_right (by exact_mod_cast Nat.descFactorial_le_pow m S.card) _

/-- Finite bad-spectrum estimate in the actual normalized affine
chart of the ordinary simplex. The one coordinate not in that
chart is dropped; the same exponential order results. -/
theorem flatTail_probability_bound (m : ℕ) {ε : ℝ} (hε : 0<ε) :
    uniformSimplexChart m {x | tailDeviation (completedSpectrum x)≤ε} ≤
      ((⌊4/ε⌋₊+1:ℕ):ℝ≥0∞)*(2:ℝ≥0∞)^m*
        (ENNReal.ofReal (18*ε))^((m+1)/2-1) := by
  classical
  let k : ℕ := (m+1)/2-1
  let U : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  let g : Finset ℕ := Finset.range (⌊4/ε⌋₊+1)
  let ctr : ℕ→ℝ := fun j => (j:ℝ)*ε/((m+1:ℕ):ℝ)
  let rad : ℝ := 9*ε/((m+1:ℕ):ℝ)
  let E := {x : Fin m→ℝ | tailDeviation (completedSpectrum x)≤ε}
  let Q : ℕ→Set (Fin m→ℝ) := fun j => ⋃ S∈U,chartBox S (ctr j) rad
  have hsrc : E∩simplexBody m 1 ⊆ ⋃ j∈g,Q j := by
    rintro x ⟨hx,hbody⟩
    obtain ⟨j,hj,G,hG,hnear⟩ := clustered_tail_grid (completedSpectrum_simplex hbody) hε hx
    have hk : k≤(Finset.univ.filter fun i : Fin m => i.succ∈G).card := by
      have h := card_succ_labels m G
      have hh : (m+1)/2≤G.card := by simpa only [Fintype.card_fin] using hG
      unfold k
      omega
    obtain ⟨S,hS,hSsize⟩ := Finset.exists_subset_card_eq hk
    have hU : S∈U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hSsize⟩
    have hj' : j∈g := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj',?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨hU,?_⟩⟩
    intro i hi
    have hh := hnear i.succ (Finset.mem_filter.mp (hS hi)).2
    simp only [Fintype.card_fin,completedSpectrum,Fin.cons_succ] at hh
    obtain ⟨hlo,hup⟩ := abs_le.mp hh
    exact ⟨by dsimp [ctr,rad]; linarith only [hlo],by dsimp [ctr,rad]; linarith only [hup]⟩
  have he : uniformSimplexChart m E=uniformSimplexChart m (E∩simplexBody m 1) := by
    simp [uniformSimplexChart,Measure.restrict_apply' (measurable_simplexBody m 1),Set.inter_assoc]
  have hbox (j : ℕ) (S : Finset (Fin m)) (hS : S∈U) :
      uniformSimplexChart m (chartBox S (ctr j) rad)≤(ENNReal.ofReal (18*ε))^k := by
    have hf : (m:ℝ)*(2*rad)≤18*ε := by
      have hp : (0:ℝ)<((m+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      unfold rad
      rw [← mul_div_assoc,← mul_div_assoc]
      apply (div_le_iff₀ hp).mpr
      push_cast
      nlinarith only [hε.le]
    refine (uniformSimplexChart_box_pow m S (ctr j) (by unfold rad; positivity)).trans ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hf) _
  have hUcard : U.card≤2^m := by
    have hs : U ⊆ (Finset.univ : Finset (Fin m)).powerset :=
      fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
    have hh := Finset.card_le_card hs
    simpa only [U,Finset.card_powerset,Finset.card_univ,Fintype.card_fin] using hh
  change uniformSimplexChart m E≤_
  rw [he]
  calc
    _ ≤ uniformSimplexChart m (⋃ j∈g,Q j) := measure_mono hsrc
    _ ≤ ∑ j∈g,uniformSimplexChart m (Q j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j∈g,(2:ℝ≥0∞)^m*(ENNReal.ofReal (18*ε))^k := by
      apply Finset.sum_le_sum
      intro j _
      refine (measure_biUnion_finset_le U _).trans ?_
      calc
        _ ≤ ∑ _S∈U,(ENNReal.ofReal (18*ε))^k := Finset.sum_le_sum (hbox j)
        _ = (U.card:ℝ≥0∞)*(ENNReal.ofReal (18*ε))^k := by simp
        _ ≤ _ := by
          have hc : (U.card:ℝ≥0∞)≤(2:ℝ≥0∞)^m := by exact_mod_cast hUcard
          exact mul_le_mul_of_nonneg_right hc bot_le
    _ = _ := by simp only [g,k,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]

#print axioms uniformSimplexChart_box_pow
#print axioms flatTail_probability_bound
end
end SeparableVolume
