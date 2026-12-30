import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcExclusion

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- Robust pointwise choices can be made constant on finitely many
disjoint open subintervals without losing parameter measure. The
explicit count is suitable for a later per-cell exclusion cost. -/
theorem returnChoice_partition {ι : Type*} (good : ι→ℝ→Prop)
    {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ)
    (hchoice : ∀ t∈Ioo l r, ∃ i, ∀ u∈Ioo l r, |u-t|≤δ → good i u) :
    ∃ (N : ℕ) (choice : Fin N→ι) (left right : Fin N→ℝ),
      0 < N ∧ (N:ℝ) ≤ (r-l)/δ+1 ∧
      (∀ j, l ≤ left j ∧ left j < right j ∧ right j ≤ r ∧ right j-left j ≤ δ ∧
        right j-left j = (r-l)/(N:ℝ)) ∧
      Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
      (∀ j, ∀ u∈Ioo (left j) (right j), good (choice j) u) ∧
      volume (⋃ j, Ioo (left j) (right j)) = volume (Ioo l r) := by
  classical
  let N : ℕ := ⌊(r-l)/δ⌋₊+1
  have hN : 0 < N := by dsimp only [N]; omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let w := (r-l)/(N:ℝ)
  have hw : 0 < w := div_pos (sub_pos.mpr hlr) hNr
  have hcount : (N:ℝ) ≤ (r-l)/δ+1 := by
    dsimp only [N]
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlr.le) hδ.le)) le_rfl
  have hwδ : w ≤ δ := by
    have hn : (r-l)/δ < (N:ℝ) := by
      dsimp only [N]
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    apply (div_le_iff₀ hNr).mpr
    exact (mul_comm (N:ℝ) δ ▸ (div_lt_iff₀ hδ).mp hn).le
  let L (j : Fin N) := l+(j.val:ℝ)*w
  let R (j : Fin N) := l+((j.val:ℝ)+1)*w
  have hend : (N:ℝ)*w = r-l := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hNr.ne')
  have hgap (j : Fin N) : R j-L j=w := by dsimp only [R,L]; ring
  have hI (j : Fin N) : l ≤ L j ∧ L j < R j ∧ R j ≤ r := by
    have hj : (j.val:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast j.isLt
    refine ⟨?_, sub_pos.mp ((hgap j).symm ▸ hw),?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · have hu := mul_le_mul_of_nonneg_right hj hw.le
      change l+((j.val:ℝ)+1)*w ≤ r
      rw [hend] at hu
      linarith only [hu]
  have hdisj (i j : Fin N) (hij : i < j) :
      Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)) := by
    have hi : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1≤j.val from hij)
    have hj : R i ≤ L j := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hi hw.le)
    exact Set.disjoint_left.mpr fun _ hx hy => (hy.1.trans (hx.2.trans_le hj)).false
  have hp : Pairwise (fun i j => Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j))) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj i j h
    · exact (hdisj j i h).symm
  let mid (j : Fin N) := (L j+R j)/2
  have hmid (j : Fin N) : mid j∈Ioo l r := by
    obtain ⟨hleft,hj,hright⟩ := hI j
    change l < (L j+R j)/2 ∧ (L j+R j)/2 < r
    constructor <;> linarith only [hleft,hj,hright]
  choose label hl using fun j : Fin N => hchoice (mid j) (hmid j)
  have hvalid (j : Fin N) (u : ℝ) (hu : u∈Ioo (L j) (R j)) : good (label j) u := by
    obtain ⟨hleft,_,hright⟩ := hI j
    apply hl j u ⟨hleft.trans_lt hu.1,hu.2.trans_le hright⟩
    apply abs_le.mpr
    change -δ ≤ u-(L j+R j)/2 ∧ u-(L j+R j)/2 ≤ δ
    have hg := hgap j
    constructor <;> linarith only [hu.1,hu.2,hg,hwδ,hw]
  refine ⟨N,label,L,R,hN,hcount,fun j => ⟨(hI j).1,(hI j).2.1,(hI j).2.2,
    (hgap j).trans_le hwδ,hgap j⟩,hp,hvalid,?_⟩
  rw [measure_iUnion hp (fun _ => measurableSet_Ioo)]
  simp only [Real.volume_Ioo,hgap,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [nsmul_eq_mul,←ENNReal.ofReal_natCast N,←ENNReal.ofReal_mul (Nat.cast_nonneg N),hend]

#print axioms returnChoice_partition

end
end AutonomousStrange.BaseProjective
