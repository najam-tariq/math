import NT.MathematicalPhysics.Aklt.SeparatedSpinBlock

open Finset Filter
open scoped BigOperators Topology

namespace AKLT.CoarseRegion

variable {d : ℕ}

def offsetEmbedding (w : Base d) : Base d ↪ Base d :=
  ⟨fun x => w+x,fun _ _ h => add_left_cancel h⟩

noncomputable def shiftedCube (d N : ℕ) (w : Base d) : Finset (Base d) :=
  (cube d N).map (offsetEmbedding w)

@[simp] theorem shiftedCube_card (d N : ℕ) (w : Base d) :
    (shiftedCube d N w).card=(cube d N).card := Finset.card_map _

theorem shiftedCube_subset_expanded (N K : ℕ) (w : Base d)
    (hw : ∀ j, 0≤w j ∧ w j≤(K:ℤ)) :
    shiftedCube d N w⊆cube d (N+K) := by
  classical
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  apply (mem_cube _ _).mpr
  intro j
  have h := (mem_cube N x).mp hx j
  have ht := hw j
  change 0≤w j+x j ∧ w j+x j<((N+K:ℕ):ℤ)
  omega

theorem cube_subset_expanded (d N K : ℕ) : cube d N⊆cube d (N+K) := by
  intro x hx
  exact (mem_cube _ _).mpr (fun j => by have h := (mem_cube _ _).mp hx j; omega)

/-- The volume increase under any fixed additive enlargement of a
coarse cube is negligible compared to the cube volume. -/
theorem cube_expansion_relative_zero (d K : ℕ) :
    Tendsto (fun n : ℕ => ((((cube d (n+1+K)).card:ℝ)/((cube d (n+1)).card:ℝ))-1))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => (K:ℝ)/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => (1+(K:ℝ)/((n+1:ℕ):ℝ))^(d+1)-1) atTop (𝓝 0) := by
    simpa using ((hdiv.const_add 1).pow (d+1)).sub_const 1
  have he (n : ℕ) : (((cube d (n+1+K)).card:ℝ)/((cube d (n+1)).card:ℝ))-1 =
      (1+(K:ℝ)/((n+1:ℕ):ℝ))^(d+1)-1 := by
    rw [cube_card,cube_card,Nat.cast_pow,Nat.cast_pow,←div_pow,Nat.cast_add]
    have hN : ((n+1:ℕ):ℝ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [add_div,div_self hN]
  simpa only [he] using hlim

/-- Each side of the symmetric difference between a cube and any fixed
nonnegative translate has vanishing relative cardinality. -/
theorem shiftedCube_relative_difference_zero (d : ℕ) (w : Base d)
    (hw : ∀ j, 0≤w j) :
    Tendsto (fun n : ℕ => (((shiftedCube d (n+1) w \ cube d (n+1)).card:ℝ) /
      ((cube d (n+1)).card:ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (((cube d (n+1) \ shiftedCube d (n+1) w).card:ℝ) /
      ((cube d (n+1)).card:ℝ))) atTop (𝓝 0) := by
  let K := ∑ j : Axis d, (w j).toNat
  have hK (j : Axis d) : w j≤(K:ℤ) := by
    rw [←Int.toNat_of_nonneg (hw j)]
    exact_mod_cast single_le_sum (f:=fun j : Axis d => (w j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hequal (N : ℕ) :
      (cube d N \ shiftedCube d N w).card=(shiftedCube d N w \ cube d N).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (shiftedCube_card d N w).symm
  have hlim : Tendsto (fun n : ℕ => (((shiftedCube d (n+1) w \ cube d (n+1)).card:ℝ) /
      ((cube d (n+1)).card:ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => div_nonneg (by positivity) (by positivity)) _ (cube_expansion_relative_zero d K)
    intro n
    let N := n+1
    have hS : shiftedCube d N w⊆cube d (N+K) := shiftedCube_subset_expanded N K w (fun j => ⟨hw j,hK j⟩)
    have hB : cube d N⊆cube d (N+K) := cube_subset_expanded d N K
    have hle := card_le_card (sdiff_subset_sdiff hS (Subset.rfl : cube d N⊆cube d N))
    calc
      _ ≤ (((cube d (N+K) \ cube d N).card:ℝ) / (cube d N).card) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      _ = _ := by
        rw [card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hB),sub_div]
        have hpos : 0<(cube d N).card := by rw [cube_card]; exact Nat.pow_pos (Nat.succ_pos n)
        rw [div_self (by exact_mod_cast hpos.ne')]
  exact ⟨hlim,by simp_rw [hequal]; exact hlim⟩

#print axioms cube_expansion_relative_zero
#print axioms shiftedCube_relative_difference_zero

end AKLT.CoarseRegion
