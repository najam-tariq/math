import NT.DiscreteGeometry.MixedPackings.Lattice

open Set Finset

namespace TSStack
noncomputable section

lemma sq_le_sq_of_abs_le {x a : ℝ} (_ha : 0≤a) (h : |x|≤a) : x^2≤a^2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The parity correction on a rounded coordinate of largest error gives
the exact uniform covering bound of one for D₃. -/
theorem D3_cover (x : R3) : ∃ z : Z3, D3 z ∧ sqr (x-asReal z)≤1 := by
  classical
  let q : Z3 := fun i => round (x i)
  let r : R3 := x-asReal q
  have hr (i : Fin 3) : |r i|≤1/2 := abs_sub_round (x i)
  by_cases hq : D3 q
  · refine ⟨q,hq,?_⟩
    change ∑ i, (r i)^2 ≤ _
    calc
      _ ≤ ∑ _i : Fin 3, (1/2:ℝ)^2 := Finset.sum_le_sum
        (fun i _ => sq_le_sq_of_abs_le (by norm_num) (hr i))
      _ ≤ _ := by norm_num [Fin.sum_univ_three]
  · obtain ⟨k,_,hk⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
      (fun i => |r i|) Finset.univ_nonempty
    let a : ℝ := |r k|
    have ha₀ : 0≤a := abs_nonneg _
    have ha₁ : a≤1/2 := hr k
    let s : ℤ := if 0≤r k then 1 else -1
    let z : Z3 := fun i => q i + if i=k then s else 0
    refine ⟨z,?_ ,?_⟩
    · change Even (∑ i : Fin 3, (q i + (if i=k then s else 0)))
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
      change ¬ Even (∑ i : Fin 3, q i) at hq
      by_cases h : 0≤r k
      · rw [show s=1 from if_pos h,Int.even_add_one]
        exact hq
      · rw [show s=(-1:ℤ) from if_neg h,← sub_eq_add_neg,Int.even_sub_one]
        exact hq
    · have hz (i : Fin 3) :
          ((x-asReal z) i)^2 ≤ a^2 + if i=k then (1-a)^2-a^2 else 0 := by
        by_cases hi : i=k
        · subst i
          have he : (x-asReal z) k = r k-(s:ℝ) := by
            change x k-((q k + if k=k then s else 0:ℤ):ℝ)=_
            simp only [if_true,Int.cast_add,r,Pi.sub_apply,asReal]
            ring
          rw [he,if_pos rfl]
          by_cases h : 0≤r k
          · dsimp [a,s]
            rw [if_pos h,Int.cast_one,abs_of_nonneg h]
            ring_nf
            exact le_rfl
          · dsimp [a,s]
            rw [if_neg h,Int.cast_neg,Int.cast_one,abs_of_neg (lt_of_not_ge h)]
            ring_nf
            exact le_rfl
        · have he : (x-asReal z) i = r i := by
            change x i-((q i+if i=k then s else 0:ℤ):ℝ)=_
            rw [if_neg hi,add_zero]
            rfl
          rw [he,if_neg hi,add_zero]
          exact sq_le_sq_of_abs_le ha₀ (hk i (Finset.mem_univ _))
      unfold sqr
      calc
        _ ≤ ∑ i : Fin 3, (a^2+if i=k then (1-a)^2-a^2 else 0) :=
          Finset.sum_le_sum (fun i _ => hz i)
        _ = (1-a)^2+2*a^2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true,
            Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
        _ ≤ 1 := by
          have hs : 0≤a*(2-3*a) := mul_nonneg ha₀ (by linarith only [ha₁])
          nlinarith only [hs]

#print axioms D3_cover

end
end TSStack
