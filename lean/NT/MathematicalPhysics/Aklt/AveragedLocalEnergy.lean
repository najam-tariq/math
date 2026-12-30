import NT.MathematicalPhysics.Aklt.GroundStateConvexity

open Complex Finset Filter
open scoped BigOperators Topology ComplexOrder

namespace AKLT.CoarseRegion

open Site LocalAlgebra FiniteTensor

attribute [local instance] siteDecEq

variable {d : ℕ}

/-- The total expectation of translates of one fixed bond is controlled
by a containing cube's total energy. No assumption that the state
is invariant, or that its translates are ground states, is used. -/
theorem sum_translated_bond_le_cube_energy (ω : AKLTAlgebraicState d) (N M : ℕ)
    (u v : Site d (8*(d+1))) (huv : (lattice d (8*(d+1))).Adj u v)
    (hu : ∀ j, 0≤anchor u j ∧ anchor u j+1<(M:ℤ))
    (hv : ∀ j, 0≤anchor v j ∧ anchor v j+1<(M:ℤ)) :
    (∑ t : ↥(cube d N), ((ω.pullback (translation (r:=8*(d+1)) t.val).toEquiv).evalLocal
      (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re) ≤ cubeEnergy d (N+M) ω := by
  obtain ⟨f,hf⟩ := translated_bond_countable_in_cube N M u v huv hu hv
  let E := internalBonds (cube d (N+M)) (8*(d+1))
  let P (e : ↥E) :=
    (ω.evalLocal (pairSupport e.val.lo.val e.val.hi.val) (physicalPairOn e.val.lo.val e.val.hi.val (2*(d+1)))).re
  have h (t : ↥(cube d N)) :
      ((ω.pullback (translation (r:=8*(d+1)) t.val).toEquiv).evalLocal
        (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re = P (f t) := by
    let e := (translation (r:=8*(d+1)) t.val).toEquiv
    rw [AlgebraicState.pullback_evalLocal ω e (pair_relabel e u v),relabelMatrix_physicalPairOn]
    unfold P
    obtain h|h := hf t
    · rw [h.1,h.2]
      rfl
    · rw [h.1,h.2,evalLocal_physicalPair_swap]
      rfl
  have hn (e : ↥E) : 0≤P e := (Complex.nonneg_iff.mp (evalLocal_physicalPair_nonneg
    (2*(d+1)) ω _ _ (fun he => e.val.ne (Subtype.ext he)))).1
  have hE : cubeEnergy d (N+M) ω = ∑ e : ↥E, P e := by
    unfold cubeEnergy physicalCubeHamiltonian
    rw [state_physicalHamiltonian_eq_sum_local,Complex.re_sum]
    exact (Finset.sum_attach _ _).symm
  rw [hE]
  simp_rw [h]
  calc
    _ = ∑ i∈univ.map f, P i := (Finset.sum_map univ f P).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hn e)

private theorem energy_polynomial_bound (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (N M : ℕ) (hNM : M≤N) :
    cubeEnergy d (N+M) ω ≤ (2*((d:ℝ)+1))^2 * 2^d * (N:ℝ)^d := by
  let C : ℝ := (2*((d:ℝ)+1))^2
  have he : cubeEnergy d (N+M) ω ≤ C*((N:ℝ)+(M:ℝ))^d := by
    refine (ground_cube_energy_le_crossings d (N+M) ω hG).2.trans ?_
    have hc := crossing_count_polynomial d (N+M)
    unfold C
    exact_mod_cast hc
  have hh : (M:ℝ)≤(N:ℝ) := by exact_mod_cast hNM
  calc
    _ ≤ C*(2*(N:ℝ))^d := he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _))
    _ = _ := by rw [mul_pow,←mul_assoc]

theorem cubeTranslationAverage_bond_energy_zero (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (M : ℕ)
    (u v : Site d (8*(d+1))) (huv : (lattice d (8*(d+1))).Adj u v)
    (hu : ∀ j, 0≤anchor u j ∧ anchor u j+1<(M:ℤ))
    (hv : ∀ j, 0≤anchor v j ∧ anchor v j+1<(M:ℤ)) :
    Tendsto (fun n : ℕ => ((cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω).evalLocal
      (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re) atTop (𝓝 0) := by
  let C : ℝ := (2*((d:ℝ)+1))^2 * 2^d
  let f (n : ℕ) : ℝ := ((cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω).evalLocal
    (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re
  change Tendsto f atTop (𝓝 0)
  have hlo (n) : 0≤f n := (Complex.nonneg_iff.mp (evalLocal_physicalPair_nonneg (2*(d+1))
    (cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω) u v huv.ne)).1
  have hhi (n : ℕ) (hn : M≤n) : f n≤C/((n+1:ℕ):ℝ) := by
    let N := n+1
    have hN : (0:ℝ)<N := by exact_mod_cast Nat.succ_pos n
    have hNM : M≤N := hn.trans (Nat.le_succ n)
    change ((cubeTranslationAverage d N (Nat.succ_pos n) ω).evalLocal
        (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re ≤ C/(N:ℝ)
    rw [cubeTranslationAverage_evalLocal,Complex.re_sum]
    have hreal : ((cube d N).card:ℂ)⁻¹ = Complex.ofReal (((cube d N).card:ℝ)⁻¹) := by
      simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
    simp only [hreal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [←Finset.mul_sum]
    have he := sum_translated_bond_le_cube_energy ω N M u v huv hu hv
    have hb : cubeEnergy d (N+M) ω ≤ C*(N:ℝ)^d := energy_polynomial_bound ω hG N M hNM
    calc
      _ ≤ ((cube d N).card:ℝ)⁻¹*(C*(N:ℝ)^d) :=
        mul_le_mul_of_nonneg_left (he.trans hb) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by
        rw [cube_card,Nat.cast_pow,pow_succ]
        field_simp
  have hupper : Tendsto (fun n : ℕ => C/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall hlo) (eventually_atTop.mpr ⟨M,hhi⟩)

private theorem cubeSite_anchor_mem (M : ℕ) (x : Region (cube d M) (8*(d+1))) :
    anchor x.val∈cube d M := by
  have hx := x.property
  cases h : x.val with
  | hub a => exact (hub_mem_region _ _).mp (h ▸ hx)
  | node a i k s b => exact ((node_mem_region _ _ _ _ _ _).mp (h ▸ hx)).1

/-- Every fixed cube restriction of the averaged states has energy
tending to zero. This removes the need to assume invariance of the
finite averages or to take a global weak-star limit in this step. -/
theorem cubeTranslationAverage_local_energy_zero (d M : ℕ)
    (ω : AKLTAlgebraicState d) (hG : IsAlgebraicGroundState d ω) :
    Tendsto (fun n : ℕ => cubeEnergy d M (cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω))
      atTop (𝓝 0) := by
  have he (n : ℕ) :
      cubeEnergy d M (cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω) =
        ∑ e∈internalBonds (cube d M) (8*(d+1)),
          ((cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω).evalLocal
            (pairSupport e.lo.val e.hi.val) (physicalPairOn e.lo.val e.hi.val (2*(d+1)))).re := by
    unfold cubeEnergy physicalCubeHamiltonian
    rw [state_physicalHamiltonian_eq_sum_local,Complex.re_sum]
  have hEach (e : ManySite.Bond (Region (cube d M) (8*(d+1))))
      (he : e∈internalBonds (cube d M) (8*(d+1))) :
      Tendsto (fun n : ℕ => ((cubeTranslationAverage d (n+1) (Nat.succ_pos n) ω).evalLocal
        (pairSupport e.lo.val e.hi.val) (physicalPairOn e.lo.val e.hi.val (2*(d+1)))).re)
        atTop (𝓝 0) := by
    have hAdj := (internalBonds_spec (cube d M) e).mp he
    have hm (x : Region (cube d M) (8*(d+1))) (j : Axis d) :
        0≤anchor x.val j ∧ anchor x.val j+1<((M+1:ℕ):ℤ) := by
      have h := (mem_cube M (anchor x.val)).mp (cubeSite_anchor_mem M x) j
      omega
    exact cubeTranslationAverage_bond_energy_zero ω hG (M+1) e.lo.val e.hi.val hAdj (hm e.lo) (hm e.hi)
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using
    (tendsto_finset_sum (internalBonds (cube d M) (8*(d+1))) hEach)

#print axioms sum_translated_bond_le_cube_energy
#print axioms cubeTranslationAverage_bond_energy_zero
#print axioms cubeTranslationAverage_local_energy_zero

end AKLT.CoarseRegion
