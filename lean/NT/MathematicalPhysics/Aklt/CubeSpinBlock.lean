import NT.MathematicalPhysics.Aklt.FiniteBlockSquare

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology

namespace AKLT.CoarseRegion

open Site FiniteTensor LocalAlgebra

attribute [local instance] siteDecEq

/-- The actual signed spin insertion at one specified site in a host cube. -/
noncomputable def cubeSignedSpin (d M : ℕ)
    (p : PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3) : PhysicalLocal d (CubeSites d M) :=
  let v := regionIndex (cube d M) (8*(d+1)) p
  (staggeredSign v.val:ℂ) • occupationCartesianOperator (cartesianAt v a)

noncomputable def cubeSpinBlock (d M B : ℕ)
    (p : Fin B → PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3) :
    PhysicalLocal d (CubeSites d M) :=
  ((B:ℂ)⁻¹) • ∑ i, cubeSignedSpin d M (p i) a

noncomputable def cubePairDecayAllowance (d n m : ℕ) : ℝ :=
  (spinScale (2*(d+1)))^2 * (8*(1/2:ℝ)^n+(2*(1/2:ℝ)^m)^2)

theorem cubePairDecayAllowance_nonneg (d n m : ℕ) : 0 ≤ cubePairDecayAllowance d n m := by
  unfold cubePairDecayAllowance
  positivity

theorem cubeSignedSpin_sq_bound (d M : ℕ) (σ : CubeMatrixState d M)
    (p : PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3) :
    |(σ.eval (cubeSignedSpin d M p a * cubeSignedSpin d M p a)).re| ≤ spinSquareBound (2*(d+1)) := by
  let v := regionIndex (cube d M) (8*(d+1)) p
  let A : PhysicalLocal d (CubeSites d M) := occupationCartesianOperator (cartesianAt v a)
  let s := staggeredSign v.val
  have hS : (s:ℂ)*(s:ℂ)=1 := by
    unfold s staggeredSign
    split <;> norm_num
  change |(σ.eval ((s:ℂ) • A * (s:ℂ) • A)).re| ≤ _
  rw [smul_mul_smul,hS,one_smul]
  exact finite_cartesian_square_bound (CubeSites d M) (2*(d+1)) v a σ

theorem cubeSignedSpin_pair_bound (d M n m : ℕ) (hnm : n ≤ m)
    (σ : CubeMatrixState d M) (h0 : (σ.eval (physicalCubeHamiltonian d M)).re=0)
    (p q : PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ s : PhysicalProbe (cube d M) (8*(d+1)), (s=p ∨ s=q) → ∀ j : Axis d,
      (m:ℤ)+1 ≤ anchor (regionIndex (cube d M) (8*(d+1)) s).val j ∧
      anchor (regionIndex (cube d M) (8*(d+1)) s).val j+(m:ℤ)+1 < (M:ℤ))
    (hdist : hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (lattice d (8*(d+1))).dist (regionIndex (cube d M) (8*(d+1)) p).val
        (regionIndex (cube d M) (8*(d+1)) q).val) :
    |(σ.eval (cubeSignedSpin d M p a * cubeSignedSpin d M q a)).re| ≤ cubePairDecayAllowance d n m := by
  let v := regionIndex (cube d M) (8*(d+1)) p
  let w := regionIndex (cube d M) (8*(d+1)) q
  have hne : v≠w := by
    intro he
    change hubStepLength (8*(d+1))*(2+(d+1)*n)<(lattice d (8*(d+1))).dist v.val w.val at hdist
    rw [he,SimpleGraph.dist_self] at hdist
    omega
  change |(σ.eval (((staggeredSign v.val:ℂ) • occupationCartesianOperator (cartesianAt v a)) *
      ((staggeredSign w.val:ℂ) • occupationCartesianOperator (cartesianAt w a)))).re| ≤ _
  rw [smul_mul_smul,cartesianAt_mul_cartesianAt_eq_pair _ v w hne,map_smul,smul_eq_mul,
    ←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    abs_mul,abs_mul,abs_staggeredSign,abs_staggeredSign,one_mul,one_mul]
  exact finiteCubeState_pair_bound d M n m hnm σ h0 p q a a hbox hdist

/-- A separated block has small square in every zero-energy state on the
host cube. The only near pairs are the B diagonal terms. -/
theorem zeroEnergy_cubeSpinBlock_square_le (d M B n m : ℕ) (hB : 0<B) (hnm : n ≤ m)
    (σ : CubeMatrixState d M) (h0 : (σ.eval (physicalCubeHamiltonian d M)).re=0)
    (p : Fin B → PhysicalProbe (cube d M) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ i j, (m:ℤ)+1 ≤ anchor (regionIndex (cube d M) (8*(d+1)) (p i)).val j ∧
      anchor (regionIndex (cube d M) (8*(d+1)) (p i)).val j+(m:ℤ)+1 < (M:ℤ))
    (hdist : ∀ i j, i≠j → hubStepLength (8*(d+1)) * (2+(d+1)*n) <
      (lattice d (8*(d+1))).dist (regionIndex (cube d M) (8*(d+1)) (p i)).val
        (regionIndex (cube d M) (8*(d+1)) (p j)).val) :
    (σ.eval (cubeSpinBlock d M B p a * cubeSpinBlock d M B p a)).re ≤
      spinSquareBound (2*(d+1))/(B:ℝ)+cubePairDecayAllowance d n m := by
  let A (i : Fin B) := cubeSignedSpin d M (p i) a
  have hc : 0<Fintype.card (Fin B) := by simpa using hB
  have hdiag (i : Fin B) : (σ.eval (A i*A i)).re ≤ spinSquareBound (2*(d+1)) :=
    (le_abs_self _).trans (cubeSignedSpin_sq_bound d M σ (p i) a)
  have hoff (i j : Fin B) (hne : i≠j) : (σ.eval (A i*A j)).re ≤ cubePairDecayAllowance d n m := by
    apply (le_abs_self _).trans
    refine cubeSignedSpin_pair_bound d M n m hnm σ h0 (p i) (p j) a (fun s hs k => ?_) (hdist i j hne)
    rcases hs with rfl|rfl
    · exact hbox i k
    · exact hbox j k
  simpa only [Fintype.card_fin] using average_matrix_square_bound σ A
    (spinSquareBound (2*(d+1))) (cubePairDecayAllowance d n m) hc
    (spinSquareBound_nonneg _) (cubePairDecayAllowance_nonneg _ _ _) hdiag hoff

/-- For any tolerance and cell type, one can choose a fixed finite
block of nonnegative translates of that type, whose empirical
translation-averaged squared expectation is eventually small.
The test is a genuine square in a fixed physical local matrix algebra. -/
theorem averaged_separated_cubeSpinBlock_square_small (d : ℕ)
    (ω : AKLTAlgebraicState d) (hG : IsAlgebraicGroundState d ω)
    (c : Cell d (8*(d+1))) (a : Fin 3) (ε : ℝ) (hε : 0<ε) :
    ∃ (M B margin gap : ℕ) (p : Fin B → PhysicalProbe (cube d M) (8*(d+1))),
      0<B ∧
      (∀ i, (regionIndex (cube d M) (8*(d+1)) (p i)).val=
        cellSite c (separatedOffset d margin gap i.val)) ∧
      ∀ᶠ k : ℕ in atTop, ((cubeTranslationAverage d (k+1) (Nat.succ_pos k) ω).evalLocal
        (CubeSites d M) (cubeSpinBlock d M B p a * cubeSpinBlock d M B p a)).re ≤ ε := by
  let D := spinSquareBound (2*(d+1))
  have hd : Tendsto (fun B : ℕ => D/(B:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat D
  have hd' : ∀ᶠ B : ℕ in atTop, D/(B:ℝ)<ε/3 := (tendsto_order.mp hd).2 _ (by linarith)
  obtain ⟨B,hB⟩ := (eventually_atTop.mp hd')
  let B' := B+1
  have hB' : D/(B':ℝ)<ε/3 := hB B' (by omega)
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh : Tendsto (fun n : ℕ => cubePairDecayAllowance d n n) atTop (𝓝 0) := by
    have h := ((hpow.const_mul (8:ℝ)).add ((hpow.const_mul (2:ℝ)).pow 2)).const_mul
      ((spinScale (2*(d+1)))^2)
    simpa [cubePairDecayAllowance] using h
  have hh' : ∀ᶠ n : ℕ in atTop, cubePairDecayAllowance d n n<ε/3 := (tendsto_order.mp hh).2 _ (by linarith)
  obtain ⟨n,hn⟩ := hh'.exists
  let r := 8*(d+1)
  let gap := hubStepLength r * (2+(d+1)*n)+1
  obtain ⟨M,p,hp,hbox⟩ := separated_cellSite_host_cube d r n gap B' c
  refine ⟨M,B',n,gap,p,Nat.succ_pos B,hp,?_⟩
  let L := D/(B':ℝ)+cubePairDecayAllowance d n n
  have hdist (i j : Fin B') (hne : i≠j) :
      hubStepLength r * (2+(d+1)*n) <
      (lattice d r).dist (regionIndex (cube d M) r (p i)).val (regionIndex (cube d M) r (p j)).val := by
    rw [hp i,hp j]
    exact (Nat.lt_succ_self _).trans_le
      (separated_cellSite_distance c n gap (fun he => hne (Fin.ext he)))
  have hb (σ : CubeMatrixState d M) (h0 : (σ.eval (physicalCubeHamiltonian d M)).re=0) :
      (σ.eval (cubeSpinBlock d M B' p a * cubeSpinBlock d M B' p a)).re ≤ L :=
    zeroEnergy_cubeSpinBlock_square_le d M B' n n (Nat.succ_pos B) le_rfl σ h0 p a hbox hdist
  have hlim := averagedCube_eventually_eval_le d M ω hG _ L (ε/3) (by linarith) hb
  exact hlim.mono (fun k hk => hk.trans (by unfold L; linarith))

#print axioms zeroEnergy_cubeSpinBlock_square_le
#print axioms averaged_separated_cubeSpinBlock_square_small

end AKLT.CoarseRegion
