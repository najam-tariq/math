import NT.MathematicalPhysics.Aklt.BondStateEnergy

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra Site ManySite

attribute [local instance] siteDecEq

variable {d : ℕ}

/-- A state invariant under every coarse translation, including
translations which exchange the two lattice colors. -/
def IsTranslationInvariant (d : ℕ) (ω : AKLTAlgebraicState d) : Prop :=
  ∀ w : Base d, ω.pullback (translation w).toEquiv=ω

private theorem invariant_bond_value (ω : AKLTAlgebraicState d)
    (hi : IsTranslationInvariant d ω) (w : Base d) (u v : Site d (8*(d+1))) :
    ω.evalLocal (pairSupport (translate w u) (translate w v))
      (physicalPairOn (translate w u) (translate w v) (2*(d+1))) =
    ω.evalLocal (pairSupport u v) (physicalPairOn u v (2*(d+1))) := by
  let e := (translation (r:=8*(d+1)) w).toEquiv
  have h := AlgebraicState.pullback_evalLocal ω e (pair_relabel e u v)
    (physicalPairOn u v (2*(d+1)))
  rw [relabelMatrix_physicalPairOn] at h
  rw [show ω.pullback e=ω from hi w] at h
  exact h.symm

private theorem translated_site_inside_larger_cube {r : ℕ} (N M : ℕ) (x : Site d r)
    (hx : ∀ j, 0≤anchor x j ∧ anchor x j+1<(M:ℤ))
    (a : ↥(cube d N)) :
    translate a.val x∈region (cube d (N+M)) := by
  apply mem_region_cube_of_anchor_margin
  intro j
  have ha := (mem_cube N a.val).mp a.property j
  have hb := hx j
  rw [anchor_translate,Pi.add_apply]
  omega

/-- All translates of one fixed edge with displacement in the side-N
coarse cube occur as distinct internal edges of a larger cube.
The sum of the anchors proves injectivity even when orientation swaps. -/
theorem translated_bond_countable_in_cube (N M : ℕ)
    (u v : Site d (8*(d+1))) (huv : (lattice d (8*(d+1))).Adj u v)
    (hu : ∀ j, 0≤anchor u j ∧ anchor u j+1<(M:ℤ))
    (hv : ∀ j, 0≤anchor v j ∧ anchor v j+1<(M:ℤ)) :
    ∃ f : ↥(cube d N) ↪ ↥(internalBonds (cube d (N+M)) (8*(d+1))),
      ∀ t, ((f t).val.lo.val=translate t.val u ∧ (f t).val.hi.val=translate t.val v) ∨
        ((f t).val.lo.val=translate t.val v ∧ (f t).val.hi.val=translate t.val u) := by
  let W := Region (cube d (N+M)) (8*(d+1))
  let a (t : ↥(cube d N)) : W := ⟨translate t.val u,translated_site_inside_larger_cube N M u hu t⟩
  let b (t : ↥(cube d N)) : W := ⟨translate t.val v,translated_site_inside_larger_cube N M v hv t⟩
  have hab (t : ↥(cube d N)) : ((lattice d (8*(d+1))).induce
      (region (r:=8*(d+1)) (cube d (N+M)) : Set (Site d (8*(d+1))))).Adj (a t) (b t) :=
    (translate_adj t.val).mpr huv
  let e (t : ↥(cube d N)) : Bond W := orient (a t) (b t) (hab t).ne
  have he (t : ↥(cube d N)) : e t∈internalBonds (cube d (N+M)) (8*(d+1)) := by
    apply (internalBonds_spec _ _).mpr
    unfold e orient
    split
    · exact hab t
    · exact (hab t).symm
  let f (t : ↥(cube d N)) : ↥(internalBonds (cube d (N+M)) (8*(d+1))) :=
    ⟨e t,he t⟩
  have hf (t : ↥(cube d N)) :
      ((f t).val.lo.val=translate t.val u ∧ (f t).val.hi.val=translate t.val v) ∨
        ((f t).val.lo.val=translate t.val v ∧ (f t).val.hi.val=translate t.val u) := by
    unfold f e orient
    split
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  refine ⟨⟨f,?_⟩,hf⟩
  have hsum (t : ↥(cube d N)) :
      anchor (f t).val.lo.val+anchor (f t).val.hi.val =
        (t.val+anchor u)+(t.val+anchor v) := by
    obtain h|h := hf t
    · rw [h.1,h.2,anchor_translate,anchor_translate]
    · rw [h.1,h.2,anchor_translate,anchor_translate,add_comm (t.val+anchor v)]
  intro a' b' he
  apply Subtype.ext
  funext j
  have h := congrFun ((hsum a').symm.trans ((congrArg
    (fun e : ↥(internalBonds (cube d (N+M)) (8*(d+1))) =>
      anchor e.val.lo.val+anchor e.val.hi.val) he).trans (hsum b'))) j
  simp only [Pi.add_apply] at h
  omega

/-- A single fixed edge energy, repeated by translation invariance, is
bounded by the total energy of a cube containing its distinct copies. -/
theorem invariant_bond_le_cube_energy (ω : AKLTAlgebraicState d)
    (hi : IsTranslationInvariant d ω) (u v : Site d (8*(d+1))) (huv : (lattice d (8*(d+1))).Adj u v) :
    ∃ M : ℕ, ∀ N : ℕ,
      ((N:ℝ)^(d+1))*(ω.evalLocal (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re ≤
        cubeEnergy d (N+M) ω := by
  obtain ⟨M,w,p,q,hp,hq,hm⟩ := translated_pair_has_deep_cube u v 0
  let u' := translate w u
  let v' := translate w v
  have hu' : ∀ j, 0≤anchor u' j ∧ anchor u' j+1<(M:ℤ) := by
    intro j
    have h := hm p (Or.inl rfl) j
    rw [hp] at h
    change (0:ℤ)+1 ≤ anchor u' j ∧ anchor u' j+(0:ℤ)+1 < (M:ℤ) at h
    constructor <;> omega
  have hv' : ∀ j, 0≤anchor v' j ∧ anchor v' j+1<(M:ℤ) := by
    intro j
    have h := hm q (Or.inr rfl) j
    rw [hq] at h
    change (0:ℤ)+1 ≤ anchor v' j ∧ anchor v' j+(0:ℤ)+1 < (M:ℤ) at h
    constructor <;> omega
  refine ⟨M,fun N => ?_⟩
  obtain ⟨f,hf⟩ := translated_bond_countable_in_cube N M u' v' ((translate_adj w).mpr huv) hu' hv'
  let E := internalBonds (cube d (N+M)) (8*(d+1))
  let P (e : Bond (Region (cube d (N+M)) (8*(d+1)))) :=
    (ω.evalLocal (pairSupport e.lo.val e.hi.val) (physicalPairOn e.lo.val e.hi.val (2*(d+1)))).re
  let q₀ := (ω.evalLocal (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re
  have hconst (t : ↥(cube d N)) : P (f t).val=q₀ := by
    unfold P q₀
    obtain h|h := hf t
    · rw [h.1,h.2,invariant_bond_value ω hi,show u'=translate w u from rfl,
        show v'=translate w v from rfl,invariant_bond_value ω hi]
    · rw [h.1,h.2,evalLocal_physicalPair_swap,invariant_bond_value ω hi,
        show u'=translate w u from rfl,show v'=translate w v from rfl,invariant_bond_value ω hi]
  have hnon (e : ↥E) : 0≤P e.val :=
    (Complex.nonneg_iff.mp (evalLocal_physicalPair_nonneg (2*(d+1)) ω _ _
      (fun he => e.val.ne (Subtype.ext he)))).1
  have hsum : (∑ t : ↥(cube d N), P (f t).val) ≤ ∑ e : ↥E, P e.val := by
    classical
    let Q : ↥E → ℝ := fun e => P e.val
    change ∑ t, Q (f t) ≤ ∑ e, Q e
    calc
      _ = ∑ e∈univ.map f, Q e := (Finset.sum_map univ f Q).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hnon e)
  have hEnergy : cubeEnergy d (N+M) ω = ∑ e : ↥E, P e.val := by
    unfold cubeEnergy physicalCubeHamiltonian
    rw [state_physicalHamiltonian_eq_sum_local,Complex.re_sum]
    exact (Finset.sum_attach _ _).symm
  rw [hEnergy]
  have hcnt : (∑ t : ↥(cube d N), P (f t).val)=((N:ℝ)^(d+1))*q₀ := by
    simp only [hconst,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,cube_card,Nat.cast_pow]
  rwa [hcnt] at hsum

#print axioms translated_bond_countable_in_cube
#print axioms invariant_bond_le_cube_energy


theorem crossing_count_polynomial (d N : ℕ) :
    Nat.card (Crossing (cube d N) (8*(d+1))) ≤ (2*(d+1))^2 * N^d := by
  have h₁ := crossing_card_le (cube d N) (8*(d+1))
  have h₂ : (boundarySites (cube d N) (8*(d+1))).card ≤ 2*(d+1)*N^d := by
    simpa [boundarySites] using cube_boundary_card_le d N
  calc
    _ ≤ (boundarySites (cube d N) (8*(d+1))).card*(2*(d+1)) := h₁
    _ ≤ (2*(d+1)*N^d)*(2*(d+1)) := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

/-- The local replacement estimate forces every translation-invariant
algebraic ground state to be frustration free. The argument compares
the volume number of translates of a single fixed edge with the
surface bound on the entire cube energy. -/
theorem invariant_ground_frustrationFree (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (hi : IsTranslationInvariant d ω) :
    IsFrustrationFree d ω := by
  intro u v huv
  let z := (ω.evalLocal (pairSupport u v) (physicalPairOn u v (2*(d+1)))).re
  have hbn := evalLocal_physicalPair_nonneg (2*(d+1)) ω u v huv.ne
  have hpos0 : 0≤z := (Complex.nonneg_iff.mp hbn).1
  have him := (Complex.nonneg_iff.mp hbn).2.symm
  apply Complex.ext
  · change z=0
    by_contra hz
    have hpos : 0<z := lt_of_le_of_ne hpos0 (Ne.symm hz)
    obtain ⟨M,hM⟩ := invariant_bond_le_cube_energy ω hi u v huv
    let A : ℝ := (2*((d:ℝ)+1))^2
    let C := A*2^d
    obtain ⟨n,hn⟩ := exists_nat_gt (C/z)
    let N := max M (n+1)
    have hNM : M≤N := le_max_left _ _
    have hNn : n≤N := (Nat.le_succ n).trans (le_max_right _ _)
    have hNp : (0:ℝ)<N := by
      exact_mod_cast (Nat.succ_pos n).trans_le (le_max_right M (n+1))
    have hC : C < (N:ℝ)*z := by
      exact (div_lt_iff₀ hpos).mp (hn.trans_le (by exact_mod_cast hNn))
    have hlow : (N:ℝ)^(d+1)*z≤cubeEnergy d (N+M) ω := hM N
    have hhigh : cubeEnergy d (N+M) ω ≤ A*((N:ℝ)+(M:ℝ))^d := by
      refine (ground_cube_energy_le_crossings d (N+M) ω hG).2.trans ?_
      have hc := crossing_count_polynomial d (N+M)
      unfold A
      exact_mod_cast hc
    have h2 : (N:ℝ)+(M:ℝ) ≤ 2*(N:ℝ) := by
      have hh : (M:ℝ)≤(N:ℝ) := by exact_mod_cast hNM
      linarith
    have hm : A*((N:ℝ)+(M:ℝ))^d ≤ C*(N:ℝ)^d := by
      calc
        _ ≤ A*(2*(N:ℝ))^d := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h2 _) (sq_nonneg _)
        _ = _ := by rw [mul_pow]; unfold C; ring
    have h := hlow.trans (hhigh.trans hm)
    rw [pow_succ,mul_assoc] at h
    have h' : (N:ℝ)^d*((N:ℝ)*z) ≤ (N:ℝ)^d*C := by
      rw [mul_comm ((N:ℝ)^d) C]
      exact h
    exact (not_lt_of_ge ((mul_le_mul_iff_of_pos_left (pow_pos hNp _)).mp h')) hC
  · exact him

theorem invariant_ground_staggered_mean_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (hi : IsTranslationInvariant d ω)
    (x : Site d (8*(d+1))) (a : Fin 3) :
    ω.expect (staggeredCartesian d x a)=0 :=
  frustrationFree_staggered_mean_zero_complex d ω (invariant_ground_frustrationFree d ω hG hi) x a

theorem invariant_ground_staggered_product_norm_decay (d n : ℕ) (ω : AKLTAlgebraicState d)
    (hG : IsAlgebraicGroundState d ω) (hi : IsTranslationInvariant d ω)
    (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hdist : hubStepLength (8*(d+1))*(2+(d+1)*n) < (lattice d (8*(d+1))).dist x y) :
    ‖ω.expect (observableMul (staggeredCartesian d x a) (staggeredCartesian d y b))‖ ≤
      (spinScale (2*(d+1)))^2 * (8*(1/2:ℝ)^n) :=
  frustrationFree_staggered_product_norm_decay d n ω
    (invariant_ground_frustrationFree d ω hG hi) x y a b hdist

#print axioms invariant_ground_frustrationFree
#print axioms invariant_ground_staggered_mean_zero
#print axioms invariant_ground_staggered_product_norm_decay

end AKLT.CoarseRegion
