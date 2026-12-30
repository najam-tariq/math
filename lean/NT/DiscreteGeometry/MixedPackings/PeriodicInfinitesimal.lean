import NT.DiscreteGeometry.MixedPackings.PeriodicKernel

open Set Finset

namespace TSStack
noncomputable section

theorem basisCoordinates_of_vectorEq {w x : Z3} (hw : D3 w) (h : basisVector x=w) :
    basisCoordinates w hw=x := by
  change siteBasisEquiv.symm (⟨w,hw⟩ : Site)=x
  rw [← siteBasisEquiv.symm_apply_apply x]
  exact congrArg siteBasisEquiv.symm (Subtype.ext h.symm)

theorem basisCoordinates_zero : basisCoordinates 0 D3_zero=0 :=
  basisCoordinates_of_vectorEq D3_zero (by funext i; fin_cases i <;> decide)

namespace Gap

/-- The step changes of either gap generate all three lattice-basis
directions. For O the last one is a difference of two steps. -/
theorem steps_generate (g : Gap) (L : AddSubgroup Z3)
    (hL : ∀ w (hw : w∈g.steps), basisCoordinates w (g.steps_D3 hw) ∈ L) :
    ∀ j : Fin 3, e j∈L := by
  let w₀ : Z3 := ![-1,-1,0]
  let w₁ : Z3 := ![-1,0,-1]
  have hm₀ : w₀∈g.steps := by cases g <;> decide
  have hm₁ : w₁∈g.steps := by cases g <;> decide
  have hc₀ : basisCoordinates w₀ (g.steps_D3 hm₀)= -e 0 :=
    basisCoordinates_of_vectorEq _ (by funext i; fin_cases i <;> decide)
  have hc₁ : basisCoordinates w₁ (g.steps_D3 hm₁)= -e 1 :=
    basisCoordinates_of_vectorEq _ (by funext i; fin_cases i <;> decide)
  have h₀ : -e 0∈L := hc₀ ▸ hL w₀ hm₀
  have h₁ : -e 1∈L := hc₁ ▸ hL w₁ hm₁
  have h₂ : e 2∈L := by
    cases g with
    | ortho =>
      let w₂ : Z3 := ![-1,1,0]
      have hm₂ : w₂∈Gap.ortho.steps := by decide
      have hc : basisCoordinates w₂ (Gap.ortho.steps_D3 hm₂) - (-e 1)=e 2 := by
        apply basisVector_injective
        rw [← hc₁,← basisCoordinates_sub]
        have he : w₂-w₁=basisVector (e 2) := by funext i; fin_cases i <;> decide
        exact (congrArg Subtype.val
          (siteBasisEquiv.apply_symm_apply ⟨w₂-w₁,D3_sub (Gap.ortho.steps_D3 hm₂)
            (Gap.ortho.steps_D3 hm₁)⟩)).trans he
      exact hc ▸ L.sub_mem (hL w₂ hm₂) h₁
    | tetra =>
      let w₂ : Z3 := ![0,-1,-1]
      have hm₂ : w₂∈Gap.tetra.steps := by decide
      have hc₂ : basisCoordinates w₂ (Gap.tetra.steps_D3 hm₂)= -e 2 :=
        basisCoordinates_of_vectorEq _ (by funext i; fin_cases i <;> decide)
      have hh : -e 2∈L := hc₂ ▸ hL w₂ hm₂
      simpa only [neg_neg] using L.neg_mem hh
  intro i
  fin_cases i
  · simpa only [neg_neg] using L.neg_mem h₀
  · simpa only [neg_neg] using L.neg_mem h₁
  · exact h₂

end Gap

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

theorem upward_vertical_velocity {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v)
    (i : K) (x : G) (z : (P.gap i).Step) :
    (v (P.next i) (P.upwardTarget i x z)).2=(v i x).2 := by
  have ht := P.firstOrder_trace_zero hf
  have hc := P.periodic_cross_skew hf
  have hz := (P.firstOrder_all_gains_zero hf).2 i x z
  have h1 := P.horizontal_periodic_constant hf i x
  have h2 := P.horizontal_periodic_constant hf (P.next i) (P.upwardTarget i x z)
  have hg : 0 < (P.gap i).height := zero_lt_one.trans_le (P.gap i).height_bounds.1
  have hh : (v (P.next i) (P.upwardTarget i x z)).1=(v i x).1 := h2.trans ((hc.2 i).trans h1.symm)
  let w := (P.gap i).horizontalOffset ((P.gap i).stepAt z)
  let h := (P.gap i).height
  change A.edgeForm w h + (dot3 w ((v (P.next i) (P.upwardTarget i x z)).1-(v i x).1) +
    h*((v (P.next i) (P.upwardTarget i x z)).2-(v i x).2))=0 at hz
  simp only [Strain.edgeForm,quad3_eq_zero_of_skew ht.2.2,hc.1,ht.2.1,hh,sub_self,
    dot3_zero_right,mul_zero,zero_add,add_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg.ne')

theorem layer_vertical_eq {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v)
    (i : K) : ∀ x, (v i x).2=(v i 0).2 := by
  let f (x : G) := (v i x).2
  let L : AddSubgroup Z3 := {
    carrier := {w | ∀ x, f (x+P.proj w)=f x}
    zero_mem' := by intro x; rw [map_zero,add_zero]
    add_mem' := by
      intro w z hw hz x
      change f (x+P.proj (w+z))=f x
      rw [map_add,← add_assoc,show f ((x+P.proj w)+P.proj z)=f (x+P.proj w) from hz _,hw x]
    neg_mem' := by
      intro w hw x
      have hx := hw (x-P.proj w)
      rw [sub_add_cancel] at hx
      rw [map_neg,← sub_eq_add_neg]
      exact hx.symm }
  have hL (w : Z3) (hw : w∈(P.gap i).steps) :
      basisCoordinates w ((P.gap i).steps_D3 hw)∈L := by
    obtain ⟨z,hz⟩ := (P.gap i).stepAt_surj hw
    obtain ⟨o,ho⟩ := (P.gap i).stepAt_surj (Stacking.zero_mem_steps (P.gap i))
    intro x
    have h₁ := P.upward_vertical_velocity hf i x z
    have h₂ := P.upward_vertical_velocity hf i (x+P.proj (basisCoordinates w ((P.gap i).steps_D3 hw))) o
    have e₁ : P.upwardTarget i x z=x+P.proj (basisCoordinates w ((P.gap i).steps_D3 hw))+P.twist i := by
      unfold upwardTarget
      have hEq : (⟨(P.gap i).stepAt z,(P.gap i).steps_D3 ((P.gap i).stepAt_mem z)⟩:Site) =
          ⟨w,(P.gap i).steps_D3 hw⟩ := Subtype.ext hz
      have hh := congrArg siteBasisEquiv.symm hEq
      change basisCoordinates ((P.gap i).stepAt z) _ = basisCoordinates w _ at hh
      rw [hh,add_assoc]
    have e₂ (y : G) : P.upwardTarget i y o=y+P.twist i := by
      unfold upwardTarget
      have hEq : (⟨(P.gap i).stepAt o,(P.gap i).steps_D3 ((P.gap i).stepAt_mem o)⟩:Site) =
          ⟨0,D3_zero⟩ := Subtype.ext ho
      have hh := congrArg siteBasisEquiv.symm hEq
      change basisCoordinates ((P.gap i).stepAt o) _ = basisCoordinates 0 D3_zero at hh
      rw [hh,basisCoordinates_zero,map_zero,zero_add]
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h₂.symm.trans h₁
  have hgen := (P.gap i).steps_generate L hL
  intro x
  obtain ⟨z,hz⟩ := P.onto x
  have hZ : z∈L := by
    rw [basis_e_sum z]
    exact L.add_mem (L.add_mem (L.zsmul_mem (hgen 0) _) (L.zsmul_mem (hgen 1) _))
      (L.zsmul_mem (hgen 2) _)
  have h := hZ 0
  change (v i (0+P.proj z)).2=(v i 0).2 at h
  rwa [zero_add,hz] at h

theorem full_vertical_eq {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v)
    (i : K) (x : G) (j : K) (y : G) :
    (v i x).2=(v j y).2 := by
  have hr (i : K) : (v (P.next i) 0).2=(v i 0).2 := by
    obtain ⟨o,ho⟩ := (P.gap i).stepAt_surj (Stacking.zero_mem_steps (P.gap i))
    exact (P.layer_vertical_eq hf (P.next i) _).symm.trans (P.upward_vertical_velocity hf i 0 o)
  obtain ⟨n,hn⟩ := P.cyclic i j
  have hIter (k : ℕ) : (v ((P.next^[k]) i) 0).2=(v i 0).2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',hr,ih]
  have hh := hIter n
  rw [hn] at hh
  exact (P.layer_vertical_eq hf i x).trans (hh.symm.trans (P.layer_vertical_eq hf j y).symm)

theorem full_horizontal_eq {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v)
    (i : K) (x : G) (j : K) (y : G) :
    (v i x).1=(v j y).1 := by
  have h := (P.periodic_cross_skew hf).2
  obtain ⟨n,hn⟩ := P.cyclic i j
  have hIter (k : ℕ) : horizontalRepresentative v ((P.next^[k]) i)=horizontalRepresentative v i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',h,ih]
  have hh := hIter n
  rw [hn] at hh
  exact (P.horizontal_periodic_constant hf i x).trans
    (hh.symm.trans (P.horizontal_periodic_constant hf j y).symm)

/-- The full infinitesimal periodic jamming certificate. On any cyclic
gap cell and any finite-index horizontal quotient, with arbitrary
registry twist, the only volume-nonincreasing feasible velocity is a
skew affine velocity plus a common translation. -/
theorem periodic_infinitesimal_rigid {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v) :
    (∀ i j, A.hh i j+A.hh j i=0) ∧ A.hv+A.vh=0 ∧ A.vv=0 ∧
      ∃ b : Point, ∀ i x, v i x=b := by
  have ht := P.firstOrder_trace_zero hf
  let i := Classical.choice (inferInstance : Nonempty K)
  refine ⟨ht.2.2,(P.periodic_cross_skew hf).1,ht.2.1,v i 0,fun j x => ?_⟩
  exact Prod.ext (P.full_horizontal_eq hf j x i 0) (P.full_vertical_eq hf j x i 0)

#print axioms periodic_infinitesimal_rigid

end PeriodicCell
end
end TSStack
