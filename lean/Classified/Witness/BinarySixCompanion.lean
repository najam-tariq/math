module

public import Witness.BinarySixCompanionData
public import Witness.BinarySixSingerCore
public import Witness.ProjectiveCyclicOrbitBasis

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinarySixSinger

open BinarySinger

private theorem matrix_col (g : BinarySL 6) (j : Fin 6) : g.val.col j = L g (e j) := by
  change g.val.col j = g.val.mulVec (Pi.single j 1)
  rw [Matrix.mulVec_single_one]

private theorem compose_normalized (g t : BinarySL 6) (x : V) :
    L t (L (t⁻¹*g*t) x)=L g (L t x) := by
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]
  simp [mul_assoc]

private theorem last_coordinate (S : Module.End K V) (z : V)
    (h0 : ∀ i : Fin 5, S (e i.castSucc)=0) (h1 : S (e 5)=z) (v : V) :
    S v=v 5 • z := by
  let b₀ := Pi.basisFun K (Fin 6)
  let Z : Module.End K V := (LinearMap.proj (5:Fin 6)).smulRight z
  have h : S=Z := by
    apply b₀.ext
    intro j
    have hb : b₀ j=e j := by simp [b₀,e,Pi.basisFun_apply]
    rw [hb]
    change S (e j)=e j 5 • z
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change S (e 5)=e 5 5 • z
      rw [h1]
      simp [e]
    · rw [h0]
      have he : (i.castSucc : Fin 6) ≠ 5 := Fin.castSucc_ne_last i
      simp [e,Ne.symm he]
  exact congrArg (fun f : Module.End K V => f v) h

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
private theorem adapted_basis (g : BinarySL 6) (hg : orderOf g=31) :
    ∃ (b : Module.Basis (Fin 5) K (core g)) (z : fixed g) (t : BinarySL 6),
      z.val≠0 ∧ (∀ i : Fin 5, L t (e i.castSucc)=(b i).val) ∧
      L t (e 5)=z.val ∧
      (∀ i : Fin 4, L g (b i.castSucc).val=(b i.succ).val) := by
  have hc : Nat.card (core g)=32 := by
    rw [Module.natCard_eq_pow_finrank (K:=K) (V:=core g),Nat.card_zmod,core_finrank g hg]
    decide
  have hf : Nat.card (fixed g)=2 := by
    rw [Module.natCard_eq_pow_finrank (K:=K) (V:=fixed g),Nat.card_zmod,fixed_finrank g hg,pow_one]
  letI : Nontrivial (core g) := Finite.one_lt_card_iff_nontrivial.mp ((by decide : (1:ℕ)<32).trans_eq hc.symm)
  letI : Nontrivial (fixed g) := Finite.one_lt_card_iff_nontrivial.mp ((by decide : (1:ℕ)<2).trans_eq hf.symm)
  obtain ⟨x,hx⟩ := exists_ne (0 : core g)
  obtain ⟨z,hz⟩ := exists_ne (0 : fixed g)
  have hz' : z.val≠0 := fun h => hz (Subtype.ext h)
  have hfix := (fixed_mem g z.val).mp z.property
  obtain ⟨b,hb⟩ := basis_of_cyclic_orbit (coreMap g hg) x
    (fun y hy => core_power_orbit g hg x y hx hy) 5 (core_finrank g hg)
  let family : Fin 6 → V := Fin.snoc (α:=fun _ => V) (fun i : Fin 5 => (b i).val) z.val
  have hli : LinearIndependent K family := by
    apply linearIndependent_finSnoc.mpr
    refine ⟨b.linearIndependent.map' (core g).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective),?_⟩
    intro h
    have hs : Submodule.span K (Set.range (fun i : Fin 5 => (b i).val)) ≤ core g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (b i).property
    exact hz' (fixed_vector_uniqueness_in_ker (L g) hfix (hs h))
  have hspan : Submodule.span K (Set.range family)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli,Fintype.card_fin]
    simp [V]
  let b₁ := Module.Basis.mk hli hspan.ge
  let b₀ := Pi.basisFun K (Fin 6)
  let M : Mat := b₀.toMatrix b₁
  have hdet : IsUnit M.det := by
    change IsUnit (b₀.toMatrix b₁).det
    rw [← Module.Basis.det_apply]
    exact b₀.isUnit_det b₁
  let t : BinarySL 6 := ⟨M,(by decide : ∀ a : K, a≠0 → a=1) _ hdet.ne_zero⟩
  have ht (i : Fin 6) : L t (e i)=family i := by
    change M.mulVec (Pi.single i (1:K))=_
    rw [Matrix.mulVec_single_one]
    ext r
    simp [M,b₀,b₁,Module.Basis.toMatrix_apply,Matrix.col]
  have htCore (i : Fin 5) : L t (e i.castSucc)=(b i).val := by
    simp [ht,family]
  have ht5 : L t (e 5)=z.val := by
    rw [ht]
    change family (Fin.last 5)=z.val
    exact Fin.snoc_last _ _
  have hstep (i : Fin 4) : L g (b i.castSucc).val=(b i.succ).val := by
    rw [hb i.castSucc,hb i.succ,core_pow_val,core_pow_val,← Module.End.mul_apply,← pow_succ']
    rfl
  exact ⟨b,z,t,hz',htCore,ht5,hstep⟩

private theorem snoc_zero_eq (v : V) (h : v 5=0) :
    Fin.snoc (α:=fun _=>K) (Fin.init v) 0 = v := by
  have h' : v (Fin.last 5)=0 := h
  exact (congrArg (fun z : K => Fin.snoc (α:=fun _=>K) (Fin.init v) z) h'.symm).trans
    (Fin.snoc_init_self v)

private theorem matrix_eq_block (C : BinarySL 6) (a : Fin 5 → K)
    (hshift : ∀ i : Fin 4, L C (e i.castSucc.castSucc)=e i.succ.castSucc)
    (hfixed : L C (e 5)=e 5)
    (hcol : Fin.snoc (α:=fun _=>K) a 0=L C (e 4)) :
    C.val=blockMat a := by
  ext r j
  change C.val.col j r=_
  rw [matrix_col]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change L C (e 5) r = columns a (Fin.last 5) r
    rw [hfixed]
    simp only [columns,Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · change L C (e 4) r = columns a (Fin.last 4).castSucc r
      simp only [columns,Fin.snoc_castSucc,Fin.snoc_last,hcol]
    · change L C (e k.castSucc.castSucc) r=columns a k.castSucc.castSucc r
      simp only [columns,Fin.snoc_castSucc,hshift]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
/-- Every order-31 first image is normalized by a determinant-one basis:
five cyclic vectors in the invariant complement, then a fixed vector. -/
theorem block_companion_of_order (g : BinarySL 6) (hg : orderOf g=31) :
    ∃ (a : Fin 4 → K) (t : BinarySL 6), t⁻¹*g*t = blockCompanion a := by
  obtain ⟨b,z,t,hz',htCore,ht5,hstep⟩ := adapted_basis g hg
  have hfix := (fixed_mem g z.val).mp z.property
  let C := t⁻¹*g*t
  have hshift (i : Fin 4) : L C (e i.castSucc.castSucc)=e i.succ.castSucc := by
    apply (SpecialLinearGroup.toLin' t).injective
    change L t (L C (e i.castSucc.castSucc))=L t (e i.succ.castSucc)
    rw [compose_normalized,htCore,htCore,hstep]
  have hfixed : L C (e 5)=e 5 := by
    apply (SpecialLinearGroup.toLin' t).injective
    change L t (L C (e 5))=L t (e 5)
    rw [compose_normalized,ht5,hfix]
  let S := (average (L g)).comp (L t)
  have hz0 (i : Fin 5) : S (e i.castSucc)=0 := by
    change average (L g) (L t (e i.castSucc))=0
    rw [htCore]
    exact (b i).property
  have hz1 : S (e 5)=z.val := by
    change average (L g) (L t (e 5))=z.val
    rw [ht5]
    exact average_fixed _ _ hfix
  have havg (v : V) : average (L g) (L t v)=v 5 • z.val :=
    last_coordinate S z.val hz0 hz1 v
  have hlast : (L C (e 4)) 5=0 := by
    by_contra hn
    have h1 := (by decide : ∀ q : K, q≠0 → q=1) _ hn
    have h := havg (L C (e 4))
    rw [compose_normalized,h1,one_smul] at h
    have ht4 : L t (e 4) ∈ core g := by
      change L t (e ((4:Fin 5).castSucc)) ∈ core g
      rw [htCore]
      exact (b 4).property
    have hmem := average_ker_invariant (L g) (pow_from_order g hg) ht4
    change average (L g) (L g (L t (e 4)))=0 at hmem
    exact hz' (h.symm.trans hmem)
  let a : Fin 5 → K := fun i => L C (e 4) i.castSucc
  have hcol : Fin.snoc (α:=fun _=>K) a 0 = L C (e 4) :=
    snoc_zero_eq _ hlast
  have hC := matrix_eq_block C a hshift hfixed hcol
  have ha : a 0=1 := (block_det a).symm.trans ((congrArg Matrix.det hC).symm.trans C.prop)
  refine ⟨Fin.tail a,t,Subtype.ext ?_⟩
  change C.val=blockMat (Fin.cons 1 (Fin.tail a))
  have htail : Fin.cons (1:K) (Fin.tail a)=a :=
    (congrArg (fun x : K => Fin.cons x (Fin.tail a)) ha.symm).trans (Fin.cons_self_tail a)
  rw [htail,hC]

#print axioms block_companion_of_order
end HS.AlmostSimple.BinarySixSinger
