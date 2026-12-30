module
public import Bridge.LayerIndex

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open CFSG.LieType.Steinberg.Adjoint
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {τ : Tag}

def FormulaSize (x y : Vec τ) (m : ℤ) : Prop :=
  ∃ C, (rootOperatorFamily τ).CommFormula x y C ∧ |C (1,1)| = m

theorem FormulaSize.reflect {x y : Vec τ} {m : ℤ} (h : FormulaSize (τ:=τ) x y m)
    (i : Fin τ.rank) : FormulaSize (τ:=τ) (simple τ i • x) (simple τ i • y) m := by
  obtain ⟨C,hC,hm⟩ := h
  exact ⟨_,hC.simple_smul i,by
    simp only [abs_mul,abs_pow,RootOperatorFamily.abs_signVec,one_pow,one_mul,hm]⟩

theorem FormulaSize.transport {x y : Vec τ} {m : ℤ} (h : FormulaSize (τ:=τ) x y m)
    (w : WeylGroup τ) : FormulaSize (τ:=τ) (w • x) (w • y) m := by
  induction w using (coxeterSystem τ).simple_induction_left with
  | one => simpa using h
  | mul_simple_left w i ih => rw [mul_smul,mul_smul]; exact ih.reflect i

@[expose] def sizeTest (T : Tag) (n : ℤ) : Prop :=
  ∀ r ∈ repsOf T, (r.2.2.map fun f => (f.1,f.2.1)) = [(1,1)] →
    |factorConst r.2.2 (1,1)| = if isRootB T (entry T r.1 - entry T r.2.1) then n else 1

instance (T : Tag) (n : ℤ) : Decidable (sizeTest T n) := by unfold sizeTest; infer_instance

theorem g2_test : sizeTest .G2 3 := by decide +kernel
theorem f4_test : sizeTest .F4 2 := by decide +kernel

#print axioms FormulaSize.transport
#print axioms g2_test
#print axioms f4_test

variable {d : ℕ} (w : Frame τ d) (i : Fin d)

theorem Frame.abs_eq {m : ℤ} (h : FormulaSize (τ:=τ) (w.v i) (w.u i) m) :
    |w.factor i| = m := by
  obtain ⟨C,hC,hm⟩ := h
  have hknown := pinnedX_commFormula_of_commFormula (w.hv i) (w.hu i) hC ℤ 1 1
  have hactual := (commConst_spec (w.hv i) (w.hu i) (Ne.symm (w.neq i i))
    (w.not_opposite i)).2 ℤ 1 1
  have he := hactual.symm.trans hknown
  rw [w.single] at he
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    one_smul,mul_one,one_pow, pow_one,w.complement,Int.cast_id] at he
  have hx := pinnedX_injective τ ℤ w.z he
  change |commConst τ (w.v i) (w.u i) (1,1)| = _
  rw [hx,abs_mul,abs_mul,abs_mul,abs_pinnedFamilySign,abs_pinnedFamilySign,
    abs_pinnedFamilySign,one_mul,one_mul,one_mul,hm]

theorem Frame.magnitude {m : ℤ} (test : sizeTest τ m) :
    |w.factor i| = if isRootB τ (w.v i - w.u i) then m else 1 := by
  obtain ⟨r,hr,g,hg,hg'⟩ := exists_smul_rep (w.hv i) (w.hu i)
    (Ne.symm (w.neq i i)) (w.not_opposite i)
  have hp := w.single i
  rw [← hg,← hg',commPairs_smul,← (repShape_spec hr).2.2.1] at hp
  have hb : isRootB τ (w.v i - w.u i) =
      isRootB τ (entry τ r.1 - entry τ r.2.1) := by
    rw [Bool.eq_iff_iff,isRootB_iff,isRootB_iff,← hg,← hg',← smul_sub,isRoot_smul_iff]
  apply w.abs_eq
  rw [hb,←hg,←hg']
  apply FormulaSize.transport _ g
  exact ⟨_,commFormula_rep hr,test _ hr hp⟩

theorem Frame.good {m : ℤ} (test : sizeTest τ m) {K : Type} [Field K] (h : (m:K) ≠ 0) :
    (w.factor i : K) ≠ 0 := by
  have he := w.magnitude i test
  split at he
  · generalize w.factor i = u at *
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at he
      exact he.symm ▸ h
    · rw [abs_of_nonpos h0] at he
      rw [←he,Int.cast_neg] at h
      exact neg_ne_zero.mp h
  · rcases (_root_.abs_eq (by decide : (0:ℤ) ≤ 1)).mp he with ht|ht <;> simp [ht]

#print axioms Frame.abs_eq
#print axioms Frame.magnitude
#print axioms Frame.good


theorem Frame.long_factor {m : ℤ} (test : sizeTest τ m)
    (he : isRootB τ (w.v i - w.u i) = false)
    {K : Type} [Field K] : (w.factor i : K) ≠ 0 := by
  have h := w.magnitude i test
  rw [he] at h
  have h1 : |w.factor i| = 1 := h
  rcases (_root_.abs_eq (by decide : (0:ℤ) ≤ 1)).mp h1 with h'|h' <;> simp [h']

include w in
theorem Frame.with_factors {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {q : ℕ}
    (hex : CFSG.Blueprint.UntwistedChevalleyModel S τ q)
    (hf : ∀ (K : Type) [Field K] [Finite K], Nat.card K = q → ∀ i, (w.factor i : K) ≠ 0)
    (H : Subgroup S) (hne : H ≠ ⊤) : q^(d+1) ≤ H.index := by
  obtain ⟨F,_,_,hF,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ hex
  rw [← hF]
  exact w.index e (hf F hF) H hne

#print axioms Frame.with_factors

end HS.Classified.Layers
