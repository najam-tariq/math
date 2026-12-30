import NT.NetworkScience.DeletionOrdering.NewmanFixedDesigns

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace Pairing

lemma giantIndicator_nonneg {n : ℕ} (ε : ℝ) (G : SimpleGraph (Vertex n)) :
    0≤giantIndicator ε G := by
  unfold giantIndicator
  split_ifs <;> norm_num

lemma noGiantIndicator_nonneg {n : ℕ} (ε : ℝ) (G : SimpleGraph (Vertex n)) :
    0≤noGiantIndicator ε G := by
  unfold noGiantIndicator
  split_ifs <;> norm_num

theorem weighted_fixed_subcritical (plus : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => (negativeDesign plus n).test plus (giantIndicator ε)) atTop (𝓝 0) := by
  have h := (weighted_subcritical_graph_law plus ε hε).const_mul (512:ℝ)
  rw [mul_zero] at h
  exact squeeze_zero
    (fun n => (negativeDesign plus n).test_nonneg plus _ (giantIndicator_nonneg ε))
    (fun n => (negativeDesign plus n).test_le plus _ (giantIndicator_nonneg ε)
      (Or.inl (giantIndicator_mono ε))) h

theorem weighted_fixed_supercritical (plus : Bool) :
    ∃ ε>0, Tendsto (fun n : ℕ => (positiveDesign plus n).test plus (noGiantIndicator ε)) atTop (𝓝 0) := by
  obtain ⟨ε,hε,h⟩ := weighted_supercritical_graph_law plus
  have h' := h.const_mul (512:ℝ)
  rw [mul_zero] at h'
  refine ⟨ε,hε,?_⟩
  exact squeeze_zero
    (fun n => (positiveDesign plus n).test_nonneg plus _ (noGiantIndicator_nonneg ε))
    (fun n => (positiveDesign plus n).test_le plus _ (noGiantIndicator_nonneg ε)
      (Or.inr (noGiantIndicator_antitone ε))) h'

def FixedDesign.removed {n : ℕ} {s : Type3→Chance} (D : FixedDesign n s) : ℕ :=
  Fintype.card D.Eligible-D.kept+(Finset.univ.filter (fun v : D.Outside => ¬D.outside v)).card

theorem negativeDesign_removed (plus : Bool) (n : ℕ) :
    (negativeDesign plus n).removed=(if plus then 71200 else 2700)*(n+1) := by
  cases plus
  · have hout : (Finset.univ.filter (fun v : OtherVertices (n+1) (2:Type3) =>
        ¬decide (v.1.1 < (2:Type3)))).card=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟨i,x⟩,hi⟩ hx
      have hh := (Finset.mem_filter.mp hx).2
      change ¬decide (i < (2:Type3))=true at hh
      change i ≠ (2:Type3) at hi
      fin_cases i
      · exact hh (by decide)
      · exact hh (by decide)
      · exact hi (by decide)
    change Fintype.card (TypeVertices (n+1) (2:Type3))-300*(n+1)+
      (Finset.univ.filter (fun v : OtherVertices (n+1) (2:Type3) => ¬decide (v.1.1 < (2:Type3)))).card =
        2700*(n+1)
    rw [hout,Fintype.card_fin,vertices]
    norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    omega
  · change Fintype.card (Vertex (n+1))-106800*(n+1)+
      (Finset.univ.filter (fun b : Empty => ¬(Empty.elim b : Bool))).card = 71200*(n+1)
    rw [vertex_card]
    simp
    omega

theorem positiveDesign_removed (plus : Bool) (n : ℕ) :
    (positiveDesign plus n).removed=(if plus then 8500 else 106800)*(n+1) := by
  cases plus
  · change Fintype.card (Vertex (n+1))-71200*(n+1)+
      (Finset.univ.filter (fun b : Empty => ¬(Empty.elim b : Bool))).card = 106800*(n+1)
    rw [vertex_card]
    simp
    omega
  · let T := Finset.univ.filter (fun v : OtherVertices (n+1) (1:Type3) => ¬decide (v.1.1 < (1:Type3)))
    have he : ↥T ≃ TypeVertices (n+1) (2:Type3) := by
      have hf (x : ↥T) : x.1.1.1=(2:Type3) := by
        rcases x with ⟨⟨⟨i,k⟩,hi⟩,hx⟩
        have hh := (Finset.mem_filter.mp hx).2
        change ¬decide (i < (1:Type3))=true at hh
        change i ≠ (1:Type3) at hi
        fin_cases i
        · exact (hh (by decide)).elim
        · exact (hi (by decide)).elim
        · rfl
      refine
        { toFun := fun x => Fin.cast (congrArg (vertices (n+1)) (hf x)) x.1.1.2
          invFun := fun k => ⟨⟨⟨2,k⟩,(show (2:Type3)≠1 by decide)⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(show ¬decide ((2:Type3) < 1)=true by decide)⟩⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro x
        have hh := hf x
        rcases x with ⟨⟨⟨i,k⟩,hi⟩,hx⟩
        change i=(2:Type3) at hh
        subst i
        rfl
      · intro k
        rfl
    have ht := Fintype.card_congr he
    rw [Fintype.card_coe,Fintype.card_fin] at ht
    change Fintype.card (TypeVertices (n+1) (1:Type3))-49500*(n+1)+T.card = 8500*(n+1)
    rw [ht,Fintype.card_fin]
    norm_num [vertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    omega

/-- Newman's weighted reversal with exactly the specified number of
vertices removed, including uniform tie selection inside the active
original degree class. This theorem is about the weighted matching
law, before conditioning on simplicity. -/
theorem weighted_fixed_count_phase_reversal :
    (∀ n plus, (negativeDesign plus n).removed=(if plus then 71200 else 2700)*(n+1)) ∧
    (∀ n plus, (positiveDesign plus n).removed=(if plus then 8500 else 106800)*(n+1)) ∧
    (∀ plus ε, 0<ε →
      Tendsto (fun n : ℕ => (negativeDesign plus n).test plus (giantIndicator ε)) atTop (𝓝 0)) ∧
    (∀ plus, ∃ ε>0,
      Tendsto (fun n : ℕ => (positiveDesign plus n).test plus (noGiantIndicator ε)) atTop (𝓝 0)) :=
  ⟨fun n plus => negativeDesign_removed plus n,fun n plus => positiveDesign_removed plus n,
    weighted_fixed_subcritical,weighted_fixed_supercritical⟩

#print axioms weighted_fixed_count_phase_reversal

end Pairing
end
end Newman
