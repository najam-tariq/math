import NT.NetworkScience.NetworkStability.Blocks
import Mathlib.Logic.Relation

namespace May

open Finset Relation
open scoped BigOperators

noncomputable section

theorem size_by_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Links ι) : S.card = ∑ i : ι, (rowOf S i).card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _=>mem_univ _)]
  apply sum_congr rfl
  intro i _
  symm
  unfold rowOf
  apply card_image_of_injOn
  intro a ha b hb h
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  exact Prod.ext (ha'.trans hb'.symm) h

theorem block_link_count (K d : ℕ) (hd : 1≤d) (c : Bool) :
    (blockMask K d c).card=K*(d+1)*d := by
  rw [size_by_rows]
  simp [block_rows_exact hd,Fintype.card_prod]

theorem fixed_rows_link_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : d<Fintype.card ι) {S : Links ι} (hS : 0<(independentRows d hd).mass S) :
    S.card=Fintype.card ι*d := by
  rw [size_by_rows]
  simp only [(rows_exact d hd hS _).2,sum_const,nsmul_eq_mul,card_univ]
  rfl

def weakEdge {K d : ℕ} (a b : Species K d) : Prop :=
  (a,b)∈blockMask K d true ∨ (b,a)∈blockMask K d true

theorem weakEdge_symm {K d : ℕ} {a b : Species K d} (h : weakEdge a b) :
    weakEdge b a :=
  h.symm

theorem inside_weak {K d : ℕ} (hd : 1≤d) (k : Fin K) {i j : Fin (d+1)} (hij : i≠j) :
    weakEdge (k,i) (k,j) := by
  by_cases h : bridgeRow true (k,i) ∧ j=1
  · apply Or.inr
    rw [mem_blockMask]
    refine Or.inl ⟨rfl,hij.symm,fun hg=>?_⟩
    have h₀ : j=0 := hg.1.2.1
    have h₁ : (1:Fin (d+1))=0 := h.2.symm.trans h₀
    have hf : 1=0 := by
      have he := congrArg Fin.val h₁
      simpa [Nat.mod_eq_of_lt (show 1<d+1 by omega)] using he
    omega
  · exact Or.inl ((mem_blockMask _ _ _).mpr (Or.inl ⟨rfl,hij,h⟩))

theorem blockMask_weak_connected {K d : ℕ} (hK : 0<K) (hd : 1≤d) :
    ∀ a b : Species K d, ReflTransGen weakEdge a b := by
  let o : Species K d := (⟨0,hK⟩,0)
  have hp (i : ℕ) : ∀ hi : i<K,
      ReflTransGen weakEdge o ((⟨i,hi⟩,0):Species K d) := by
    induction i with
    | zero => intro hi; exact .refl
    | succ i ih =>
      intro hi
      have h : i<K := by omega
      have he : weakEdge ((⟨i,h⟩,0):Species K d) ((⟨i+1,hi⟩,0):Species K d) :=
        Or.inl (bridge_position ⟨i,h⟩ hi)
      exact (ih h).tail he
  have hw (a : Species K d) : ReflTransGen weakEdge o a := by
    obtain ⟨k,i⟩ := a
    by_cases h : i=0
    · subst i
      exact hp k.val k.isLt
    · exact (hp k.val k.isLt).tail (inside_weak hd k (Ne.symm h))
  intro a b
  exact ((hw a).swap.mono (fun _ _ h=>weakEdge_symm h)).trans (hw b)

#print axioms blockMask_weak_connected
#print axioms block_link_count
end
end May
