module

public import Witness.FieldRelations

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

abbrev Labels (K : Type) [Field K] (n : ℕ) := Fin n → Fin n → Kˣ → V K n
def Rows (u : Labels K n) (i : Fin n) : Prop :=
  ∀ j k, i≠j → i≠k → ∀ a b, Same (u i j a) (u i k b)
def flip (u : Labels K n) : Labels K n := fun i j c => u j i (-c)
def Oriented (u v : Labels K n) : Prop :=
  (∀ i, Rows u i) ∧ ∀ j, Rows (flip v) j

structure Labelling (f : MulAut (PSL(n,K))) (u v : Labels K n) : Prop where
  rank : ∀ i j (h : i≠j) (c : Kˣ), Edge (f (gen i j h (c:K))) (u i j c) (v i j c)

theorem label_exists [Finite K] (hn : 3≤n) (f : MulAut (PSL(n,K))) :
    ∃ u v, Labelling f u v := by
  classical
  have h (i j : Fin n) (c : Kˣ) : ∃ a b : V K n, ∀ h : i≠j, Edge (f (gen i j h (c:K))) a b := by
    by_cases he : i=j
    · exact ⟨0,0,fun h => (h he).elim⟩
    obtain ⟨a,b,hab⟩ := gen_root hn f i j he c.ne_zero
    exact ⟨a,b,fun _ => hab⟩
  choose u v he using h
  exact ⟨u,v,⟨fun i j h c => he i j c h⟩⟩

variable {f : MulAut (PSL(n,K))} {u v : Labels K n}

theorem Labelling.swap (h : Labelling f u v) :
    Labelling (f * graph K n) (flip u) (flip v) := by
  constructor
  intro i j hij c
  rw [MulAut.mul_apply,graph_gen]
  exact h.rank j i hij.symm (-c)

theorem Labelling.row_cases [Finite K] (h : Labelling f u v) (hn : 3≤n) (i : Fin n) :
    Rows u i ∨ Rows v i := by
  have hp (j k : Fin n) (hj : i≠j) (hk : i≠k) (a b : Kˣ) :
      Same (u i j a) (u i k b) ∨ Same (v i j a) (v i k b) :=
    (h.rank i j hj a).share (h.rank i k hk b)
      ((row_comm i j k hj hk a.ne_zero b.ne_zero).map f)
      (row_tiny hn f i j k hj hk a.ne_zero b.ne_zero)
  by_cases hr : Rows u i
  · exact Or.inl hr
  unfold Rows at hr
  push Not at hr
  obtain ⟨a,b,ha,hb,c,d,hab⟩ := hr
  have hv := (hp a b ha hb c d).resolve_left hab
  have hh (j : Fin n) (hj : i≠j) (e : Kˣ) : Same (v i j e) (v i b d) := by
    rcases hp j a hj ha e c with h1|h1
    · exact (hp j b hj hb e d).resolve_left (fun h2 => hab (h1.symm.trans h2))
    · exact h1.trans hv
  exact Or.inr (fun j k hj hk e l => (hh j hj e).trans (hh k hk l).symm)

theorem Labelling.incompatible (h : Labelling f u v) (hn : 3≤n) {i j : Fin n} (hij : i≠j) :
    (Rows u i → ¬ Rows (flip u) j) ∧ (Rows v i → ¬ Rows (flip v) j) := by
  obtain ⟨k,hik,hkj⟩ := field_third hn i j
  have he : ¬Commute (f (gen i k hik (1:K))) (f (gen k j hkj (1:K))) := by
    intro hc
    exact adjacent_ne i k j hik hij hkj one_ne_zero one_ne_zero
      (f.injective (by rw [map_mul,map_mul,hc.eq]))
  have rel (w : Labels K n) (hr : Rows w i) (hc : Rows (flip w) j) :
      Same (w i k 1) (w k j 1) := by
    have hv := hc i k hij.symm hkj.symm (-1) (-1)
    simp only [flip,neg_neg] at hv
    exact (hr k j hik hij 1 1).trans hv
  have hx := h.rank i k hik 1
  have hy := h.rank k j hkj 1
  exact ⟨fun hr hc => he (hx.comm_left hy (rel u hr hc)),
    fun hr hc => he (hx.comm_right hy (rel v hr hc))⟩

theorem Labelling.orient [Finite K] (h : Labelling f u v) (hn : 3≤n)
    (i : Fin n) (hi : Rows u i) : Oriented u v := by
  have hrows (k : Fin n) : Rows u k := by
    obtain ⟨j,hij,hkj⟩ := field_third hn i k
    have hc := (h.swap.row_cases hn j).resolve_left ((h.incompatible hn hij).1 hi)
    exact (h.row_cases hn k).resolve_right fun hk => (h.incompatible hn hkj.symm).2 hk hc
  refine ⟨hrows,fun j => ?_⟩
  obtain ⟨k,hjk,_⟩ := field_third hn j j
  exact (h.swap.row_cases hn j).resolve_left ((h.incompatible hn hjk.symm).1 (hrows k))

theorem Labelling.orient_or_swap [Finite K] (h : Labelling f u v) (hn : 3≤n) :
    Oriented u v ∨ Oriented (flip u) (flip v) := by
  rcases h.row_cases hn (lo hn) with hl|hl
  · exact Or.inl (h.orient hn _ hl)
  · have hh := (h.swap.row_cases hn (hi hn)).resolve_right ((h.incompatible hn (ends hn).ne).2 hl)
    exact Or.inr (h.swap.orient hn _ hh)

#print axioms Labelling.orient_or_swap

end HS.AlmostSimple.FieldGeometry
