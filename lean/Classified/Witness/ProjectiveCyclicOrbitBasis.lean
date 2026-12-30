module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace HS.AlmostSimple

open Set Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If positive iterates from a single vector hit every nonzero vector,
the initial segment up to the dimension is linearly independent. -/
theorem independent_power_prefix_of_cyclic_orbit (T : Module.End K V) (v : V)
    (hOrbit : ∀ z : V, z ≠ 0 → ∃ m : ℕ, (T^m) v=z) :
    ∀ n ≤ Module.finrank K V, LinearIndependent K (fun i : Fin n => (T^i.val) v) := by
  intro n
  induction n with
  | zero =>
      intro _
      exact linearIndependent_empty_type
  | succ n ih =>
      intro hn
      have hli := ih (Nat.le_of_succ_le hn)
      apply linearIndependent_finSucc'.mpr
      refine ⟨hli,?_⟩
      let W := Submodule.span K (Set.range (fun i : Fin n => (T^i.val) v))
      change (T^n) v ∉ W
      intro hnext
      have hinv : W ≤ W.comap T := by
        apply Submodule.span_le.mpr
        rintro x ⟨i,rfl⟩
        change T ((T^i.val) v) ∈ W
        rw [← Module.End.mul_apply,← pow_succ']
        by_cases hi : i.val+1 < n
        · exact Submodule.subset_span ⟨⟨i.val+1,hi⟩,rfl⟩
        · have he : i.val+1=n := by omega
          rwa [he]
      have hv : v∈W := by
        by_cases h0 : n=0
        · simpa only [h0,pow_zero,Module.End.one_apply] using hnext
        · have h0' : 0 < n := Nat.pos_of_ne_zero h0
          have hw : (T^(⟨0,h0'⟩ : Fin n).val) v∈W := Submodule.subset_span ⟨_,rfl⟩
          simpa only [pow_zero,Module.End.one_apply] using hw
      have hp (m : ℕ) : (T^m) v∈W := by
        induction m with
        | zero => simpa using hv
        | succ m ih' =>
            rw [pow_succ',Module.End.mul_apply]
            exact hinv ih'
      have htop : W=⊤ := by
        apply top_unique
        intro z _
        by_cases hz : z=0
        · simpa [hz] using W.zero_mem
        · obtain ⟨m,rfl⟩ := hOrbit z hz
          exact hp m
      have he := finrank_span_eq_card hli
      change Module.finrank K W = Fintype.card (Fin n) at he
      rw [Fintype.card_fin,htop,finrank_top] at he
      omega

theorem basis_of_cyclic_orbit (T : Module.End K V) (v : V)
    (hOrbit : ∀ z : V, z≠0 → ∃ m : ℕ, (T^m) v=z) (n : ℕ)
    (hn : Module.finrank K V=n) : ∃ b : Module.Basis (Fin n) K V, ∀ i, b i=(T^i.val) v := by
  have hi := independent_power_prefix_of_cyclic_orbit T v hOrbit n (le_of_eq hn.symm)
  have he : Module.finrank K (Submodule.span K (Set.range (fun i : Fin n => (T^i.val) v))) =
      Module.finrank K V := by rw [finrank_span_eq_card hi,Fintype.card_fin,hn]
  exact ⟨Module.Basis.mk hi (Submodule.eq_top_of_finrank_eq he).ge,fun i => Module.Basis.mk_apply hi _ i⟩

#print axioms independent_power_prefix_of_cyclic_orbit
#print axioms basis_of_cyclic_orbit
end HS.AlmostSimple
