import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthSeedOrbits

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- Append the closed current parent to a terminal history. Earlier
collision obstructions and mixed gaps are reused. The newly added
level needs only its own closed-parent obstruction and full
separation; the new child needs terminal and mixed separation. -/
theorem TerminalSeedScheme.append {b : ℝ} {p : Parameter} {N : ℕ} [NeZero N]
    {level : Fin N→Set UnitAddCircle} {size horizon : Fin N→ℕ}
    {parent child : Set UnitAddCircle} {split next last D : ℕ}
    (hs : TerminalSeedScheme b p level size horizon parent split next)
    (hnext : 0 < next) (hlt : split ≤ next) (hchild : child⊆parent)
    (hroom : 2*next ≤ D)
    (hparent : ∀ k : ℕ, 0 < k → k ≤ D →
      ∀ x∈closure parent, ∀ y∈closure parent, y≠x+(k:ℤ) • (p.1:UnitAddCircle))
    (hterminal : ∀ k : ℕ, 0 < k → k ≤ last →
      ∀ x∈closure child, ∀ y∈closure child, y≠x+(k:ℤ) • (p.1:UnitAddCircle))
    (hwindow : ∀ a, ∃ ε>0, mixedSeedGap child (level a) (p.1:UnitAddCircle) (size a) last ε)
    (htop : ∃ ε>0, mixedSeedGap child (closure parent) (p.1:UnitAddCircle) next last ε)
    (hob : ∀ z : Torus, z.1∈closure parent → z.1∉closure child →
      ¬ ((((baseReturn p).symm^[next-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[next+1]) z).2∈firstExpanding b)) :
    TerminalSeedScheme b p (Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent)) (Fin.snoc (α := fun _ => ℕ) size next)
      (Fin.snoc (α := fun _ => ℕ) horizon D) child next last := by
  have hzero : (⊥ : Fin (N+1))=(⊥ : Fin N).castSucc := by rfl
  have hInitial : Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) (⊥ : Fin (N+1))=firstCritical b p.2.2 := by
    rw [hzero,Fin.snoc_castSucc]
    exact hs.initial
  have hS (a : Fin (N+1)) : 0 < Fin.snoc (α := fun _ => ℕ) size next a := by
    cases a using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hnext
    | cast i => simpa only [Fin.snoc_castSucc] using hs.size_pos i
  have hSz (a : Fin (N+1)) : Fin.snoc (α := fun _ => ℕ) size next a ≤ next := by
    cases a using Fin.lastCases with
    | last => simp only [Fin.snoc_last,le_refl]
    | cast i => simpa only [Fin.snoc_castSucc] using (hs.size_le_split i).trans hlt
  have hRoom (a : Fin (N+1)) : 2*Fin.snoc (α := fun _ => ℕ) size next a ≤ Fin.snoc (α := fun _ => ℕ) horizon D a := by
    cases a using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hroom
    | cast i => simpa only [Fin.snoc_castSucc] using hs.recoveryRoom i
  have hSame (a : Fin (N+1)) : ∀ k : ℕ, 0 < k → k ≤ Fin.snoc (α := fun _ => ℕ) horizon D a →
      ∀ x∈Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a, ∀ y∈Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a,
        y≠x+(k:ℤ) • (p.1:UnitAddCircle) := by
    cases a using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hparent
    | cast i => simpa only [Fin.snoc_castSucc] using hs.sameLevel i
  have hMixed (a c : Fin (N+1)) (hca : c < a) :
      ∃ ε>0, mixedSeedGap (Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a) (Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) c)
        (p.1:UnitAddCircle) (Fin.snoc (α := fun _ => ℕ) size next c) (Fin.snoc (α := fun _ => ℕ) size next a) ε := by
    cases a using Fin.lastCases with
    | last =>
      cases c using Fin.lastCases with
      | last => exact (lt_irrefl _ hca).elim
      | cast i =>
        obtain ⟨ε,hε,hh⟩ := hs.initialWindow i
        exact ⟨ε/2,by positivity,by
          simpa only [Fin.snoc_castSucc,Fin.snoc_last] using mixedSeedGap.closure_left hε hh⟩
    | cast a =>
      cases c using Fin.lastCases with
      | last => exact (Fin.castSucc_lt_last a).not_gt hca |>.elim
      | cast c =>
        have hlt : c < a := hca
        simpa only [Fin.snoc_castSucc] using hs.mixed a c hlt
  have hIn (a : Fin (N+1)) : child⊆Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a := by
    cases a using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hchild.trans (subset_closure : parent⊆closure parent)
    | cast i => simpa only [Fin.snoc_castSucc] using hchild.trans (hs.terminalIn i)
  have hInit (a : Fin (N+1)) : ∃ ε>0, mixedSeedGap child (Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a)
      (p.1:UnitAddCircle) (Fin.snoc (α := fun _ => ℕ) size next a) last ε := by
    cases a using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using htop
    | cast i => simpa only [Fin.snoc_castSucc] using hwindow i
  have hSplit (a : Fin (N+1)) : (∃ ε>0, mixedSeedGap child (Fin.snoc (α := fun _ => Set UnitAddCircle) level (closure parent) a)
      (p.1:UnitAddCircle) (Fin.snoc (α := fun _ => ℕ) size next a) next ε) ∨ 2*next ≤ Fin.snoc (α := fun _ => ℕ) horizon D a := by
    cases a using Fin.lastCases with
    | last => exact Or.inr (by simpa only [Fin.snoc_last] using hroom)
    | cast i =>
      obtain ⟨ε,hε,hh⟩ := hs.initialWindow i
      exact Or.inl ⟨ε,hε,by simpa only [Fin.snoc_castSucc] using mixedSeedGap.mono_left hchild hh⟩
  refine ⟨hInitial,hS,hSz,hRoom,hSame,hMixed,hIn,hterminal,hInit,hSplit,?_⟩
  intro a z ha hz
  cases a using Fin.lastCases with
  | last =>
    have hp : z.1∈closure parent := by simpa only [Fin.snoc_last] using ha.1
    simpa only [Fin.snoc_last] using hob z hp hz
  | cast i =>
    have hp : z.1∉closure parent := by
      intro hp'
      exact ha.2 (Fin.last N) i.castSucc_lt_last (by simpa only [Fin.snoc_last] using hp')
    have hmark : maximalPhaseMark level i z.1 := by
      refine ⟨by simpa only [Fin.snoc_castSucc] using ha.1,?_⟩
      intro a ha' hh
      exact ha.2 a.castSucc (show i.castSucc < a.castSucc from ha')
        (by simpa only [Fin.snoc_castSucc] using hh)
    simpa only [Fin.snoc_castSucc] using hs.obstruction i z hmark hp

#print axioms TerminalSeedScheme.append

end
end AutonomousStrange.BaseProjective
