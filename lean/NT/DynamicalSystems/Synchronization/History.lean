import NT.DynamicalSystems.Synchronization.Scaling

namespace Mirollo

open Finset
noncomputable section

/-- A finite sequence of actual next events in the shared clock, none
of which fires all vertices in unison. -/
inductive ProperHistory (clock : ℝ) (t : Voltages) : ℕ → ℝ → Voltages → Prop where
  | nil : ProperHistory clock t 0 clock t
  | snoc {n : ℕ} {q r : ℝ} {x y : Voltages} {S : Finset V}
      (h : ProperHistory clock t n q x) (he : Event q x r S y) (hp : S≠univ) :
      ProperHistory clock t (n+1) r y

theorem ProperHistory.append {c q r : ℝ} {t x y : Voltages} {n m : ℕ}
    (h : ProperHistory c t n q x) (h' : ProperHistory q x m r y) :
    ProperHistory c t (n+m) r y := by
  induction h' with
  | nil => simpa using h
  | snoc _ he hp ih =>
    rw [Nat.add_succ]
    exact .snoc ih he hp

theorem ProperHistory.endpoints {c : ℝ} {t : Voltages} {n : ℕ} {q r : ℝ} {x y : Voltages}
    (h : ProperHistory c t n q x) (h' : ProperHistory c t n r y) : q=r ∧ x=y := by
  induction h generalizing r y with
  | nil =>
    cases h'
    exact ⟨rfl,rfl⟩
  | snoc h₀ he₀ hp₀ ih =>
    cases h' with
    | snoc h₁ he₁ hp₁ =>
      obtain ⟨hr,hx⟩ := ih h₁
      cases hr
      cases hx
      have he := he₀.deterministic he₁
      exact ⟨he.1,he.2.2⟩

theorem ProperHistory.cut {c : ℝ} {t : Voltages} {n k : ℕ} {q : ℝ} {x : Voltages}
    (h : ProperHistory c t n q x) (hk : k≤n) : ∃ r y, ProperHistory c t k r y := by
  induction h with
  | nil =>
    have he : k=0 := by omega
    rw [he]
    exact ⟨_,_,.nil⟩
  | @snoc n _ _ _ _ _ h he hp ih =>
    by_cases heq : k=n+1
    · subst k
      exact ⟨_,_,.snoc h he hp⟩
    · exact ih (by omega)

def EventualUnison (clock : ℝ) (t : Voltages) : Prop :=
  ∃ (n : ℕ) (q : ℝ) (x : Voltages) (r : ℝ) (y : Voltages),
    ProperHistory clock t n q x ∧ Event q x r univ y

/-- Arbitrarily long proper histories of a deterministic event rule
exclude a finite event that makes every vertex fire in unison. -/
theorem no_unison_of_histories {clock : ℝ} {t : Voltages}
    (h : ∀ n : ℕ, ∃ q x, ProperHistory clock t n q x) :
    ¬EventualUnison clock t := by
  rintro ⟨n,q,x,r,y,hp,he⟩
  obtain ⟨c,z,H⟩ := h (n+1)
  cases H with
  | snoc H₀ He Hproper =>
    obtain ⟨hq,hx⟩ := hp.endpoints H₀
    cases hq
    cases hx
    exact Hproper (He.deterministic he).2.1

theorem b_is_proper : bClique≠(univ : Finset V) := by decide
theorem hub_is_proper : hubSet≠(univ : Finset V) := by decide
theorem aHub_is_proper : aHub≠(univ : Finset V) := by decide

theorem Cycle.history {t : Voltages} {u c : ℝ} (h : Cycle t u) (hc : 0<c) :
    ProperHistory c (c•t) 3 (c*aClock u) ((c*aClock u)•sectionState (nextParameter u)) := by
  have h₁ := h.first.scale hc
  rw [mul_one] at h₁
  have h₂ := h.second.scale hc
  have h₃ := h.third.scale hc
  rw [smul_smul] at h₃
  exact .snoc (.snoc (.snoc .nil h₁ b_is_proper) h₂ hub_is_proper) h₃ aHub_is_proper

theorem repeated_cycles {u c : ℝ} (hu : J u) (hc : 0<c) (n : ℕ) :
    ∃ q v, J v ∧ c*8^n≤q ∧
      ProperHistory c (c•sectionState u) (3*n) q (q•sectionState v) := by
  induction n with
  | zero =>
    refine ⟨c,u,hu,?_,.nil⟩
    simp
  | succ n ih =>
    obtain ⟨q,v,hv,hq,H⟩ := ih
    have hpos : 0<q := (mul_pos hc (pow_pos (by norm_num) _)).trans_le hq
    have HH := H.append ((canonical_cycle hv).history hpos)
    have hx : 8≤aClock v := by linarith only [(windows hv).return_lower]
    have hprod := mul_le_mul_of_nonneg_left hx hpos.le
    have hq' := mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ)≤8)
    refine ⟨q*aClock v,nextParameter v,parameter_invariant hv,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact hq'.trans hprod
    · rw [Nat.mul_succ]
      exact HH

/-- Each returned orbit has proper events for arbitrarily long time;
its end clocks dominate a fixed positive multiple of 8 to the n. -/
theorem captured_histories {t : Voltages} (ht : timerBox t) :
    ∀ n : ℕ, ∃ q x, (8:ℝ)^n≤q ∧ ProperHistory 1 t (1+3+3*n) q x := by
  intro n
  obtain ⟨he,hB⟩ := capture_box t ht
  let q0 := t leader
  let raw := post t q0 aHub
  let b := renormalize q0 raw
  obtain ⟨u,c⟩ := cycle_of_start hB
  have hq0 : 0<q0 := zero_lt_one.trans he.tpos
  have hren : q0•b=raw := by
    funext i
    change q0*(raw i/q0)=raw i
    field_simp [hq0.ne']
  have H : ProperHistory 1 t 1 q0 raw := .snoc .nil he aHub_is_proper
  have hc := c.history hq0
  change ProperHistory q0 (q0•b) 3 (q0*aClock u)
    ((q0*aClock u) • sectionState (nextParameter u)) at hc
  rw [hren] at hc
  have H₀ := H.append hc
  have hhu := parameter_invariant c.window
  have hq := aClock_pos c.window
  obtain ⟨q,v,hv,hgrowth,Hlast⟩ := repeated_cycles hhu (mul_pos hq0 hq) n
  have hbase : 1≤q0*aClock u := by
    calc
      (1:ℝ) = 1*1 := by norm_num
      _ ≤ q0*aClock u := mul_le_mul he.tpos.le
        ((show (1:ℝ)≤899/100 by norm_num).trans (windows c.window).return_lower.le)
        (by norm_num) hq0.le
  have hpow : (0:ℝ)≤8^n := by positivity
  have hpower : (8:ℝ)^n ≤ q0*aClock u * 8^n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase hpow
  exact ⟨q,_,hpower.trans hgrowth,H₀.append Hlast⟩

theorem box_never_unison {t : Voltages} (ht : timerBox t) :
    ¬EventualUnison 1 t := by
  apply no_unison_of_histories
  intro n
  obtain ⟨q,x,_,h⟩ := captured_histories ht n
  exact h.cut (by omega)

#print axioms captured_histories
#print axioms box_never_unison

end
end Mirollo
