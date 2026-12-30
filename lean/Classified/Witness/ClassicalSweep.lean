module

public import Witness.ClassicalMidfield
public import Witness.ClassicalSweepLinear
public import Witness.ClassicalSweepUnitary
public import Witness.ClassicalSweepRemaining
public import Witness.FamilyApplications
public import Witness.ClassicalTailQuotients

@[expose] public section

namespace HS.AlmostSimple

theorem cosetIndexRepetition_of_mulEquiv {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (h : CosetIndexRepetition A) : CosetIndexRepetition B := by
  intro n hn H g hpart
  let K (i : Fin n) := (H i).comap e.toMonoidHom
  have hp (x : A) : ∃! i : Fin n, (e.symm (g i))⁻¹*x ∈ K i := by
    simpa [K,Subgroup.mem_comap] using hpart (e x)
  obtain ⟨i,j,hij,he⟩ := h n hn K (fun i => e.symm (g i)) hp
  exact ⟨i,j,hij,by
    simpa only [K, Subgroup.index_comap_of_surjective (f := e.toMonoidHom) _ e.surjective] using he⟩

theorem extension_of_quotient_dvd_one {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hDiv : Nat.card (G ⧸ N) ∣ 1)
    (hN : CosetIndexRepetition N) : CosetIndexRepetition G := by
  have h : N = ⊤ := Subgroup.index_eq_one.mp (Nat.dvd_one.mp hDiv)
  subst N
  exact cosetIndexRepetition_of_mulEquiv Subgroup.topEquiv hN

namespace ClassicalCase

/-- Every admissible parameter below 256 is handled by trivial outer
group, first screen, divisor tail, or a cited maximal-order table. -/
theorem tiny_field (c : ClassicalCase) (h : c.Valid) (hq : c.field < 256) :
    c.outer = 1 ∨ c.FirstScreen ∨
      (∃ r ∈ classicalTailRows, c.TailMatch r) ∨ (∃ r ∈ citedOrderTables, c.TableMatch r) := by
  have hn := h.1.2.1
  have hd := h.1.1
  by_cases he : c.family = .L ∨ c.family = .U
  · have hcell : cellCheck c.family c.dimension := by
      obtain he | he := he
      · rw [he]
        exact checked_L _ (he ▸ hd) hn
      · rw [he]
        exact checked_U _ (he ▸ hd) hn
    have hf := smallClassicalFields_complete c h hq
    have hk := List.all_eq_true.mp hcell _ hf
    rw [fromField_eq c h] at hk
    exact c.check_cases h.1 hk
  · by_cases hq' : c.field < 32
    · have hcell : shortCellCheck c.family c.dimension := by
        cases hf : c.family
        · exact (he (.inl hf)).elim
        · exact (he (.inr hf)).elim
        · exact checked_S _ (hf ▸ hd) hn
        · exact checked_B _ (hf ▸ hd) hn
        · exact checked_plus _ (hf ▸ hd) hn
        · exact checked_minus _ (hf ▸ hd) hn
      have hf := shortFields_complete c h hq'
      have hk := List.all_eq_true.mp hcell _ hf
      rw [fromField_eq c h] at hk
      exact c.check_cases h.1 hk
    · exact .inr (.inl (c.firstScreen_of_other_ge32 h (by omega) (by omega) he))

/-- The entire numerical small-field classical argument applied to a finite
group. Group identification and the imported index, subgroup, and quotient
results remain explicit inputs. -/
theorem extension_small_classical {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (c : ClassicalCase) (hc : c.Valid) (hq : c.field < 4096)
    (hCard : Nat.card N = c.size) (hOrder : 1 < Nat.card N)
    (hSize : Nat.card N ≤ c.field^c.dimension^2)
    (hIndex : ∀ H : Subgroup N, H ≠ ⊤ → c.minimum ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ c.outer)
    (hScreen : (kernelMass N : ℝ) ≤
      3*c.ell*Real.log (Real.log (Nat.card N:ℝ))/(c.minimum:ℝ))
    (hMax : ∀ r ∈ citedOrderTables, c.TableMatch r →
      ∀ H : Subgroup N, IsCoatom H → Nat.card H ∈ r.allowed)
    (hQ : CosetIndexRepetition (G ⧸ N))
    (hSimple : c.outer = 1 → CosetIndexRepetition N) : CosetIndexRepetition G := by
  have hNonzero : c.outer ≠ 0 := (c.outer_pos hc).ne'
  rcases lt_or_ge c.field 256 with hq' | hq'
  · rcases c.tiny_field hc hq' with h1 | hFirst | hTail | hTable
    · exact extension_of_quotient_dvd_one N (h1 ▸ hDiv) (hSimple h1)
    · refine normal_extension_of_real_screen N hNonzero hDiv hQ ?_
      have hm : (0:ℚ) < c.minimum :=
        (mul_nonneg (Nat.cast_nonneg _) (quotientMass_nonneg _)).trans_lt hFirst
      exact c.mass_lt_one_of_test hc (c.logTest_logCeiling hc.1.2.1 hq)
        (by exact_mod_cast hm) hFirst hOrder hSize hScreen
    · obtain ⟨r,hr,hMatch⟩ := hTail
      obtain ⟨hs,ht,hm⟩ := hMatch
      exact extension_classical_tail_from_cover N r hr (hCard.trans hs.symm)
        (fun H hH => hm.symm ▸ hIndex H hH) (ht.symm ▸ hDiv)
    · obtain ⟨r,hr,hMatch⟩ := hTable
      exact citedOrderTables_extension_from_cover N hr (hCard.trans hMatch.1.symm)
        (hMax r hr hMatch) (hMatch.2.symm ▸ hDiv)
  · exact normal_extension_of_real_screen N hNonzero hDiv hQ
      (c.midfield hc hq' hq hOrder hSize hScreen)

end ClassicalCase

#print axioms cosetIndexRepetition_of_mulEquiv
#print axioms extension_of_quotient_dvd_one
#print axioms ClassicalCase.tiny_field
#print axioms ClassicalCase.extension_small_classical

end HS.AlmostSimple
