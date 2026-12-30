module
public import Bridge.Growth
public import Bridge.FieldTable

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem g2covered {p f : ℕ} (h : (p,f) ∈ g2Cases) :
    testCase .g2 2 g2rows p f := by
  simp only [g2Cases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g2row7
  · exact g2row8
  · exact g2row9
  · exact g2row11
  · exact g2row13
  · exact g2row16
  · exact g2row17
  · exact g2row19
  · exact g2row23
  · exact g2row25
  · exact g2row27
  · exact g2row29
  · exact g2row31
  · exact g2row32
  · exact g2row37
  · exact g2row41
  · exact g2row43
  · exact g2row47
  · exact g2row49
  · exact g2row53
  · exact g2row59
  · exact g2row61
  · exact g2row64
  · exact g2row81
  · exact g2row243
  · exact g2row729
  · exact g2row2187


theorem g2_repetition {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ x y : N, ¬ Commute x y)
    (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g = 1)
    {p f : ℕ} (h : Actual N .g2 p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hf := ha.2.1
  by_cases hl : p^f < 7
  · exact small_exceptional N hn hc h hl
  have hk : firstField .g2 ≤ p^f := by change 7 ≤ p^f; omega
  by_cases hsmall : p^f < 65 ∨ p=3 ∧ f<8
  · have hr : p<65 ∧ f<8 := by
      rcases hsmall with hq | ⟨rfl,hf⟩
      · refine ⟨(Nat.le_self_pow hf.ne' p).trans_lt hq,?_⟩
        by_contra! ht
        have hb := (Nat.pow_le_pow_left ha.1.two_le 8).trans (Nat.pow_le_pow_right ha.1.pos ht)
        omega
      · exact ⟨by decide,hf⟩
    have ht := g2rows_cover p (List.mem_range.mpr hr.1) f (List.mem_range.mpr hr.2)
      ha.1 hf (by omega) (hsmall.imp_right And.left)
    exact from_test N hn hc h (g2covered ht) (g2_basic h)
  by_cases h3 : p = 3
  · subst p
    refine via_power N hn hc h (a:=2) (d:=1) (r:=14) (by decide) (by decide)
      (order_bound .g2 ((show 2 ≤ (7:ℕ) by decide).trans hk)) (by simpa using g2_basic h) ?_
    rw [large_outer hk]
    rw [Nat.cast_one,one_pow,mul_one]
    exact g2_three_growth (by omega : 8 ≤ f)
  · exact uniform_field N hn hc h (a:=3) (by decide) (fun _ => 65) g2_high hk
      (by omega) (g2_large h h3)

#print axioms g2_repetition
end HS.Classified
