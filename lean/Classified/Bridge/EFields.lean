module

public import Bridge.Estimates
public import Bridge.LayerIndex
public import Bridge.RootE6
public import Bridge.RootE7
public import Bridge.RootE8

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
open CFSG.Blueprint Layers
set_option maxHeartbeats 6000000
set_option maxRecDepth 24576
theorem certE6three : Estimate (groupOrder (3^1) .e6) (outer .e6 (3^1) 1) 295
    [(2,17),(3,36),(5,2),(7,2),(11,2),(13,3),(41,1),(73,1),(757,1)] := by decide +kernel
#print axioms certE6three

theorem certE6four : Estimate (groupOrder (2^2) .e6) (outer .e6 (2^2) 2) 1401
    [(2,72),(3,9),(5,4),(7,3),(11,1),(13,2),(17,2),(19,1),(31,1),(73,1),(241,1),(257,1)] := by decide +kernel
#print axioms certE6four

theorem certE7two : Estimate (groupOrder (2^1) .e7) (outer .e7 (2^1) 1) 443
    [(2,63),(3,11),(5,2),(7,3),(11,1),(13,1),(17,1),(19,1),(31,1),(43,1),(73,1),(127,1)] := by decide +kernel
#print axioms certE7two


@[expose] def threshold (e : ExceptionalFamily) (a q₀ f : ℕ) : Prop :=
  (17 * quotientMassBound (automorphismFactor e*f))^24 <
    ((max q₀ (2^f) : ℕ):ℚ)^(12*a-e.r)

instance (e : ExceptionalFamily) (a q₀ f : ℕ) : Decidable (threshold e a q₀ f) := by
  unfold threshold
  infer_instance

theorem checkSix : ∀ j ∈ List.range 15, threshold .e6 11 (if j+1=2 then 9 else 5) (j+1) := by decide +kernel
theorem checkSeven : ∀ j ∈ List.range 15, threshold .e7 17 3 (j+1) := by decide +kernel
theorem checkEight : ∀ j ∈ List.range 15, threshold .e8 29 2 (j+1) := by decide +kernel

#print axioms checkSix
#print axioms checkSeven
#print axioms checkEight

theorem uniform_field {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ x y : N, ¬ Commute x y)
    (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g = 1)
    {e : ExceptionalFamily} {a p f : ℕ} (h : Actual N e p f)
    (hr : 18 ≤ 12*a - e.r) (q₀ : ℕ → ℕ)
    (hcheck : ∀ j ∈ List.range 15, threshold e a (q₀ (j+1)) (j+1))
    (hl : firstField e ≤ p^f) (h₀ : q₀ f ≤ p^f)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^a ≤ H.index) :
    CosetIndexRepetition G := by
  obtain ⟨ha,_⟩ := parameters h
  have h2 : 2^f ≤ p^f := Nat.pow_le_pow_left ha.1.two_le _
  have hq : 2 ≤ p^f := ha.1.two_le.trans (Nat.le_self_pow ha.2.1.ne' _)
  refine via_power N hn hc h (d:=1) (a:=a) (by decide) (r:=e.r) (by omega)
    (order_bound e hq) (by simpa using hi) ?_
  rw [large_outer hl, Nat.cast_one,one_pow,mul_one]
  by_cases h16 : 16 ≤ f
  · exact high_degree h16 (Nat.mul_le_mul_right f
      (show automorphismFactor e ≤ 6 by cases e <;> decide)) h2 hr
  have hf := ha.2.1
  have h' := hcheck (f-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hf] at h'
  exact lt_of_lt_of_le h' (pow_le_pow_left₀ (by positivity) (by exact_mod_cast max_le h₀ h2) _)

#print axioms uniform_field

end HS.Classified
