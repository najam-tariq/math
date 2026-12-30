import NT.NetworkScience.DeletionOrdering.ConfigurationGiant

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section
namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V] [Nonempty A]

lemma noLargeProbability_mono (owner : A→V) (D : ℕ) :
    Monotone (noLargeProbability owner D) := by
  intro x y hxy
  unfold noLargeProbability
  apply FiniteAverage.mean_le
  intro p
  by_cases h : ∃ v, y ≤ (D:ℝ)*(FiniteGraph.component (graph owner (bareEquiv p)) v).card
  · obtain ⟨v,hv⟩ := h
    rw [if_pos ⟨v,hxy.trans hv⟩,if_pos ⟨v,hv⟩]
  · rw [if_neg h]
    split_ifs <;> norm_num

lemma noLargeProbability_nonneg (owner : A→V) (D : ℕ) (k : ℝ) :
    0 ≤ noLargeProbability owner D k := by
  unfold noLargeProbability FiniteAverage.mean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

def giantTilt (D : ℕ) (η : ℝ) : ℝ :=
  min (1/(2*(D:ℝ)+2)) ((η/2)/(2*(2*(D:ℝ)+2)^2))

lemma giantTilt_pos (D : ℕ) {η : ℝ} (hη : 0<η) : 0<giantTilt D η := by
  unfold giantTilt
  apply lt_min <;> positivity

/-- With a fixed positive excess margin and bounded degree, the
probability of finding no component of a fixed positive fraction
of the stub population is exponentially small. -/
theorem configuration_supercritical_fraction_tail (owner : A→V) (p₀ : Match.Bare A)
    (D : ℕ) (hD : ∀ v, degree owner v ≤ D) (η : ℝ) (hη : 0<η)
    (hm : (2+η)*(Fintype.card A:ℝ) ≤ ∑ a : A, (degree owner (owner a):ℝ))
    (q : ℕ) (hq : 2 ≤ q) (hsmall : 4*(D:ℝ)^2 ≤ η*q)
    (hn : 2*q ≤ Fintype.card A) :
    noLargeProbability owner D (η*(Fintype.card A:ℝ)/(16*(q:ℝ))) ≤
      Real.exp (-giantTilt D η * (η*(Fintype.card A:ℝ)/(16*(q:ℝ)))) := by
  let N := Fintype.card A
  let t := N/q
  have hq₀ : 0<q := by omega
  have ht₂ : 2 ≤ t := (Nat.le_div_iff_mul_le hq₀).2 hn
  have ht : 0<t := by omega
  have hUpper : t*q ≤ N := Nat.div_mul_le_self _ _
  have hFree₀ : 2*t ≤ t*q := by
    simpa only [mul_comm 2] using Nat.mul_le_mul_left t hq
  have hFree := hFree₀.trans hUpper
  have hLower₁ : N < (t+1)*q := (Nat.div_lt_iff_lt_mul hq₀).1 (Nat.lt_succ_self t)
  have hLower : N ≤ 2*t*q := hLower₁.le.trans
    (Nat.mul_le_mul_right q (by omega : t+1 ≤ 2*t))
  have hUpperR : (t:ℝ)*(q:ℝ) ≤ (N:ℝ) := by exact_mod_cast hUpper
  have hLowerR : (N:ℝ) ≤ 2*(t:ℝ)*(q:ℝ) := by exact_mod_cast hLower
  have hSeen : 2*(t:ℝ)*(D:ℝ)^2 ≤ (η/2)*(N:ℝ) := by
    have ha := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) t)
    have hb := mul_le_mul_of_nonneg_left hUpperR hη.le
    nlinarith only [ha,hb]
  have hcut : η*(N:ℝ)/(16*(q:ℝ)) ≤ η*(t:ℝ)/8 := by
    apply (div_le_iff₀ (by positivity : 0<(16:ℝ)*(q:ℝ))).2
    have hh := mul_le_mul_of_nonneg_left hLowerR hη.le
    linarith only [hh]
  have hh := configuration_supercritical_tail owner p₀ D hD η hη hm t ht hFree hSeen
  change _ ≤ Real.exp (-giantTilt D η * η*(t:ℝ)/8) at hh
  refine ((noLargeProbability_mono owner D hcut).trans hh).trans (Real.exp_le_exp.mpr ?_)
  have he := mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr (giantTilt_pos D hη).le)
  linarith only [he]

/-- A uniform positive moment gap for any growing family of exact
degree sequences gives a giant occupying a positive fraction of the
stub population with probability tending to one. -/
theorem configuration_supercritical_asymptotic
    {A V : ℕ→Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (A n)]
    (owner : ∀ n, A n→V n) (witness : ∀ n, Match.Bare (A n))
    (D : ℕ) (hD : ∀ n v, degree (owner n) v ≤ D) (η : ℝ) (hη : 0<η)
    (hN : Tendsto (fun n => (Fintype.card (A n):ℝ)) atTop atTop)
    (hm : ∀ n, (2+η)*(Fintype.card (A n):ℝ) ≤ ∑ a : A n, (degree (owner n) (owner n a):ℝ)) :
    ∃ κ>0, Tendsto (fun n => noLargeProbability (owner n) D (κ*(Fintype.card (A n):ℝ))) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) (4*(D:ℝ)^2/η))
  have hq₂ : 2 ≤ q := Nat.cast_le.mp ((le_max_left _ _).trans hq.le)
  have hq₀ : 0<q := by omega
  have hs : 4*(D:ℝ)^2 ≤ η*q := by
    have hh := (div_le_iff₀ hη).1 ((le_max_right _ _).trans hq.le)
    linarith only [hh]
  let κ := η/(16*(q:ℝ))
  have hk : 0<κ := div_pos hη (by positivity)
  refine ⟨κ,hk,?_⟩
  have hexp : Tendsto (fun n => Real.exp (-giantTilt D η*(κ*(Fintype.card (A n):ℝ)))) atTop (𝓝 0) := by
    have hh := (tendsto_neg_atTop_atBot (G := ℝ)).comp
      (hN.const_mul_atTop (mul_pos (giantTilt_pos D hη) hk))
    have he := Real.tendsto_exp_atBot.comp hh
    exact he.congr' (Eventually.of_forall (fun n => congrArg Real.exp (by simp only [Function.comp_apply,neg_mul]; ring)))
  refine squeeze_zero' (Eventually.of_forall (fun n => noLargeProbability_nonneg (owner n) D _)) ?_ hexp
  filter_upwards [hN.eventually (eventually_ge_atTop ((2*q:ℕ):ℝ))] with n hn
  have hh : 2*q ≤ Fintype.card (A n) := Nat.cast_le.mp hn
  have he := configuration_supercritical_fraction_tail (owner n) (witness n) D (hD n) η hη (hm n) q hq₂ hs hh
  simpa only [κ,div_mul_eq_mul_div,mul_comm (Fintype.card (A n):ℝ) η] using he

#print axioms configuration_supercritical_fraction_tail
#print axioms configuration_supercritical_asymptotic

end OneType
end
end Newman
