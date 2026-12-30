module

public import Witness.ProjectivePrice
public import Witness.ProjectiveFieldOrder

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open BinaryMass Finset Real
noncomputable section

def primesBelow (k : ℕ) := (range (2^k)).filter (fun p => keep 0 p)

theorem prod_eq_block (k : ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ primesBelow k, f p) = block (masked 0 f) k 0 := by
  rw [block_eq,primesBelow,prod_filter]
  simp only [zero_add,masked]

theorem excess_bound {D k c : ℕ} (hc : Accept D k c) (hk : k≤10) (r : ℕ) :
    (∏ p ∈ r.primeFactors, excess D p) ≤ 2^c := by
  obtain ⟨hB,ht,hcost⟩ := hc
  let s := r.primeFactors.filter (· < 2^k)
  have hs : s ⊆ primesBelow k := by
    intro p hp
    obtain ⟨h,hl⟩ := mem_filter.mp hp
    have hx : p < 1024 := hl.trans_le (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hk)
    exact mem_filter.mpr ⟨mem_range.mpr hl,(mem_filter.mp
      (in_pool (Nat.mem_primeFactors.mp h).1 hx (dvd_zero p))).2⟩
  have hge (p) (hp : p ∈ primesBelow k) : 2≤p := by
    have h := (mem_filter.mp hp).2
    simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  have h0 (p) : 1 ≤ excess D p := le_max_left _ _
  have he : (∏ p ∈ s, excess D p) = ∏ p ∈ r.primeFactors, excess D p := by
    apply prod_subset (filter_subset _ _)
    intro p hp h
    exact excess_trivial hB ht (le_of_not_gt (fun hl => h (mem_filter.mpr ⟨hp,hl⟩)))
  rw [←he]
  refine (prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => zero_le_one.trans (h0 p))
    (fun p _ _ => h0 p)).trans ?_
  refine (prod_le_prod₀ (fun p _ => zero_le_one.trans (h0 p))
    (fun p hp => cost_bound (hge p hp) D)).trans ?_
  rw [prod_div_distrib]
  have hd : 0 < ∏ p ∈ primesBelow k, (costDen D p:ℝ) :=
    prod_pos fun p hp => by exact_mod_cast cost_pos (hge p hp) D
  apply (div_le_iff₀ hd).mpr
  rw [←prod_eq_block,←prod_eq_block] at hcost
  exact_mod_cast hcost

theorem radical_bound {r q : ℕ} (hq : 1<q) (hr : r ∣ linearSize q n) :
    (∏ p∈r.primeFactors,p)^2 ≤ q^(n*(n+1)+2) := by
  let b := q*part q n
  have hb : 0<b := Nat.mul_pos (by omega) (part_pos hq n)
  have hs : r.primeFactors ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨h,?_,hb.ne'⟩
    have ht := hd.trans hr
    rw [linearSize_eq] at ht
    rcases h.dvd_mul.mp ht with hx|hx
    · exact dvd_mul_of_dvd_left (h.dvd_of_dvd_pow hx) _
    · exact dvd_mul_of_dvd_right hx _
  have hd : (∏ p∈r.primeFactors,p) ∣ b :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  refine (Nat.pow_le_pow_left (Nat.le_of_dvd hb hd) 2).trans ?_
  rw [show b=q*part q n from rfl,mul_pow,pow_add,mul_comm]
  exact Nat.mul_le_mul_right _ (part_sq q n)

#print axioms excess_bound
#print axioms radical_bound
end

end HS.AlmostSimple.FieldGeometry
