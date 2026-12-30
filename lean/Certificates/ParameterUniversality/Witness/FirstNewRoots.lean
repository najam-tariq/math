import Mathlib

namespace FeigenbaumTangency

open Function Set

/-- The literal raw return rule makes no least-period test. At a new
parameter the longer iterate may also vanish on an older period. -/
def firstNewAfter (G : ℝ→ℝ→ℝ) (c : ℝ) (period : ℕ) (prev next : ℝ) : Prop :=
  IsLeast {p | prev<p ∧ IsPeriodicPt (G p) period c} next

/-- Once the nearby principal-center classification is supplied, the
least raw return zero above a fixed local seed is the next center,
even though the raw equation includes shorter periods. No global
period-one history or monotonicity outside the local arc is used. -/
theorem exact_local_centers_are_first_raw_roots
    {G : ℝ→ℝ→ℝ} {c bStar : ℝ} {m : ℕ} (hm : 0 < m) (b : ℕ→ℝ)
    (horder : StrictMono b) (hupper : ∀ n, b n < bStar)
    (hcenter : ∀ n, minimalPeriod (G (b n)) c=m*2^n)
    (hclass : ∀ p∈Ioo (b 0) bStar, ∀ d>0, IsPeriodicPt (G p) d c → ∃ j, b j=p) :
    ∀ n, firstNewAfter G c (m*2^(n+1)) (b n) (b (n+1)) := by
  intro n
  have hd : 0 < m*2^(n+1) := by positivity
  have hnext : IsPeriodicPt (G (b (n+1))) (m*2^(n+1)) c := by
    rw [← hcenter]
    exact isPeriodicPt_minimalPeriod _ _
  refine ⟨⟨horder (Nat.lt_succ_self n),hnext⟩,?_⟩
  intro p hp
  by_contra! he
  have hlow : b 0<p := (horder.monotone (Nat.zero_le n)).trans_lt hp.1
  have hu : p<bStar := he.trans (hupper (n+1))
  obtain ⟨j,hj⟩ := hclass p ⟨hlow,hu⟩ _ hd hp.2
  have hj₁ : n<j := horder.lt_iff_lt.mp (hj ▸ hp.1)
  have hj₂ : j<n+1 := horder.lt_iff_lt.mp (hj ▸ he)
  omega

#print axioms exact_local_centers_are_first_raw_roots

end FeigenbaumTangency
