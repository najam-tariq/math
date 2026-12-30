import NT.NetworkScience.CascadeWindows.Series

open Finset Set
open scoped BigOperators Topology Nat

namespace Watts

/-- Multiply a Maclaurin coefficient by (n-p). On the positive axis this
corresponds to taking the derivative after division by the monomial x^p. -/
def twist (p : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ)-p)*b n

theorem twist_bound (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) : ExpBound (twist p b) :=
  expBound_mul (expBound_sub expBound_nat (expBound_const p)) hb

theorem twist_series (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) (x : ℝ) :
    expSeries (twist p b) x = x * expSeries (fun n => b (n+1)) x - (p : ℝ)*expSeries b x := by
  change expSeries (fun n => ((n : ℝ)-(p : ℝ))*b n) x = _
  simp only [sub_mul]
  rw [expSeries_sub (expBound_mul_nat hb) (expBound_mul_const hb _),
    expSeries_mul_nat hb, expSeries_const_mul]

theorem hasDerivAt_twist (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y^(-(p : ℤ))*expSeries b y)
      (x^(-(p : ℤ)-1) * expSeries (twist p b) x) x := by
  have h := (hasDerivAt_zpow (-(p : ℤ)) x (Or.inl hx.ne')).mul (hasDerivAt_expSeries hb x)
  convert h using 1
  have hp : x^(-(p : ℤ)) = x^(-(p : ℤ)-1)*x := by
    calc
      _ = x^(-(p : ℤ)-1+1) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ hx.ne',zpow_one]
  rw [twist_series p hb, hp]
  push_cast
  ring

theorem zero_in_gap (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hxz : expSeries b x = 0) (hyz : expSeries b y = 0) :
    ∃ t ∈ Ioo x y, expSeries (twist p b) t = 0 := by
  let q (t : ℝ) := t^(-(p : ℤ))*expSeries b t
  have hcont : ContinuousOn q (Icc x y) :=
    fun t ht => (hasDerivAt_twist p hb (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  have he : q x = q y := by simp [q,hxz,hyz]
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_zero hxy hcont he
    (fun t ht => hasDerivAt_twist p hb (hx.trans ht.1))
  exact ⟨t,ht,(mul_eq_zero.mp hd).resolve_left (zpow_ne_zero _ (hx.trans ht.1).ne')⟩

def OrderedZeros (b : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, 0 < x i ∧ expSeries b (x i) = 0

theorem orderedZeros_of_finite {b : ℕ → ℝ} {n : ℕ} (s : Finset ℝ) (hn : n ≤ s.card)
    (hz : ∀ x ∈ s, 0 < x ∧ expSeries b x = 0) : OrderedZeros b n := by
  exact ⟨s.orderEmbOfCardLe hn, (s.orderEmbOfCardLe hn).strictMono,
    fun i => hz _ (s.orderEmbOfCardLe_mem hn i)⟩

theorem roll (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) {n : ℕ}
    (h : OrderedZeros b (n+1)) : OrderedZeros (twist p b) n := by
  obtain ⟨x,hmono,hx⟩ := h
  have hgap (i : Fin n) : ∃ t ∈ Ioo (x i.castSucc) (x i.succ), expSeries (twist p b) t = 0 :=
    zero_in_gap p hb (hx i.castSucc).1 (hmono (by exact i.castSucc_lt_succ))
      (hx i.castSucc).2 (hx i.succ).2
  choose t ht he using hgap
  refine ⟨t,?_,fun i => ⟨(hx i.castSucc).1.trans (ht i).1,he i⟩⟩
  intro i j hij
  have hc : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact (ht i).2.trans_le ((hmono.monotone hc).trans (ht j).1.le)

/-- If a root in the supplied list is stationary, its quotient derivative
is zero at that root as well as at all the distinct Rolle points. -/
theorem roll_stationary (p : ℕ) {b : ℕ → ℝ} (hb : ExpBound b) {n : ℕ}
    (x : Fin (n+1) → ℝ) (hm : StrictMono x) (hx : ∀ i, 0 < x i ∧ expSeries b (x i) = 0)
    (j : Fin (n+1)) (hd : expSeries (fun i => b (i+1)) (x j) = 0) :
    OrderedZeros (twist p b) (n+1) := by
  classical
  have hgap (i : Fin n) : ∃ t ∈ Ioo (x i.castSucc) (x i.succ), expSeries (twist p b) t = 0 :=
    zero_in_gap p hb (hx i.castSucc).1 (hm i.castSucc_lt_succ)
      (hx i.castSucc).2 (hx i.succ).2
  choose t ht he using hgap
  have hm' : StrictMono t := by
    intro a c h
    have hc : a.succ ≤ c.castSucc := by
      change a.val+1 ≤ c.val
      exact Nat.succ_le_of_lt h
    exact (ht a).2.trans_le ((hm.monotone hc).trans (ht c).1.le)
  have hn (i : Fin n) : t i ≠ x j := by
    have hj : j ≤ i.castSucc ∨ i.succ ≤ j := by
      change j.val ≤ i.val ∨ i.val+1 ≤ j.val
      omega
    rcases hj with h | h
    · exact ne_of_gt ((hm.monotone h).trans_lt (ht i).1)
    · exact ne_of_lt ((ht i).2.trans_le (hm.monotone h))
  let s := Finset.univ.image t
  have hns : x j ∉ s := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hn i hi
  have hcard : (insert (x j) s).card = n+1 := by
    rw [card_insert_of_notMem hns, card_image_of_injective _ hm'.injective,card_univ,Fintype.card_fin]
  apply orderedZeros_of_finite (insert (x j) s) hcard.ge
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | h
  · exact ⟨(hx j).1,by rw [twist_series p hb,hd,(hx j).2]; ring⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hx i.castSucc).1.trans (ht i).1,he i⟩

theorem negative_series {b : ℕ → ℝ} (hb : ExpBound b) (h : ∀ n, b n ≤ 0) (h₀ : b 0 < 0)
    {x : ℝ} (hx : 0 < x) : expSeries b x < 0 := by
  unfold expSeries
  rw [← (summable_expSeries hb x).sum_add_tsum_nat_add 1]
  have htail : (∑' n : ℕ, b (n+1)*(x^(n+1)/((n+1)! : ℝ))) ≤ 0 :=
    tsum_nonpos fun n => mul_nonpos_of_nonpos_of_nonneg (h _) (by positivity)
  simpa using add_neg_of_neg_of_nonpos h₀ htail

/-- A certificate for any finite sequence of coefficient sign changes:
give a pivot for each Rolle step and check that the final series has
nonpositive coefficients and a strictly negative constant term. -/
def twists (pivots : List ℕ) (b : ℕ → ℝ) : ℕ → ℝ :=
  pivots.foldl (fun c p => twist p c) b

theorem twists_bound (pivots : List ℕ) {b : ℕ → ℝ} (hb : ExpBound b) :
    ExpBound (twists pivots b) := by
  induction pivots generalizing b with
  | nil => exact hb
  | cons p ps ih => exact ih (twist_bound p hb)

theorem roll_twists (pivots : List ℕ) {b : ℕ → ℝ} (hb : ExpBound b) {n : ℕ}
    (h : OrderedZeros b (n + pivots.length)) : OrderedZeros (twists pivots b) n := by
  induction pivots generalizing b with
  | nil => exact h
  | cons p ps ih =>
    exact ih (twist_bound p hb) (roll p hb (n := n+ps.length) h)

theorem pivot_root_bound (pivots : List ℕ) {b : ℕ → ℝ} (hb : ExpBound b)
    (hh : ∀ n, twists pivots b n ≤ 0) (h₀ : twists pivots b 0 < 0) :
    ¬ OrderedZeros b (pivots.length+1) := by
  intro h
  rw [Nat.add_comm] at h
  obtain ⟨x,_,hx⟩ := roll_twists pivots hb h
  exact (negative_series (twists_bound pivots hb) hh h₀ (hx 0).1).ne (hx 0).2

#print axioms pivot_root_bound

#print axioms roll
#print axioms roll_stationary

end Watts
