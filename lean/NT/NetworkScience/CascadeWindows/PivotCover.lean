import NT.NetworkScience.CascadeWindows.RolleSeries

open Set

namespace Watts

/-- Consecutive finite monotonicity intervals and a nonpositive final tail.
The left endpoint of the first interval is supplied separately. -/
inductive PlateauCover (b : ℕ → ℝ) : ℕ → List ℕ → Prop
  | nil {a : ℕ} (h : ∀ n ≥ a, b n ≤ 0) : PlateauCover b a []
  | cons {a k : ℕ} {ks : List ℕ} (hak : a < k) (hmono : MonotoneOn b (Set.Ico a k))
      (hrest : PlateauCover b k ks) : PlateauCover b a (k::ks)

def pivotProduct (ps : List ℕ) (n : ℕ) : ℝ :=
  (ps.map fun p => (n : ℝ)-(p : ℝ)).prod

theorem pivotProduct_append (p q : List ℕ) (n : ℕ) :
    pivotProduct (p++q) n = pivotProduct p n * pivotProduct q n := by
  simp [pivotProduct]

theorem twists_value (ps : List ℕ) (b : ℕ → ℝ) (n : ℕ) :
    twists ps b n = b n * pivotProduct ps n := by
  induction ps generalizing b with
  | nil => simp [twists,pivotProduct]
  | cons p ps ih =>
    change twists ps (twist p b) n = _
    rw [ih]
    change ((n : ℝ)-p)*b n * pivotProduct ps n = b n*(((n : ℝ)-p)*pivotProduct ps n)
    ring

/-- A positive suffix of one plateau needs just two pivots. Pivots at an
endpoint may erase that coefficient, so strict signs at pivots are unnecessary. -/
theorem plateau_pivots {b : ℕ → ℝ} {a k : ℕ} (ha : 1 ≤ a)
    (hmono : MonotoneOn b (Set.Ico a k)) (h₁ : b 1 ≤ 0) :
    ∃ ps : List ℕ, ps.length ≤ 2 ∧ 0 < pivotProduct ps 0 ∧
      (∀ n, n < a ∨ k ≤ n → 0 ≤ pivotProduct ps n) ∧
      ∀ n ∈ Set.Ico a k, b n * pivotProduct ps n ≤ 0 := by
  classical
  by_cases h : ∃ n : ℕ, n ∈ Set.Ico a k ∧ 0 < b n
  · let p := Nat.find h
    have hp : p ∈ Set.Ico a k ∧ 0 < b p := Nat.find_spec h
    have hp₂ : 2 ≤ p := by
      have hpos : 1 ≤ p := ha.trans hp.1.1
      by_contra! he
      have hpe : p = 1 := by omega
      rw [hpe] at hp
      exact (not_lt_of_ge h₁) hp.2
    have hpk := hp.1.2
    have hk₂ : 2 ≤ k := by omega
    let R (n : ℕ) : ℝ := (((n : ℝ) - ((p-1 : ℕ) : ℝ))) * (((n : ℝ) - ((k-1 : ℕ) : ℝ)))
    have hR (n : ℕ) : pivotProduct [p-1,k-1] n = R n := by simp [pivotProduct,R]
    have hbelow {n : ℕ} (hn : n < p) : 0 ≤ R n := by
      have hnp : n ≤ p-1 := by omega
      have hnk : n ≤ k-1 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr hnp)) (sub_nonpos.mpr (Nat.cast_le.mpr hnk))
    have habove {n : ℕ} (hn : k ≤ n) : 0 ≤ R n := by
      have hnp : p-1 ≤ n := by omega
      have hnk : k-1 ≤ n := by omega
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnp)) (sub_nonneg.mpr (Nat.cast_le.mpr hnk))
    refine ⟨[p-1,k-1],by simp,?_,?_,?_⟩
    · rw [hR]
      apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (Nat.cast_lt.mpr (by omega : 0 < p-1))
      · exact sub_neg.mpr (Nat.cast_lt.mpr (by omega : 0 < k-1))
    · intro n hn
      rw [hR]
      rcases hn with hn | hn
      · exact hbelow (hn.trans_le hp.1.1)
      · exact habove hn
    · intro n hn
      rw [hR]
      by_cases hnp : n < p
      · have hb : b n ≤ 0 := by
          by_contra! hpos
          exact (not_le_of_gt hnp) (Nat.find_min' h ⟨hn,hpos⟩)
        exact mul_nonpos_of_nonpos_of_nonneg hb (hbelow hnp)
      · have hpn : p ≤ n := Nat.le_of_not_gt hnp
        have hb : 0 ≤ b n := hp.2.le.trans (hmono hp.1 hn hpn)
        have hnp' : p-1 ≤ n := by omega
        have hnk : n ≤ k-1 := by have := hn.2; omega
        exact mul_nonpos_of_nonneg_of_nonpos hb <|
          mul_nonpos_of_nonneg_of_nonpos
            (sub_nonneg.mpr (Nat.cast_le.mpr hnp')) (sub_nonpos.mpr (Nat.cast_le.mpr hnk))
  · refine ⟨[],by simp,by simp [pivotProduct],?_,?_⟩
    · simp [pivotProduct]
    · intro n hn
      have hb : b n ≤ 0 := le_of_not_gt (fun hh => h ⟨n,hn,hh⟩)
      simpa [pivotProduct] using hb

theorem cover_pivots {b : ℕ → ℝ} {a : ℕ} {ks : List ℕ} (ha : 1 ≤ a)
    (cover : PlateauCover b a ks) (h₁ : b 1 ≤ 0) :
    ∃ ps : List ℕ, ps.length ≤ 2*ks.length ∧ 0 < pivotProduct ps 0 ∧
      (∀ n < a, 0 ≤ pivotProduct ps n) ∧ ∀ n ≥ a, b n * pivotProduct ps n ≤ 0 := by
  induction cover with
  | nil ht =>
    refine ⟨[],by simp,by simp [pivotProduct],by simp [pivotProduct],?_⟩
    intro n hn
    simpa [pivotProduct] using ht n hn
  | @cons a k ks hak hmono rest ih =>
    obtain ⟨ps,hps,hp₀,hpb,hpt⟩ := plateau_pivots ha hmono h₁
    obtain ⟨qs,hqs,hq₀,hqb,hqt⟩ := ih (ha.trans hak.le)
    refine ⟨ps++qs,?_,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons]; omega
    · rw [pivotProduct_append]; exact mul_pos hp₀ hq₀
    · intro n hn
      rw [pivotProduct_append]
      exact mul_nonneg (hpb n (Or.inl hn)) (hqb n (hn.trans hak))
    · intro n hn
      rw [pivotProduct_append]
      by_cases hnk : n < k
      · rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (hpt n ⟨hn,hnk⟩) (hqb n hnk)
      · have hkn : k ≤ n := Nat.le_of_not_gt hnk
        rw [mul_comm (pivotProduct ps n),← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (hqt n hkn) (hpb n (Or.inr hkn))

theorem OrderedZeros.shorten {b : ℕ → ℝ} {m n : ℕ} (h : OrderedZeros b n) (hmn : m ≤ n) :
    OrderedZeros b m := by
  obtain ⟨x,hx,hz⟩ := h
  refine ⟨fun i => x (Fin.castLE hmn i),?_ ,fun i => hz _⟩
  intro i j hij
  exact hx hij

/-- A plateau count of r gives at most 2r positive roots. It also gives a
certificate that suffices to rule out any stationary root when saturated. -/
theorem cover_root_certificate {b : ℕ → ℝ} {ks : List ℕ} (cover : PlateauCover b 1 ks)
    (h₀ : b 0 < 0) (h₁ : b 1 ≤ 0) :
    ∃ ps : List ℕ, ps.length ≤ 2*ks.length ∧
      (∀ n, twists ps b n ≤ 0) ∧ twists ps b 0 < 0 := by
  obtain ⟨ps,hlen,hp₀,_,ht⟩ := cover_pivots (by decide) cover h₁
  refine ⟨ps,hlen,?_,?_⟩
  · intro n
    rw [twists_value]
    cases n with
    | zero => exact mul_nonpos_of_nonpos_of_nonneg h₀.le hp₀.le
    | succ n => exact ht _ (by omega)
  · rw [twists_value]
    exact mul_neg_of_neg_of_pos h₀ hp₀

theorem cover_no_excess {b : ℕ → ℝ} {ks : List ℕ} (hb : ExpBound b)
    (cover : PlateauCover b 1 ks) (h₀ : b 0 < 0) (h₁ : b 1 ≤ 0) :
    ¬ OrderedZeros b (2*ks.length+1) := by
  obtain ⟨ps,hlen,hp,hp₀⟩ := cover_root_certificate cover h₀ h₁
  intro h
  exact pivot_root_bound ps hb hp hp₀ (h.shorten (Nat.add_le_add_right hlen 1))

theorem cover_saturated_not_stationary {b : ℕ → ℝ} {ks : List ℕ} (hb : ExpBound b)
    (cover : PlateauCover b 1 ks) (h₀ : b 0 < 0) (h₁ : b 1 ≤ 0) {m : ℕ}
    (hm : 2*ks.length ≤ m+1) (x : Fin (m+1) → ℝ) (hs : StrictMono x)
    (hx : ∀ i, 0 < x i ∧ expSeries b (x i) = 0) (j : Fin (m+1)) :
    expSeries (fun n => b (n+1)) (x j) ≠ 0 := by
  obtain ⟨ps,hlen,hp,hp₀⟩ := cover_root_certificate cover h₀ h₁
  intro hj
  cases ps with
  | nil =>
    exact (negative_series hb hp hp₀ (hx j).1).ne (hx j).2
  | cons p ps =>
    have hz := roll_stationary p hb x hs hx j hj
    have hn : ps.length+1 ≤ m+1 := hlen.trans hm
    exact pivot_root_bound ps (twist_bound p hb) hp hp₀ (hz.shorten hn)

#print axioms cover_no_excess
#print axioms cover_saturated_not_stationary

end Watts
