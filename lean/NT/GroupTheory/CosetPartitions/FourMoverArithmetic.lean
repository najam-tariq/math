import Mathlib

namespace HS.Fibres

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
private theorem saturated {A : Finset I} {f : I → ℕ} {k n S : ℕ}
    (hS : 0 < S) (hc : A.card ≤ n) (ht : k * (∑ j ∈ A, f j) = n*S)
    (hb : ∀ j ∈ A, k * f j ≤ S) :
    A.card = n ∧ ∀ j ∈ A, k * f j = S := by
  have hs := Finset.sum_le_sum (s := A) hb
  rw [← Finset.mul_sum, ht, Finset.sum_const, nsmul_eq_mul] at hs
  have he := le_antisymm hc (Nat.le_of_mul_le_mul_right hs hS)
  refine ⟨he, fun j hj => ?_⟩
  apply le_antisymm (hb j hj)
  by_contra! hn
  have hlt := Finset.sum_lt_sum (s := A) hb ⟨j, hj, hn⟩
  rw [← Finset.mul_sum, ht, Finset.sum_const, nsmul_eq_mul, he] at hlt
  exact (lt_irrefl _ hlt)

private theorem divisor_at_least {d S k : ℕ} (hpos : 0 < S)
    (hlt : d < S) (hd : d ∣ S)
    (hsmall : ∀ j, 2 ≤ j → j < k → j*d ≠ S) : k*d ≤ S := by
  obtain ⟨m, hm⟩ := hd
  have hm2 : 2 ≤ m := by
    by_contra! hn
    interval_cases m <;> simp_all
  have hk : k ≤ m := by
    by_contra! hn
    exact hsmall m hm2 hn ((mul_comm _ _).trans hm.symm)
  rw [hm, mul_comm k]
  exact Nat.mul_le_mul_left _ hk

private theorem strict_multiple_lt_three {a b : ℕ} (_ha : 0 < a) (hb : 0 < b)
    (hd : a ∣ b) (hlt : b < 3*a) : b = a ∨ b = 2*a := by
  obtain ⟨m, rfl⟩ := hd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hb
  have hm3 : m < 3 := by
    by_contra! hn
    have h := Nat.mul_le_mul_left a hn
    rw [mul_comm a 3] at h
    omega
  interval_cases m <;> simp_all [mul_comm]

private theorem strict_multiple_lt_four {a b : ℕ} (_ha : 0 < a) (hb : 0 < b)
    (hd : a ∣ b) (hlt : b < 4*a) : b = a ∨ b = 2*a ∨ b = 3*a := by
  obtain ⟨m, rfl⟩ := hd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hb
  have hm4 : m < 4 := by
    by_contra! hn
    have h := Nat.mul_le_mul_left a hn
    rw [mul_comm a 4] at h
    omega
  interval_cases m <;> simp_all [mul_comm]

private theorem strict_multiple_lt_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : a ∣ b) (hlt : b < 2*a) : b = a := by
  rcases strict_multiple_lt_three ha hb hd (show b < 3*a by omega) with h | h <;> omega

private theorem last_flow_impossible {s : ℕ} (hs : 0 < s) : ¬ 3*s ∣ 4*s := by
  rintro ⟨k,hk⟩
  have h : 4*s = (3*k)*s := by rw [hk]; ring
  have hh := Nat.eq_of_mul_eq_mul_right hs h
  omega

/-- A four-cell transport table of the kind induced by one common
right translation is impossible. The geometric input forbids a half
and a third in one row. A full column cannot receive a second piece. -/
theorem five_of_displacement_table
    (M : Finset I) (size : I → ℕ) (flow : I → I → ℕ)
    (parts : ∀ i ∈ M, ∑ j ∈ M, flow i j = size i)
    (pos : ∀ i ∈ M, 0 < size i) (distinct : Function.Injective size)
    (diagonal : ∀ i ∈ M, flow i i = 0)
    (orders : ∀ i ∈ M, ∀ j ∈ M, 0 < flow i j → flow i j ∣ size i ∧ flow i j ∣ size j)
    (no_half_third : ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ M, j ≠ k →
      2*flow i j = size i → 3*flow i k = size i → False)
    (full : ∀ i ∈ M, ∀ k ∈ M, ∀ j ∈ M, i ≠ k → flow i j = size j → flow k j = 0) :
    M.Nonempty → 5 ≤ M.card := by
  intro hM
  by_contra! hsmall
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image M size hM
  let S := size i
  let N := M.erase i
  have hS : 0 < S := pos i hi
  have hN : N.card ≤ 3 := by
    dsimp [N]
    rw [Finset.card_erase_of_mem hi]
    omega
  have hSum : ∑ j ∈ N, flow i j = S := by
    have h := Finset.sum_erase_add M (flow i) hi
    rwa [diagonal i hi, add_zero, parts i hi] at h
  have hm (j) (hj : j ∈ N) : j ∈ M := (Finset.mem_erase.mp hj).2
  have hstrict (j) (hj : j ∈ N) : size j < S :=
    (hmax j (hm j hj)).lt_of_ne fun h => (Finset.mem_erase.mp hj).1 (distinct h)
  have hdiv (j) (hj : j ∈ N) (hp : 0 < flow i j) :
      flow i j ∣ S ∧ flow i j ∣ size j := orders i hi j (hm j hj) hp
  have hflt (j) (hj : j ∈ N) (hp : 0 < flow i j) : flow i j < S :=
    (Nat.le_of_dvd (pos j (hm j hj)) (hdiv j hj hp).2).trans_lt (hstrict j hj)
  by_cases hhalf : ∃ j ∈ N, 2*flow i j = S
  · obtain ⟨j, hj, hj2⟩ := hhalf
    have hpj : 0 < flow i j := by omega
    have hsizej : size j = flow i j :=
      strict_multiple_lt_two hpj (pos _ (hm _ hj)) (hdiv _ hj hpj).2 (by rw [hj2]; exact hstrict _ hj)
    let P := N.erase j
    have hP : P.card ≤ 2 := by
      dsimp [P]
      rw [Finset.card_erase_of_mem hj]
      omega
    have hpsum : (∑ l ∈ P, flow i l) + flow i j = S :=
      (Finset.sum_erase_add N (flow i) hj).trans hSum
    have hPb (l) (hl : l ∈ P) : 4*flow i l ≤ S := by
      obtain ⟨hne, hlN⟩ := Finset.mem_erase.mp hl
      by_cases hz : flow i l = 0
      · simp [hz]
      have hpl := Nat.pos_of_ne_zero hz
      apply divisor_at_least hS (hflt l hlN hpl) (hdiv l hlN hpl).1
      intro n hn2 hn4 he
      interval_cases n
      · have hsl := strict_multiple_lt_two hpl (pos _ (hm _ hlN)) (hdiv _ hlN hpl).2
          (by rw [he]; exact hstrict _ hlN)
        apply hne (distinct _)
        omega
      · exact no_half_third i hi j (hm _ hj) l (hm _ hlN) hne.symm hj2 he
    obtain ⟨hP2, hquarters⟩ := saturated hS hP (by omega : 4 * (∑ l ∈ P, flow i l) = 2*S) hPb
    obtain ⟨k, l, hkl, heP⟩ := Finset.card_eq_two.mp hP2
    have hkP : k ∈ P := by simp [heP]
    have hlP : l ∈ P := by simp [heP]
    have hmk := hm k (Finset.mem_erase.mp hkP).2
    have hml := hm l (Finset.mem_erase.mp hlP).2
    let s := flow i k
    have hk4 : 4*s = S := hquarters k hkP
    have hl4 := hquarters l hlP
    have hs : 0 < s := by omega
    have hq (u) (hu : u ∈ P) : flow i u = s := by have he := hquarters u hu; omega
    have hjSize : size j = 2*s := by omega
    have hchoices (u) (hu : u ∈ P) : size u = s ∨ size u = 3*s := by
      have huN := (Finset.mem_erase.mp hu).2
      have hup : 0 < flow i u := (hq u hu).symm ▸ hs
      have hd := (hdiv u huN hup).2
      rw [hq u hu] at hd
      rcases strict_multiple_lt_four hs (pos _ (hm _ huN)) hd
          (hk4 ▸ hstrict _ huN) with h | h | h
      · exact Or.inl h
      · exact ((Finset.mem_erase.mp hu).1 (distinct (h.trans hjSize.symm))).elim
      · exact Or.inr h
    have impossible (u v : I) (hu : u ∈ P) (hv : v ∈ P)
        (he : P = {u,v}) (h1 : size u = s) (h3 : size v = 3*s) : False := by
      have huN := (Finset.mem_erase.mp hu).2
      have hvN := (Finset.mem_erase.mp hv).2
      have hvM := hm _ hvN
      have hvi : v ≠ i := (Finset.mem_erase.mp hvN).1
      have hfullj := full i hi v hvM j (hm _ hj) hvi.symm hsizej.symm
      have hfullu := full i hi v hvM u (hm _ huN) hvi.symm ((hq _ hu).trans h1.symm)
      have hflow : flow v i = size v := by
        rw [← parts v hvM]
        symm
        apply Finset.sum_eq_single_of_mem i hi
        intro z hz hzi
        by_cases hzj : z = j
        · simpa [hzj] using hfullj
        have hzP : z ∈ P := Finset.mem_erase.mpr ⟨hzj, Finset.mem_erase.mpr ⟨hzi,hz⟩⟩
        rw [he, Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with hzu | hzv
        · rw [hzu]; exact hfullu
        · rw [hzv]; exact diagonal v hvM
      have hp : 0 < flow v i := hflow.symm ▸ pos v hvM
      have hd := (orders v hvM i hi hp).2
      rw [hflow, h3] at hd
      change 3*s ∣ S at hd
      rw [← hk4] at hd
      exact last_flow_impossible hs hd
    rcases hchoices k hkP with hk1 | hk3 <;> rcases hchoices l hlP with hl1 | hl3
    · exact hkl (distinct (hk1.trans hl1.symm))
    · exact impossible k l hkP hlP heP hk1 hl3
    · exact impossible l k hlP hkP (by rw [heP, Finset.pair_comm]) hl1 hk3
    · exact hkl (distinct (hk3.trans hl3.symm))
  · have hb (j) (hj : j ∈ N) : 3*flow i j ≤ S := by
      by_cases hz : flow i j = 0
      · simp [hz]
      have hp := Nat.pos_of_ne_zero hz
      apply divisor_at_least hS (hflt _ hj hp) (hdiv _ hj hp).1
      intro n hn2 hn3 he
      have : n = 2 := by omega
      exact hhalf ⟨j,hj,this ▸ he⟩
    obtain ⟨hc, he⟩ := saturated hS hN (by rw [hSum] : 3 * (∑ j ∈ N, flow i j) = 3*S) hb
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
    let s := flow i j
    have hs3 : 3*s = S := he j hj
    have hs : 0 < s := by omega
    have hsubset : N.image size ⊆ ({s,2*s} : Finset ℕ) := by
      intro v hv
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      have hq : flow i l = s := by have h := he l hl; omega
      have hp : 0 < flow i l := hq.symm ▸ hs
      have hd := (hdiv _ hl hp).2
      rw [hq] at hd
      have h := strict_multiple_lt_three hs (pos _ (hm _ hl)) hd (hs3 ▸ hstrict _ hl)
      simpa using h
    have hn := Finset.card_le_card hsubset
    rw [Finset.card_image_of_injective _ distinct, hc] at hn
    have hb' := Finset.card_insert_le (a := s) ({2*s} : Finset ℕ)
    rw [Finset.card_singleton] at hb'
    omega

#print axioms five_of_displacement_table

end HS.Fibres
