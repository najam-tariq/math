import NT.Combinatorics.MincNine.Sound
import NT.Combinatorics.MincNine.CompactNode

namespace Minc
open Finset
open scoped BigOperators

theorem packN_digit_inverse {n x : ℕ} (hx : x<4^n) :
    packN (fun j : Fin n=>x/4^j.val%4)=x := by
  induction n generalizing x with
  | zero =>
    have h : x=0 := by simpa using Nat.eq_zero_of_le_zero (show x≤0 by simpa using hx)
    subst x
    simp [packN]
  | succ n ih =>
    have ht : x/4<4^n := by
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [pow_succ] using hx)
    rw [packN_succ]
    have he : (fun j : Fin n=>x/4^j.succ.val%4)=(fun j : Fin n=>(x/4)/4^j.val%4) := by
      funext j
      rw [Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul]
    rw [he,ih ht]
    simp only [Fin.val_zero,pow_zero,Nat.div_one]
    exact Nat.mod_add_div _ _

theorem pack_digit_inverse {m : ℕ} (hm : m<4^9) : pack (digit m)=m :=
  packN_digit_inverse hm

theorem fits_pointwise (m : ℕ) (r : Row) (h : fits m r=true) (j : I) :
    r.val j≤digit m j := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases ha : r.a=j
  · simpa only [ha] using h.1.1
  by_cases hb : r.b=j
  · simpa only [hb] using h.1.2
  by_cases hc : r.c=j
  · simpa only [hc] using h.2
  simp [Row.val,ha,hb,hc]

theorem fits_of_le (m : ℕ) (r : Row) (h : ∀ j,r.val j≤digit m j) : fits m r=true := by
  simp [fits,h]

theorem digit_sub_pack {m : ℕ} {r : Row} (hm : m<4^9) (hr : fits m r=true) (j : I) :
    digit (m-r.pack) j=digit m j-r.val j := by
  let f (j : I) := digit m j-r.val j
  have hh : m=r.pack+pack f := by
    rw [←pack_row,←pack_add,←pack_digit_inverse hm]
    congr 1
    funext i
    dsimp [f]
    have hi := fits_pointwise m r hr i
    omega
  have he : m-r.pack=pack f := by omega
  rw [he]
  exact digit_packN f (fun i=>(Nat.sub_le ..).trans_lt (Nat.mod_lt _ (by decide))) j

theorem search_false_has_rows {k m : ℕ} {g : Keys} {cand chosen : List Row}
    (hk : 0<k) (hm : m<4^9) (hs : search k m g cand chosen=false) :
    ∃ rs : List Row, rs.length=k ∧ (∀ r∈rs,r∈cand) ∧
      ∀ j,balance rs j=digit m j := by
  induction k generalizing m g cand chosen with
  | zero => exact (by omega : False).elim
  | succ k ih =>
    rw [search] at hs
    obtain ⟨r,hr,hfail⟩ := List.all_eq_false.mp hs
    have ha := (List.mem_filter.mp hr).1
    by_cases hk' : k=0
    · subst k
      simp only [coreRows,if_true,List.mem_filter,beq_iff_eq] at ha
      refine ⟨[r],rfl,by simpa using ha.1,?_⟩
      intro j
      have hval : balance [r] j=r.val j := by simp [balance]
      rw [hval,←ha.2,←pack_row]
      exact (digit_packN r.val (fun j=>Nat.lt_succ_of_le (row_val_le r j)) j).symm
    · have hrFit := (List.mem_filter.mp (by simpa only [coreRows,hk',if_false] using ha :
          r∈cand.filter (fits m))).2
      obtain ⟨rs,hlen,hsub,hbal⟩ :=
        ih (show 0<k by omega) (lt_of_le_of_lt (Nat.sub_le m r.pack) hm)
          (Bool.eq_false_of_not_eq_true hfail)
      refine ⟨r::rs,by simp [hlen],?_ ,?_⟩
      · intro s hmem
        rcases List.mem_cons.mp hmem with h|h
        · subst s; simpa only [coreRows,hk',if_false,List.mem_filter] using
            (show r∈cand ∧ fits m r=true by
             simpa only [coreRows,hk',if_false,List.mem_filter] using ha) |>.1
        · have hh := (List.mem_filter.mp (hsub s h)).1
          exact (List.mem_filter.mp
            (show s∈cand.filter (fits m) by simpa only [coreRows,hk',if_false] using hh)).1
      · intro j
        rw [balance_cons,hbal,digit_sub_pack hm hrFit]
        have hv := fits_pointwise m r hrFit j
        omega

def maskedMass (mask : ℕ) (f : I→ℕ) : ℕ :=
  ∑ j, if mask.testBit j.val then f j else 0

theorem maskedMass_add (mask : ℕ) (f g : I→ℕ) :
    maskedMass mask (fun j=>f j+g j)=maskedMass mask f+maskedMass mask g := by
  unfold maskedMass
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  by_cases h : mask.testBit j.val <;> simp [h]

theorem maskedMass_balance (mask : ℕ) (rs : List Row) :
    maskedMass mask (balance rs)=(rs.map (fun r=>maskedMass mask r.val)).sum := by
  induction rs with
  | nil => simp [maskedMass,balance]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [show balance (r::rs)=(fun j=>r.val j+balance rs j) from rfl,maskedMass_add,ih]

theorem list_sum_cap_upper (k : ℕ) (xs : List ℕ) (hall : ∀ x∈xs,x≤k) :
    xs.sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := hall x List.mem_cons_self
    have h₂ := ih (fun y h=>hall y (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem list_sum_cap_lower (k : ℕ) (xs : List ℕ) (hall : ∀ x∈xs,k≤x) :
    xs.length*k≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := hall x List.mem_cons_self
    have h₂ := ih (fun y h=>hall y (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

structure Cut where
  cols : ℕ
  cap : ℕ
  upper : Bool

def Node.cutCheck (s : Node) (c : Cut) : Bool :=
  decide (s.left>0) && decide (s.quota<4^9) &&
  let d := maskedMass c.cols (digit s.quota)
  let active := s.candidates.filter (fits s.quota)
  if c.upper then
    decide (s.left*c.cap<d) && active.all (fun r=>decide (maskedMass c.cols r.val≤c.cap))
  else
    decide (d<s.left*c.cap) && active.all (fun r=>decide (c.cap≤maskedMass c.cols r.val))

theorem Node.run_of_cut (s : Node) (c : Cut) (h : s.cutCheck c=true) : s.run=true := by
  unfold Node.cutCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hm⟩,hc⟩ := h
  by_contra! hr
  have hr' : search s.left s.quota s.keys s.candidates s.chosen=false :=
    Bool.eq_false_of_not_eq_true hr
  obtain ⟨rs,hlen,hsub,hbal⟩ := search_false_has_rows hk hm hr'
  let xs := rs.map (fun r=>maskedMass c.cols r.val)
  have hlen' : xs.length=s.left := by simpa [xs] using hlen
  have he : maskedMass c.cols (digit s.quota)=xs.sum := by
    rw [←show balance rs=digit s.quota from funext hbal,maskedMass_balance]
  have hact (r : Row) (h : r∈rs) : r∈s.candidates.filter (fits s.quota) := by
    refine List.mem_filter.mpr ⟨hsub r h,fits_of_le _ _ (fun j=>?_ )⟩
    rw [←hbal]
    exact row_val_le_balance h j
  cases hu : c.upper with
  | false =>
    simp only [hu,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hl : xs.length*c.cap≤xs.sum := by
      apply list_sum_cap_lower
      intro x hx
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hx
      exact he ▸ (decide_eq_true_eq.mp (List.all_eq_true.mp hc.2 r (hact r hr)))
    rw [hlen',←he] at hl
    exact (not_le_of_gt hc.1) hl
  | true =>
    simp only [hu,if_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hl : xs.sum≤xs.length*c.cap := by
      apply list_sum_cap_upper
      intro x hx
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hx
      exact he ▸ (decide_eq_true_eq.mp (List.all_eq_true.mp hc.2 r (hact r hr)))
    rw [hlen',←he] at hl
    exact (not_le_of_gt hc.1) hl

end Minc
