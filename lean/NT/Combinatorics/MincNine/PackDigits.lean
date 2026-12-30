import NT.Combinatorics.MincNine.Packing

namespace Minc
open Finset
open scoped BigOperators

def tallyPow (B : ℕ) (xs : List ℕ) : ℕ := (xs.map (B^·)).sum

def packGen (B : ℕ) {n : ℕ} (f : Fin n→ℕ) : ℕ := ∑ i,f i*B^i.val

theorem packGen_succ (B : ℕ) {n : ℕ} (f : Fin (n+1)→ℕ) :
    packGen B f=f 0+B*packGen B (fun j=>f j.succ) := by
  simp only [packGen,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem packGen_digit {B n : ℕ} (hB : 0<B) (f : Fin n→ℕ) (hf : ∀ j,f j<B) (j : Fin n) :
    (packGen B f/B^j.val)%B=f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    revert j
    refine Fin.cases ?_ (fun j=> ?_)
    · simp [packGen_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
    · rw [packGen_succ,Fin.val_succ,pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (fun t=>f t.succ) (fun t=>hf t.succ) j

theorem tallyPow_counts (B n : ℕ) (xs : List ℕ) (hx : ∀ x∈xs,x<n) :
    tallyPow B xs=packGen B (fun j : Fin n=>xs.count j.val) := by
  induction xs with
  | nil => simp [tallyPow,packGen]
  | cons a xs ih =>
    have ha := hx a List.mem_cons_self
    have ht (x : ℕ) (h : x∈xs) := hx x (List.mem_cons_of_mem _ h)
    rw [tallyPow,List.map_cons,List.sum_cons,show (xs.map (B^·)).sum=tallyPow B xs from rfl,ih ht]
    simp only [packGen,List.count_cons,beq_iff_eq,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
    have hAdd : (∑ j : Fin n, if a=j.val then B^j.val else 0)=B^a := by
      let ai : Fin n := ⟨a,ha⟩
      rw [Finset.sum_eq_single ai]
      · simp [ai]
      · intro j _ hj
        apply if_neg
        intro h
        exact hj (Fin.ext h.symm)
      · simp
    rw [hAdd,Nat.add_comm]

theorem tallyPow_digit {B n : ℕ} (hB : 0<B) (xs : List ℕ)
    (hx : ∀ x∈xs,x<n) (hL : xs.length<B) (i : Fin n) :
    (tallyPow B xs/B^i.val)%B=xs.count i.val := by
  rw [tallyPow_counts _ _ _ hx]
  exact packGen_digit hB _ (fun _=>(List.count_le_length ..).trans_lt hL) _

theorem tallyPow_map_add (B i : ℕ) (ys : List ℕ) :
    tallyPow B (ys.map (i+·))=B^i*tallyPow B ys := by
  induction ys with
  | nil => simp [tallyPow]
  | cons y ys ih =>
    simp only [List.map_cons,tallyPow,List.sum_cons] at ih ⊢
    rw [pow_add,mul_add,ih]

theorem tallyPow_mul (B : ℕ) (xs ys : List ℕ) :
    tallyPow B xs*tallyPow B ys=tallyPow B (xs.flatMap fun i=>ys.map (i+·)) := by
  induction xs with
  | nil => simp [tallyPow]
  | cons a xs ih =>
    simp only [tallyPow,List.map_cons,List.sum_cons,add_mul,List.flatMap_cons,
      List.map_append,List.sum_append]
    rw [show ((ys.map (a+·)).map (B^·)).sum=tallyPow B (ys.map (a+·)) from rfl,tallyPow_map_add]
    have := ih
    unfold tallyPow at this ⊢
    rw [this]

end Minc
