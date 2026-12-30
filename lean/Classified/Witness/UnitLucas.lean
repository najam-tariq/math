module

public import Witness.UnitModular
public import Witness.BinaryPrefix

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open BinaryGeometry

structure Lucas where
  p : ℕ
  generator : ℕ
  factors : List ℕ

def listed (table : List Lucas) (p : ℕ) : Bool :=
  if p<1000000 then fastPrime p else decide (p∈table.map Lucas.p)

def Lucas.test (a : Lucas) (table : List Lucas) : Bool :=
  decide (1<a.p) && decide (a.factors.prod=a.p-1) &&
    decide (value a.p a.generator (a.p-1)=1) &&
    a.factors.all (fun l => decide (l<a.p) && listed table l &&
      decide (value a.p a.generator ((a.p-1)/l)≠1))

theorem prime_factor {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hf : ∀ l∈fs, Nat.Prime l) (hd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hf x (by simp))).mp h))
    exact List.mem_cons.mpr (Or.inr (ih (fun l hl => hf l (List.mem_cons_of_mem _ hl)) h))

theorem listed_prime (table : List Lucas) (ht : table.all (fun a => a.test table)=true)
    (p : ℕ) (hp : listed table p=true) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    unfold listed at hp
    split at hp
    · exact fastPrime_sound _ hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (of_decide_eq_true hp)
    have h := List.all_eq_true.mp ht a ha
    simp only [Lucas.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨hm,hf⟩,he⟩,hs⟩ := h
    apply lucas_primality _ (a.generator : ZMod a.p) ((value_spec _ _ _ hm).mp he)
    intro l hl hd
    have hx := prime_factor hl a.factors
      (fun y hy => ih y (hs y hy).1.1 (hs y hy).1.2) (hf.symm ▸ hd)
    exact fun e => (hs l hx).2 ((value_spec _ _ _ hm).mpr e)

#print axioms listed_prime

end
end HS.AlmostSimple.Hermitian
