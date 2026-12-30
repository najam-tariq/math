module

public import Witness.FieldDualBasis

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable {f : MulAut (PSL(n,K))} {c : Fin n → Fin n → K → K}

theorem gen_inj (i j : Fin n) (h : i≠j) : Function.Injective (gen (K:=K) i j h) := by
  intro a b he
  by_contra hn
  apply gen_ne i j h (sub_ne_zero.mpr hn)
  rw [sub_eq_add_neg,gen_add,he,←gen_add,add_neg_cancel,zero_gen]

def Coeff (f : MulAut (PSL(n,K))) (c : Fin n → Fin n → K → K) : Prop :=
  ∀ i j (h : i≠j) t, f (gen i j h t)=gen i j h (c i j t)

theorem Preserves.coeff (hf : Preserves f) : ∃ c, Coeff f c := by
  have he (i j : Fin n) (t : K) : ∃ d, ∀ h : i≠j, f (gen i j h t)=gen i j h d := by
    by_cases h : i=j
    · exact ⟨0,fun h' => (h' h).elim⟩
    obtain ⟨d,hd⟩ := hf i j h t
    exact ⟨d,fun _ => hd⟩
  choose c hc using he
  exact ⟨c,fun i j h t => hc i j t h⟩

theorem Coeff.nz (h : Coeff f c) {i j : Fin n} (hij : i≠j) {t : K} (ht : t≠0) :
    c i j t ≠ 0 := by
  intro he
  have hh := h i j hij t
  rw [he,zero_gen] at hh
  exact gen_ne i j hij ht (f.injective (hh.trans (map_one f).symm))

theorem Coeff.add (h : Coeff f c) {i j : Fin n} (hij : i≠j) (t s : K) :
    c i j (t+s)=c i j t+c i j s := by
  apply gen_inj i j hij
  rw [←h,gen_add,map_mul,h,h,gen_add]

theorem Coeff.step (h : Coeff f c) {i j k : Fin n}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (t s : K) :
    c i k (t*s)=c i j t*c j k s := by
  have he := congrArg f (adjacent i j k hij hik hjk t s)
  simp only [map_mul,h i j hij,h i k hik,h j k hjk] at he
  rw [adjacent _ _ _ hij hik hjk] at he
  exact gen_inj i k hik (mul_right_cancel he.symm)

theorem Coeff.weights (h : Coeff f c) (hn : 3≤n) :
    ∃ d : Fin n → K, (∀ i, d i≠0) ∧ ∀ i j, i≠j → c i j 1*d j=d i := by
  classical
  let o := lo hn
  let d := fun i => if i=o then 1 else c i o 1
  refine ⟨d,fun i => ?_,fun i j hij => ?_⟩
  · by_cases hi : i=o
    · simp [d,hi]
    · simpa [d,hi] using h.nz hi one_ne_zero
  by_cases hj : j=o
  · subst j
    simp [d,hij]
  by_cases hi : i=o
  · obtain ⟨k,hik,hkj⟩ := field_third hn i j
    have he := h.step hij hik hkj.symm 1 1
    have he' := h.step hij.symm hkj.symm hik 1 1
    rw [one_mul] at he'
    rw [one_mul,he',←mul_assoc] at he
    have hp : c i j 1*c j i 1=1 :=
      mul_right_cancel₀ (h.nz hik one_ne_zero) (he.symm.trans (one_mul _).symm)
    subst i
    simpa [d,hj] using hp
  simp [d,hi,hj,←h.step hij hi hj]

def ratio (c : Fin n → Fin n → K → K) (i j : Fin n) (t : K) := c i j t / c i j 1

theorem Coeff.ratios (h : Coeff f c) (hn : 3≤n) :
    ∃ σ : K → K, ∀ i j, i≠j → ratio c i j=σ := by
  have row (i j k : Fin n) (hij : i≠j) (hik : i≠k) : ratio c i j=ratio c i k := by
    by_cases hjk : j=k
    · rw [hjk]
    funext t
    have he := h.step hij hik hjk t 1
    have he' := h.step hij hik hjk 1 1
    rw [mul_one] at he
    rw [mul_one] at he'
    rw [ratio,ratio,he,he',mul_div_mul_right _ _ (h.nz hjk one_ne_zero)]
  have cols (i j k : Fin n) (hik : i≠k) (hjk : j≠k) : ratio c i k=ratio c j k := by
    by_cases hij : i=j
    · rw [hij]
    funext t
    have he := h.step hij hik hjk 1 t
    have he' := h.step hij hik hjk 1 1
    rw [one_mul] at he
    rw [one_mul] at he'
    rw [ratio,ratio,he,he',mul_div_mul_left _ _ (h.nz hij one_ne_zero)]
  refine ⟨ratio c (lo hn) (hi hn),fun i j hij => ?_⟩
  obtain ⟨k,hik,hkl⟩ := field_third hn i (lo hn)
  exact (row _ _ _ hij hik).trans ((cols _ _ _ hik hkl.symm).trans (row _ _ _ hkl.symm (ends hn).ne))

theorem Coeff.form [Finite K] (h : Coeff f c) (hn : 3≤n) :
    ∃ (d : Fin n → K) (σ : K ≃+* K), (∀ i, d i≠0) ∧
      ∀ i j, i≠j → ∀ t, c i j t=d i*(σ t)*(d j)⁻¹ := by
  obtain ⟨d,hd,hc⟩ := h.weights hn
  obtain ⟨s,hs⟩ := h.ratios hn
  let i := lo hn
  let k := hi hn
  have hik : i≠k := (ends hn).ne
  have hinj : Function.Injective s := by
    intro x y he
    rw [←hs i k hik,ratio,ratio] at he
    have ht := (div_left_inj' (h.nz hik one_ne_zero)).mp he
    exact gen_inj i k hik (f.injective (by rw [h i k hik,h i k hik,ht]))
  have hadd (x y : K) : s (x+y)=s x+s y := by
    rw [←hs i k hik,ratio,ratio,ratio,h.add hik,add_div]
  have hmul (x y : K) : s (x*y)=s x*s y := by
    obtain ⟨j,hij,hjk⟩ := field_third hn i k
    have he := h.step hij hik hjk 1 1
    rw [one_mul] at he
    have ha := congrFun (hs i j hij) x
    have hb := congrFun (hs j k hjk) y
    have ht := congrFun (hs i k hik) (x*y)
    rw [←ht,←ha,←hb,ratio,ratio,ratio,h.step hij hik hjk,he,div_mul_div_comm]
  let σ : K ≃+* K := { Equiv.ofBijective s ((Nat.bijective_iff_injective_and_card s).mpr
    ⟨hinj,rfl⟩) with map_mul' := hmul, map_add' := hadd }
  refine ⟨d,σ,hd,fun l j hlj t => ?_⟩
  have ht : c l j t/c l j 1=σ t := congrFun (hs _ _ hlj) t
  rw [(div_eq_iff (h.nz hlj one_ne_zero)).mp ht,←hc _ _ hlj]
  field_simp [hd]

#print axioms Coeff.form
#print axioms Coeff.weights
#print axioms Coeff.ratios

end HS.AlmostSimple.FieldGeometry
