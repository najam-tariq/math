import NT.NumberTheory.CoprimeProducts.PrimeCoordinates
import NT.NumberTheory.CoprimeProducts.PrimeTower

namespace McNewSetty

open Finset

variable {n : ℕ} [NeZero n]

instance (p : Primes n) : NeZero p.val := ⟨(prime_at p).ne_zero⟩

abbrev PureIndex (n : ℕ) := Σ p : Primes n, Fin (height n p)

def pureDivisor (i : PureIndex n) : ActiveDivisor n :=
  ⟨i.1.val^(i.2.val+1), mem_activeDivisors_iff.mpr
    ⟨(one_lt_pow' (prime_at i.1).one_lt (Nat.succ_ne_zero _)).ne',
      (pow_dvd_pow i.1.val (Nat.succ_le_of_lt i.2.isLt)).trans (primeMod_dvd i.1),
      NeZero.ne n⟩⟩

theorem pureDivisor_injective : Function.Injective (pureDivisor (n:=n)) := by
  intro i j h
  obtain ⟨p,k⟩ := i
  obtain ⟨q,l⟩ := j
  have he : p.val^(k.val+1)=q.val^(l.val+1) := congrArg Subtype.val h
  have hp : p.val=q.val := (Nat.prime_dvd_prime_iff_eq (prime_at p) (prime_at q)).mp
    ((prime_at p).dvd_of_dvd_pow (he ▸ dvd_pow_self _ (Nat.succ_ne_zero _)))
  have hpq : p=q := Subtype.ext hp
  subst q
  have hk : k.val+1=l.val+1 := Nat.pow_right_injective (prime_at p).two_le he
  have hkl : k=l := Fin.ext (by omega)
  rw [hkl]

/-- The chosen pure class is controlled by just its own prime coordinate. -/
theorem pureFiber_mem (i : PureIndex n) (r x : ZMod n) :
    x∈chosenFiber (pureDivisor i) r ↔
      primeProjection i.1 x ∈ towerFiber i.1.val (height n i.1)
        (fun _ => primeProjection i.1 r) i.2.val := by
  rw [chosenFiber,mem_residueFiber,
    (mem_towerFiber i.1.val (height n i.1) (fun _ => primeProjection i.1 r) i.2.isLt
      (primeProjection i.1 x))]
  let f := ZMod.castHom (pow_dvd_pow i.1.val (Nat.succ_le_of_lt i.2.isLt))
     (ZMod (i.1.val^(i.2.val+1)))
  change _ ↔ (f.comp (primeProjection i.1)) x=(f.comp (primeProjection i.1)) r
  rw [RingHom.ext_zmod (f.comp (primeProjection i.1))
      (ZMod.castHom (pureDivisor i).dvd (ZMod (pureDivisor i).val))]
  rfl

abbrev Towers (n : ℕ) := ∀ p : Primes n, ℕ → ZMod (primeMod n p)

def initialTowers (c : CoverSystem n) : Towers n := fun p j =>
  if h : j<height n p then primeProjection p (c (pureDivisor ⟨p,⟨j,h⟩⟩)) else 0

theorem pureFiber_mem_initial (c : CoverSystem n) (i : PureIndex n) (x : ZMod n) :
    x∈chosenFiber (pureDivisor i) (c (pureDivisor i)) ↔
      primeProjection i.1 x ∈ towerFiber i.1.val (height n i.1)
        (initialTowers c i.1) i.2.val := by
  rw [pureFiber_mem]
  rw [towerFiber_congr_at (c:=fun _ => primeProjection i.1 (c (pureDivisor i)))
    (d:=initialTowers c i.1) i.1.val (height n i.1) (by simp [initialTowers,i.2.isLt])]

/-- Replace the pure prime-power choices. A class of composite support
keeps its original representative. -/
noncomputable def replaceTowers (c : CoverSystem n) (T : Towers n) : CoverSystem n := by
  classical
  exact fun d => if h : ∃ i : PureIndex n, pureDivisor i=d then
    let i := h.choose
    (primeCoordinateEquiv n).symm
      (Function.update (fun _ => 0) i.1 (T i.1 i.2.val))
    else c d

theorem replaceTowers_projection (c : CoverSystem n) (T : Towers n) (i : PureIndex n) :
    primeProjection i.1 (replaceTowers c T (pureDivisor i))=T i.1 i.2.val := by
  classical
  unfold replaceTowers
  let h : ∃ j : PureIndex n, pureDivisor j=pureDivisor i := ⟨i,rfl⟩
  rw [dif_pos h]
  have hi : h.choose=i := pureDivisor_injective h.choose_spec
  rw [hi]
  change ((primeCoordinateEquiv n) ((primeCoordinateEquiv n).symm _) i.1)=_
  rw [Equiv.apply_symm_apply,Function.update_self]

theorem pureFiber_mem_replaced (c : CoverSystem n) (T : Towers n) (i : PureIndex n) (x : ZMod n) :
    x∈chosenFiber (pureDivisor i) (replaceTowers c T (pureDivisor i)) ↔
      primeProjection i.1 x ∈ towerFiber i.1.val (height n i.1) (T i.1) i.2.val := by
  rw [pureFiber_mem]
  rw [towerFiber_congr_at
    (c:=fun _ => primeProjection i.1 (replaceTowers c T (pureDivisor i)))
    (d:=T i.1) i.1.val (height n i.1) (replaceTowers_projection c T i)]

structure NormalizedCover (c : CoverSystem n) where
  choices : CoverSystem n
  towers : Towers n
  dominates : cover c ⊆ cover choices
  separates : ∀ (p : Primes n) (i j : ℕ), i<j → j<height n p →
    Disjoint (towerFiber p.val (height n p) (towers p) i)
      (towerFiber p.val (height n p) (towers p) j)
  tower_correct : ∀ (i : PureIndex n) (x : ZMod n),
    x∈chosenFiber (pureDivisor i) (choices (pureDivisor i)) ↔
      primeProjection i.1 x ∈ towerFiber i.1.val (height n i.1) (towers i.1) i.2.val

/-- Simultaneous normalization over all primes preserves the actual
covered residues. There is no assumption that a composite class
or the residual set is a product. -/
theorem exists_normalizedCover (c : CoverSystem n) : Nonempty (NormalizedCover c) := by
  classical
  have h (p : Primes n) :=
    tower_normalize_prefix p.val (height n p) (prime_at p).two_le (initialTowers c p) (height n p) le_rfl
  choose T hT using h
  refine ⟨⟨replaceTowers c T,T,?_,(fun p => (hT p).2),pureFiber_mem_replaced c T⟩⟩
  intro x hx
  obtain ⟨d,hd⟩ := (mem_cover c x).mp hx
  apply (mem_cover (replaceTowers c T) x).mpr
  by_cases he : ∃ i : PureIndex n, pureDivisor i=d
  · obtain ⟨i,rfl⟩ := he
    have hm := (pureFiber_mem_initial c i x).mp hd
    have hh := (mem_towerPrefix i.1.val (height n i.1) (initialTowers c i.1)
      (height n i.1) (primeProjection i.1 x)).mpr ⟨i.2.val,i.2.isLt,hm⟩
    obtain ⟨j,hj,hmem⟩ := (mem_towerPrefix i.1.val (height n i.1) (T i.1)
      (height n i.1) (primeProjection i.1 x)).mp ((hT i.1).1 hh)
    exact ⟨pureDivisor ⟨i.1,⟨j,hj⟩⟩,(pureFiber_mem_replaced c T ⟨i.1,⟨j,hj⟩⟩ x).mpr hmem⟩
  · refine ⟨d,?_⟩
    simpa [replaceTowers,he] using hd

#print axioms exists_normalizedCover

end McNewSetty
