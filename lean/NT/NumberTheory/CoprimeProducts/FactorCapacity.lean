import NT.NumberTheory.CoprimeProducts.NormalizeCover
import NT.NumberTheory.CoprimeProducts.DivisorVectors
import NT.NumberTheory.CoprimeProducts.CoordinateCapacity

namespace McNewSetty

open Finset
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n] {c : CoverSystem n}

def holes (C : NormalizedCover c) (p : Primes n) : Finset (ZMod (primeMod n p)) :=
  univ \ towerPrefix p.val (height n p) (C.towers p) (height n p)

def uncovered (C : NormalizedCover c) : Finset (ZMod n) := univ \ cover C.choices

def exponentCapacity (p : Primes n) (e : Fin (height n p+1)) : ℕ :=
  p.val^(height n p-e.val)

def classCapacity (C : NormalizedCover c) (d : ActiveDivisor n) : ℕ :=
  productCapacity (zeroVector n) (holes C) exponentCapacity (divisorVector d.val d.dvd)

theorem uncovered_coord_hole (C : NormalizedCover c) {x : ZMod n} (hx : x∈uncovered C)
    (p : Primes n) : primeProjection p x∈holes C p := by
  refine Finset.mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨j,hj,hj'⟩ :=
    (mem_towerPrefix p.val (height n p) (C.towers p) (height n p) (primeProjection p x)).mp h
  let i : PureIndex n := ⟨p,⟨j,hj⟩⟩
  have hm : x∈cover C.choices := (mem_cover _ _).mpr ⟨pureDivisor i,(C.tower_correct i x).mpr hj'⟩
  exact (Finset.mem_sdiff.mp hx).2 hm

theorem tower_card_normalized (C : NormalizedCover c) (p : Primes n) :
    (towerPrefix p.val (height n p) (C.towers p) (height n p)).card =
      ∑ j ∈ range (height n p), p.val^(height n p-(j+1)) := by
  unfold towerPrefix
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    exact towerFiber_card p.val (height n p) (C.towers p) (Finset.mem_range.mp hj)
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact C.separates p i j h (Finset.mem_range.mp hj)
    · exact (C.separates p j i h (Finset.mem_range.mp hi)).symm

theorem local_capacity (C : NormalizedCover c) (p : Primes n) :
    (∑ e : Fin (height n p+1), capacityWeight (zeroVector n) (holes C) exponentCapacity p e) =
      Fintype.card (ZMod (primeMod n p)) := by
  rw [Fin.sum_univ_succ]
  have he (i : Fin (height n p)) :
      capacityWeight (zeroVector n) (holes C) exponentCapacity p i.succ =
        p.val^(height n p-(i.val+1)) := by
    simp [capacityWeight,zeroVector,exponentCapacity,Fin.succ_ne_zero]
  have h0 : capacityWeight (zeroVector n) (holes C) exponentCapacity p 0=(holes C p).card := rfl
  rw [h0]
  simp_rw [he]
  have hsum := Fin.sum_univ_eq_sum_range (fun j : ℕ => p.val^(height n p-(j+1)))
  rw [hsum,← tower_card_normalized]
  simpa only [holes,Finset.card_univ] using Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (towerPrefix p.val (height n p) (C.towers p) (height n p)))

theorem capacity_sum (C : NormalizedCover c) :
    (∑ d : ActiveDivisor n, classCapacity C d)≤(cover C.choices).card := by
  classical
  let Φ := (primeCoordinateEquiv n).toEmbedding
  let U := (uncovered C).map Φ
  have hU : ∀ y∈U, ∀ p, y p∈holes C p := by
    intro y hy p
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact uncovered_coord_hole C hx p
  have h := residual_product_capacity (zeroVector n) (holes C) exponentCapacity U hU
    (fun p => (local_capacity C p).le)
  have hc : Fintype.card (∀ p : Primes n, ZMod (primeMod n p))=n :=
    (Fintype.card_congr (primeCoordinateEquiv n)).symm.trans (ZMod.card n)
  have hu : U.card+(cover C.choices).card=n := by
    simp only [U,Finset.card_map,uncovered]
    simpa only [Finset.card_univ,ZMod.card] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cover C.choices))
  unfold classCapacity
  rw [sum_active_exponents]
  exact h.trans (by omega)

private theorem prime_fiber_card (d : ActiveDivisor n) (p : Primes n) (x : ZMod n) :
    (residueFiber (pow_dvd_pow p.val (divisor_height_le d.dvd p))
      (ZMod.castHom (pow_dvd_pow p.val (divisor_height_le d.dvd p))
        (ZMod (p.val^(d.val.factorization p.val))) (primeProjection p x))).card =
      exponentCapacity p (divisorVector d.val d.dvd p) := by
  rw [residueFiber_card]
  change p.val^(height n p) / p.val^(d.val.factorization p.val) =
    p.val^(height n p-d.val.factorization p.val)
  have h := divisor_height_le d.dvd p
  have hp : p.val^(height n p-d.val.factorization p.val) * p.val^(d.val.factorization p.val)
      = p.val^(height n p) := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [← hp,Nat.mul_div_cancel _ (NeZero.pos (p.val^(d.val.factorization p.val)))]

theorem class_capacity_bound (C : NormalizedCover c) (d : ActiveDivisor n) (x : ZMod n) :
    (uncovered C ∩ chosenFiber d x).card≤classCapacity C d := by
  classical
  let Φ := (primeCoordinateEquiv n).toEmbedding
  let U := (uncovered C).map Φ
  let R := (chosenFiber d x).map Φ
  let e := divisorVector d.val d.dvd
  let F (p : Primes n) : Finset (ZMod (primeMod n p)) :=
    residueFiber (pow_dvd_pow p.val (divisor_height_le d.dvd p))
      (ZMod.castHom (pow_dvd_pow p.val (divisor_height_le d.dvd p))
        (ZMod (p.val^(d.val.factorization p.val))) (primeProjection p x))
  have hu : ∀ y∈U, ∀ p, y p∈holes C p := by
    intro y hy p
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact uncovered_coord_hole C hz p
  have hr : ∀ y∈R, ∀ p, e p≠zeroVector n p → y p∈F p := by
    intro y hy p _
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    have h := (mem_residueFiber _ _ _).mp hz
    exact (mem_residueFiber _ _ _).mpr ((projection_iff_prime_components d.dvd z x).mp h p)
  have hf : ∀ p, e p≠zeroVector n p → (F p).card≤exponentCapacity p (e p) :=
    fun p _ => (prime_fiber_card d p x).le
  have he : (uncovered C ∩ chosenFiber d x).map Φ ⊆ U∩R := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨z,hz₁,rfl⟩,Finset.mem_map.mpr ⟨z,hz₂,rfl⟩⟩
  have hh := (Finset.card_le_card he).trans
    (class_card_le_productCapacity (zeroVector n) (holes C) exponentCapacity U R e F hu hr hf)
  simpa only [Finset.card_map,classCapacity,e] using hh

#print axioms capacity_sum
#print axioms class_capacity_bound

end
end McNewSetty
