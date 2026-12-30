module

public import Witness.ProjectiveEnvelope
public import Witness.PolarRow

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinaryMass FieldGeometry Real Finset
variable {q p f d : ℕ} {X : Type} [Group X] [Finite X]

theorem size_dvd_linear (q m : ℕ) : Polar.size q m ∣ linearSize q (2*m) := by
  induction m with
  | zero => rw [Polar.size]; exact one_dvd _
  | succ m ih =>
    rw [Polar.size,show 2*(m+1)=2*m+2 by ring,linearSize_eq,Finset.sum_range_succ,
      Finset.sum_range_succ,pow_add _ _ (2*m+1),pow_add _ _ (2*m),part,part]
    rw [linearSize_eq] at ih
    refine dvd_trans (Nat.mul_dvd_mul_left _ ih) ?_
    refine ⟨q^(2*m)*(q^(2*m+1)-1),?_⟩
    ring


theorem from_estimate (hi : IndexBound X d q p) {w : ℝ} (hw : 0 ≤ w)
    (hu : (quotientMassBound (2*f):ℝ) ≤ w)
    (ht : (∏ l∈(Nat.card X).primeFactors, factor l)*w <
      √((q^(2*d-2)*p:ℕ):ℝ)) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  have hb := kernel_bound (X:=X) (q^(2*d-2)*p) hi
  have hnon : 0 ≤ (kernelMass X:ℝ) := by exact_mod_cast kernelMass_nonneg X
  have he : (kernelMass X:ℝ)*w < 1 := by
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg ((q^(2*d-2)*p:ℕ):ℝ))
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hb hw).trans_lt ht
  exact_mod_cast (mul_le_mul_of_nonneg_left hu hnon).trans_lt he

def cutoff (d : ℕ) : ℕ :=
  match d with
  | 2 => 15000
  | 3 => 122
  | 4 => 29
  | 5 => 13
  | 6 => 9
  | 7 => 6
  | 8 | 9 => 5
  | 10 | 11 | 12 => 4
  | _ => 3

def Sufficient (d q D c : ℕ) : Prop :=
  (2^c*6^D)^2 < q^((2*d-2)*D-(2*d*(2*d+1)+2))

instance (d q D c : ℕ) : Decidable (Sufficient d q D c) := by
  unfold Sufficient
  infer_instance

theorem cutoff_checks : ∀ i : Fin 33, 2 ≤ i.val →
    Sufficient i.val (cutoff i.val) 32 208 ∨ Sufficient i.val (cutoff i.val) 96 962 := by
  decide +kernel

theorem Sufficient.expand {D c : ℕ} (h : Sufficient d (cutoff d) D c)
    (hq : 3≤q) (hc : cutoff d ≤ q) (hp : 1≤p) :
    (2^c*6^D)^2 * q^(2*d*(2*d+1)+2) < (q^(2*d-2)*p)^D := by
  have hn : 2*d*(2*d+1)+2 ≤ (2*d-2)*D := by
    by_contra! ht
    unfold Sufficient at h
    rw [Nat.sub_eq_zero_of_le ht.le,pow_zero] at h
    exact Nat.not_lt_of_le (show 0 < (2^c*6^D)^2 by positivity) h
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hp) D)
  rw [←pow_mul,←Nat.sub_add_cancel hn,pow_add q (_-_)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left hc _))
    (pow_pos (show 0<q by omega) _)

theorem mid_weight {w : ℕ} (hw : 0<w) (horder : Nat.card X ∣ Polar.size q d) (hi : IndexBound X d q w)
    (hd : 2≤d) (hp : p.Prime) (hfield : 3≤q) (hq : q=p^f)
    (hs : q^(2*d-2)<2^99) (hc : cutoff d ≤ q) :
    kernelMass X * quotientMassBound (2*f) < 1 := by
  have hn : d<33 := by
    by_contra! h
    exact hs.not_ge ((by decide +kernel : 2^99 ≤ (3:ℕ)^64).trans
      ((Nat.pow_le_pow_left hfield 64).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have hf : f<148 := by
    have hle : 2^f ≤ q^(2*d-2) :=
      (show 2^f ≤ q by rw [hq]; exact Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.le_self_pow (by omega) _)
    have := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp (hle.trans_lt hs)
    omega
  have hc' : (quotientMassBound (2*f):ℝ) ≤ (↑(6:ℕ):ℝ) := by
    exact_mod_cast cap_six ⟨f,hf⟩
  have hr := horder.trans (size_dvd_linear q d)
  apply from_estimate hi (by positivity) hc'
  rcases cutoff_checks ⟨d,hn⟩ hd with h|h
  · exact priced_radical price32 (by decide) (by omega) hr (h.expand hfield hc hw)
  · exact priced_radical price96 (by decide) (by omega) hr (h.expand hfield hc hw)

theorem mid (horder : Nat.card X ∣ Polar.size q d) (hi : IndexBound X d q p)
    (hd : 2≤d) (hp : p.Prime) (hfield : 3≤q) (hq : q=p^f)
    (hs : q^(2*d-2)<2^99) (hc : cutoff d ≤ q) :
    kernelMass X * quotientMassBound (2*f) < 1 :=
  mid_weight hp.pos horder hi hd hp hfield hq hs hc

#print axioms mid
#print axioms size_dvd_linear

end
end HS.AlmostSimple.Polar
