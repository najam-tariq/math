module

public import Bridge.SuzukiCoordinates

public section
namespace HS.Classified.Suzuki
open CFSG.Blueprint CFSG.Open CFSG.LieType.Ree CFSG.LieType.SuzukiSubgroups
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem order_le (q : ℕ) : groupOrder q .suzuki ≤ q^5 := by
  rw [groupOrder]
  by_cases h : q=0
  · subst q; decide
  have he : (q^2+1)*(q-1) ≤ q^3 := by
    have h1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
    zify [h1]
    have hx : (1:ℤ) ≤ q := by omega
    nlinarith [sq_nonneg ((q:ℤ)-1)]
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left (q^2) he).trans_eq (by ring)

variable {S : Type} [Group S] [Finite S] {n : ℕ}

theorem four_bound (h : SuzukiModel S 2 n) (H : Subgroup S) (hh : H ≠ ⊤)
    (h4 : ∃ E : Subgroup S, E ≤ H ∧ IsElemAbelian 2 E ∧ Nat.card E = 4) :
    (2^n)^2+1 ≤ H.index := by
  obtain ⟨E,hle,he,hc⟩ := h4
  have hmod : Actual S .suzuki 2 n := h
  have hcard := (parameters hmod).2
  have hpos : 0 < n := (parameters hmod).1.2.1
  have hq : 2 ≤ 2^n := Nat.le_self_pow hpos.ne' _
  have hupper : Nat.card H ≤ (2^n)^2*(2^n-1) := by
    rcases le_normalizer_or_isSz h hh hle he hc with ⟨P,hP⟩|⟨k,hk,hlt,hU⟩
    · rw [←card_normalizer_sylow_of_isSz h P]
      exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hP)
    · have hUk := (parameters (S:=H) (e:=.suzuki) (p:=2) (f:=k) hU).2
      rw [hUk]
      have h2k : k*2 ≤ n := by
        obtain ⟨d,hd⟩ := hk
        have hd2 : 2 ≤ d := by
          by_contra! hh'
          interval_cases d <;> simp_all
        exact (Nat.mul_le_mul_left k hd2).trans_eq hd.symm
      refine (order_le _).trans ?_
      rw [show (2^k:ℕ)^5 = ((2^k)^2)^2 * 2^k by ring,← pow_mul (2:ℕ) k 2]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h2k) 2)
        (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) hlt))
  have hbp : 0 < (2^n)^2*(2^n-1) := Nat.mul_pos (by positivity) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hbp
  calc
    _ = Nat.card S := by rw [hcard,groupOrder]; ring
    _ = H.index * Nat.card H := H.index_mul_card.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hupper

#print axioms order_le
#print axioms four_bound

theorem index (h : SuzukiModel S 2 n) (H : Subgroup S) (hh : H ≠ ⊤) :
    (2^n)^2 ≤ H.index * 4 := by
  obtain ⟨_,a,ha,K,_,_,rfl,hK,⟨e⟩⟩ := h
  let I := H.map e.toMonoidHom
  have hind : I.index = H.index := H.index_map_equiv e
  have hI : I ≠ ⊤ := by
    intro ht
    apply hh
    apply Subgroup.index_eq_one.mp
    rw [←hind,ht,Subgroup.index_top]
  rw [← hind]
  rcases four_or_bound hK I with hv|hlo
  · have hmodel : SuzukiModel (suzukiGroup a K) 2 (2*a+1) :=
      ⟨rfl,a,ha,K,inferInstance,inferInstance,rfl,hK,⟨MulEquiv.refl _⟩⟩
    have he := four_bound hmodel I hI hv
    omega
  · exact hlo

set_option maxRecDepth 8192 in
theorem growth (h : 7 ≤ n) :
    (34 * quotientMassBound n)^24 < ((2^n:ℕ) : ℚ)^19 := by
  by_cases hi : 16 ≤ n
  · have hp : 34 * quotientMassBound n ≤ ((17 * (6*n) : ℕ) : ℚ) := by
      push_cast
      linarith [outer_crude n, Nat.cast_nonneg (α:=ℚ) n]
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (quotientMass_nonneg _)) hp 24).trans_lt ?_
    exact_mod_cast (degree_growth hi).trans_le (Nat.pow_le_pow_right (by positivity) (by decide : 18 ≤ 19))
  · interval_cases n <;> decide +kernel

#print axioms index
#print axioms growth


end HS.Classified.Suzuki
