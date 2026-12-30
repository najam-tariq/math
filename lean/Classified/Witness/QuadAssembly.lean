module

public import Witness.QuadWeightedExtend
public import Witness.QuadKleinAll
public import Witness.QuadExceptions
public import Witness.PrimePowerQuotient
public import Witness.SmallQuotients
public import Witness.ProjectiveRankTwoOuter
public import Witness.QuadOuterPlane
public import Witness.QuadBinaryZero

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

/-- The binary minus-type eight-dimensional exception with quotient order
dividing two. -/
theorem exception_binary_minus_eight {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2) (hK : Nat.card K = 2)
    (e : N ≃* POmega Q 3)
    (hDiv : Nat.card (G ⧸ N) ∣ 2) :
    CosetIndexRepetition G := by
  refine exception_minus_extension N Q h hs hK e hDiv ?_
  exact cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1)
    (by simpa using hDiv)

/-- The binary split eight-dimensional exception with quotient order
dividing six. -/
theorem exception_binary_plus_eight {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0) (hK : Nat.card K = 2)
    (e : N ≃* POmega Q 4)
    (hDiv : Nat.card (G ⧸ N) ∣ 6) :
    CosetIndexRepetition G := by
  refine exception_plus_extension N Q h hs hK e hDiv ?_
  exact cosetIndexRepetition_of_card_dvd_twelve (hDiv.trans (by decide : 6 ∣ 12))

/-- The cardinal of the field automorphism group is the exponent in a
prime-power cardinality. -/
theorem fieldAut_card_eq {L : Type} [Field L] [Finite L] {p f : ℕ}
    (hp : p.Prime) (he : Nat.card L = p ^ f) (hf : 0 < f) :
    Nat.card (L ≃+* L) = f := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨p', hc', n, hp', hq'⟩ := FiniteField.card' L
  have hpow : p ^ f = p' ^ (n : ℕ) := by
    rw [← he, Nat.card_eq_fintype_card, hq']
  have hnpos : 0 < (n : ℕ) := n.pos
  obtain ⟨hpq, _⟩ := hp.pow_inj' hp' hf.ne' hnpos.ne' hpow
  subst hpq
  letI : CharP L p := hc'
  exact RankTwo.fieldAut_card_of_card_pow (K := L) (p := p) (f := f) he

/-- The field automorphism count is at most the bit length of the group
order bound. -/
theorem f_le_lengthBits {q p f d : ℕ} (hp : p.Prime) (hqeq : q = p ^ f)
    (hd : 3 ≤ d) : f ≤ lengthBits q d := by
  have hpow : 2 ^ f ≤ q := by
    rw [hqeq]
    exact Nat.pow_le_pow_left hp.two_le f
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity : 0 < 2 ^ f) hpow
  have hlim : 2 ^ f ≤ limit q d := by
    unfold limit
    have hle : q ≤ q ^ (2 * d - 4) := Nat.le_self_pow (by omega) q
    calc 2 ^ f ≤ q := hpow
      _ ≤ q ^ (2 * d - 4) := hle
      _ ≤ 2 * q ^ (2 * d - 4) := Nat.le_mul_of_pos_left _ (by decide)
  have hlog : f ≤ (limit q d).log2 :=
    (Nat.le_log2 (by unfold limit; positivity)).mpr hlim
  unfold lengthBits
  omega

/-- Below bit length 100 the field exponent is at most 48. -/
theorem f_le_forty_eight_of_lengthBits_lt {q p f d : ℕ} (hp : p.Prime)
    (hqeq : q = p ^ f) (hd : 3 ≤ d)
    (hlen : lengthBits q d < 100) : f ≤ 48 := by
  have hpow : 2 ^ f ≤ q := by
    rw [hqeq]
    exact Nat.pow_le_pow_left hp.two_le f
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity : 0 < 2 ^ f) hpow
  unfold lengthBits at hlen
  have hlog : (limit q d).log2 < 99 := by omega
  have hlimpos : limit q d ≠ 0 := by unfold limit; positivity
  have hlim : limit q d < 2 ^ 99 := (Nat.log2_lt hlimpos).mp hlog
  have hqpow : q ^ (2 * d - 4) < 2 ^ 98 := by
    have h2 : 2 * q ^ (2 * d - 4) < 2 * 2 ^ 98 := by
      simpa [limit, show (2:ℕ)^99 = 2 * 2 ^ 98 by rw [← pow_succ']] using hlim
    exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp h2
  have hbase : 2 ^ (f * (2 * d - 4)) ≤ q ^ (2 * d - 4) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have hlt : 2 ^ (f * (2 * d - 4)) < 2 ^ 98 := hbase.trans_lt hqpow
  have hkey : f * (2 * d - 4) < 98 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have h2 : 2 * f ≤ f * (2 * d - 4) := by
    calc 2 * f = f * 2 := mul_comm _ _
      _ ≤ f * (2 * d - 4) := Nat.mul_le_mul_left f (by omega)
  omega

/-- Every finite field is a prime power of positive exponent. -/
theorem exists_prime_pow_card (K : Type) [Field K] [Finite K] :
    ∃ p f : ℕ, p.Prime ∧ Nat.card K = p ^ f ∧ 0 < f := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hc, n, hp, hq⟩ := FiniteField.card' K
  exact ⟨p, n, hp, by rw [Nat.card_eq_fintype_card, hq], n.pos⟩

/-- A field whose order is an odd prime power has nonzero characteristic
element two; conversely, nonzero `2` forces the characteristic prime to be
odd. -/
theorem ne_two_of_two_ne_zero {K : Type} [Field K] [Finite K] {p f : ℕ}
    (hp : p.Prime) (he : Nat.card K = p ^ f) (hf : 0 < f) (h2 : (2 : K) ≠ 0) :
    p ≠ 2 := by
  intro hp2eq
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨p', hc', n, hp', hq'⟩ := FiniteField.card' K
  haveI : CharP K p' := hc'
  have hpow : p ^ f = p' ^ (n : ℕ) := by
    rw [← he, Nat.card_eq_fintype_card, hq']
  have huniq := hp.pow_inj' hp' hf.ne' n.pos.ne' hpow
  have h2' : p' = 2 := by rw [← huniq.1, hp2eq]
  have h20 : (p' : K) = 0 := CharP.cast_eq_zero K p'
  rw [h2'] at h20
  exact h2 (by simpa using h20)

/-- If `2 = 0` in a finite field then the characteristic prime is two. -/
theorem eq_two_of_two_eq_zero {K : Type} [Field K] [Finite K] {p f : ℕ}
    (hp : p.Prime) (he : Nat.card K = p ^ f) (hf : 0 < f) (h2 : (2 : K) = 0) :
    p = 2 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨p', hc', n, hp', hq'⟩ := FiniteField.card' K
  haveI : CharP K p' := hc'
  have hdvd : p' ∣ 2 := (CharP.cast_eq_zero_iff K p' 2).mp h2
  have hp'eq : p' = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · have h2le := hp'.two_le
      omega
    · exact h2'
  have hpow : p ^ f = p' ^ (n : ℕ) := by
    rw [← he, Nat.card_eq_fintype_card, hq']
  have hpow2 : p ^ f = 2 ^ (n : ℕ) := by rw [hpow, hp'eq]
  have hnpos : 0 < (n : ℕ) := n.pos
  have huniq := hp.pow_inj' Nat.prime_two hf.ne' hnpos.ne' hpow2
  exact huniq.1

/-- The field automorphism count is at most the bit length without assuming
a prime-power presentation of the field order. -/
theorem fieldAut_card_le_lengthBits (K : Type) [Field K] [Finite K] {d : ℕ}
    (hd : 3 ≤ d) :
    Nat.card (K ≃+* K) ≤ lengthBits (Nat.card K) d := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  rw [fieldAut_card_eq hp he hf]
  exact f_le_lengthBits hp he hd

/-- Below bit length 100 the field automorphism count is at most 48, without
assuming a prime-power presentation of the field order. -/
theorem fieldAut_card_le_forty_eight_of_lengthBits_lt (K : Type) [Field K] [Finite K]
    {d : ℕ} (hd : 3 ≤ d) (hlen : lengthBits (Nat.card K) d < 100) :
    Nat.card (K ≃+* K) ≤ 48 := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  rw [fieldAut_card_eq hp he hf]
  exact f_le_forty_eight_of_lengthBits_lt hp he hd hlen


/-- The socle quotient embeds in the outer automorphism group of the paired
quadratic model. -/
theorem quotient_card_le_outer {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) {d : ℕ}
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    Nat.card (G ⧸ N) ≤ Nat.card (OuterAut (POmega Q d)) := by
  haveI : Finite (OuterAut (POmega Q d)) :=
    inferInstanceAs (Finite ((MulAut (POmega Q d)) ⧸ innerAut (POmega Q d)))
  have hdvd := quotient_card_dvd_outer N hC
  have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
    Nat.card_congr (outerAutCongr e).toEquiv
  rw [hcongr] at hdvd
  exact Nat.le_of_dvd Nat.card_pos hdvd

/-- The socle quotient is bounded by the outer-order hypothesis. -/
theorem quotient_card_le_outer_mul_fieldAut {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) {d : ℕ}
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hOuter : Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K)) :
    Nat.card (G ⧸ N) ≤ 24 * Nat.card (K ≃+* K) :=
  (quotient_card_le_outer N Q e hC).trans hOuter

/-- Above bit length 100 the outer-order bound gives the wide-field
squared bit-length bound. -/
theorem quotient_le_lengthBits_sq {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) {d : ℕ} (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hOuter : Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K))
    (hwide : 100 ≤ lengthBits (Nat.card K) d) :
    Nat.card (G ⧸ N) ≤ lengthBits (Nat.card K) d ^ 2 := by
  have hle := quotient_card_le_outer_mul_fieldAut N Q e hC hOuter
  have hfbound : Nat.card (K ≃+* K) ≤ lengthBits (Nat.card K) d :=
    fieldAut_card_le_lengthBits (K := K) hd
  have h24 : 24 * Nat.card (K ≃+* K) ≤ 24 * lengthBits (Nat.card K) d :=
    Nat.mul_le_mul_left 24 hfbound
  have hsq : 24 * lengthBits (Nat.card K) d ≤ lengthBits (Nat.card K) d ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hle.trans (h24.trans hsq)

/-- Below bit length 100 the outer-order bound gives quotient mass at most
eight. -/
theorem quotient_mass_le_eight {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) {d : ℕ} (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hOuter : Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K))
    (hlen : lengthBits (Nat.card K) d < 100) :
    quotientMassBound (Nat.card (G ⧸ N)) ≤ 8 := by
  have hle := quotient_card_le_outer_mul_fieldAut N Q e hC hOuter
  have hf48 : Nat.card (K ≃+* K) ≤ 48 :=
    fieldAut_card_le_forty_eight_of_lengthBits_lt (K := K) hd hlen
  have h1176 : Nat.card (G ⧸ N) ≤ 1176 := by
    have h24 : 24 * Nat.card (K ≃+* K) ≤ 1176 := by omega
    exact hle.trans h24
  exact mass_le_eight h1176

/-- The bit length is at least 100 once the dimension is at least 51. -/
theorem lengthBits_ge_hundred {q d : ℕ} (hq : 2 ≤ q) (hd : 51 ≤ d) :
    100 ≤ lengthBits q d := by
  unfold lengthBits
  apply Nat.succ_le_succ
  rw [Nat.le_log2 (by unfold limit; positivity)]
  rw [limit, show (2:ℕ)^99 = 2 * 2 ^ 98 by rw [← pow_succ']]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hq 98).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Assembly of the orthogonal extension theorem outside split dimension
eight.  The outer-order bound on the paired quadratic model is discharged
internally from the two-plane index bound; the residual row divisibility
and the binary eight-dimensional quotient divisibility are the finite
inputs. -/
private theorem quadratic_extension_core {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hRow : (d, Nat.card K, s) ∈ quadRows.map ExtRow.key →
      ∃ r ∈ quadRows, r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t) :
    CosetIndexRepetition G := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have ho : s = 1 → p ≠ 2 := by
    intro hs1
    exact ne_two_of_two_ne_zero hp he hf (hc hs1)
  have hOuter : Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K) :=
    outer_card_le h hd htri (form_two_index_le_twelve h hs hl hc)
  have hMinus : d = 3 → s = 2 → Nat.card K = 2 → Nat.card (G ⧸ N) ∣ 2 := by
    intro hd3 hs2 hK2
    have hs2' : Module.finrank K E = 2 := by rw [hs, hs2]
    have hout := outer_card_le_two_of_card_two (Q := Q) h (by omega : 3 ≤ d) hs2' hK2
    have hdvd := quotient_card_dvd_outer N hC
    have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
      Nat.card_congr (outerAutCongr e).toEquiv
    rw [hcongr] at hdvd
    haveI : Finite (OuterAut (POmega Q d)) :=
      inferInstanceAs (Finite ((MulAut (POmega Q d)) ⧸ innerAut (POmega Q d)))
    haveI : Nonempty (OuterAut (POmega Q d)) := ⟨1⟩
    have hle : Nat.card (G ⧸ N) ≤ 2 :=
      (Nat.le_of_dvd Nat.card_pos hdvd).trans hout
    have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    have h12 : Nat.card (G ⧸ N) = 1 ∨ Nat.card (G ⧸ N) = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1]; exact one_dvd 2
    · rw [h2]
  by_cases hsix : d = 3 ∧ s = 0
  · obtain ⟨hd3, hs0⟩ := hsix
    subst hd3
    have hf0 : Module.finrank K E = 0 := by rw [hs, hs0]
    exact split_six_extension N Q h hf0 e hC
  by_cases hwide : 100 ≤ lengthBits (Nat.card K) d
  · have ht := quotient_le_lengthBits_sq N Q hd e hC hOuter hwide
    exact wide_extension_solvable N Q e h hd (by omega) htri hwide hC ht
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hd50 : d ≤ 50 := by
    by_contra hgt
    exact hwide (lengthBits_ge_hundred (by omega : 2 ≤ Nat.card K) (by omega : 51 ≤ d))
  have hu : 2 * d + s ≤ 102 := by omega
  have hwide' : lengthBits (Nat.card K) d < 100 := Nat.lt_of_not_ge hwide
  by_cases hq : wcutoff (2 * d + s) ≤ Nat.card K
  · have hbound := quotient_mass_le_eight N Q hd e hC hOuter hwide'
    have hx : d = 3 → s = 0 → False := fun h1 h2 => hsix ⟨h1, h2⟩
    exact middle_extension_solvable N Q h hs hl hc hd hu hx htri e hq hbound hC
  · have hqsmall : Nat.card K < wcutoff (2 * d + s) := Nat.lt_of_not_ge hq
    have hcover := quadCover (d := d) (q := Nat.card K) (s := s) (p := p) (f := f)
      hd hl hu hp he hf hqsmall ho
    rcases hcover with hmem | hexc
    · obtain ⟨r, hr, hk, hDiv⟩ := hRow hmem
      exact table_extension_quad_solvable N Q h hs hl hc hd htri e ⟨r, hr, hk, hDiv⟩ hC
    · simp only [extExceptions, List.mem_cons, List.mem_nil_iff,
        or_false] at hexc
      rcases hexc with h330 | h340 | h322 | h420
      · have hd3 : d = 3 := by
          have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h330
          exact this
        have hs0 : s = 0 := by
          have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h330
          simpa using hh
        exact (hsix ⟨hd3, hs0⟩).elim
      · have hd3 : d = 3 := by
          have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h340
          exact this
        have hs0 : s = 0 := by
          have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h340
          simpa using hh
        exact (hsix ⟨hd3, hs0⟩).elim
      · have hd3 : d = 3 := by
          have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h322
          exact this
        have hK2 : Nat.card K = 2 := by
          have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h322
          simpa using hh
        have hs2 : s = 2 := by
          have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h322
          simpa using hh
        subst hd3
        have hs' : Module.finrank K E = 2 := by rw [hs, hs2]
        have hD := hMinus rfl hs2 hK2
        exact exception_binary_minus_eight N Q h hs' hK2 e hD
      · have hd4 : d = 4 := by
          have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h420
          exact this
        have hs0 : s = 0 := by
          have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h420
          simpa using hh
        exact (htri ⟨hd4, by rw [hs, hs0]⟩).elim

/-- An even prime-power field has the corresponding characteristic. -/
theorem two_eq_zero_of_card_eq_two_pow {K : Type} [Field K] [Finite K] {f : ℕ}
    (hK : Nat.card K = 2 ^ f) (hf : 0 < f) : (2 : K) = 0 := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨p', hc', n, hp', hq'⟩ := FiniteField.card' K
  have hpow : 2 ^ f = p' ^ (n : ℕ) := by
    rw [← hK, Nat.card_eq_fintype_card, hq']
  obtain ⟨h2p, _⟩ := (Nat.prime_two).pow_inj' hp' hf.ne' n.pos.ne' hpow
  have h2p' : p' = 2 := h2p.symm
  subst h2p'
  haveI : CharP K 2 := hc'
  exact CharP.cast_eq_zero K 2

/-- An odd prime-power field has characteristic different from two. -/
theorem two_ne_zero_of_card_eq_odd_pow {K : Type} [Field K] [Finite K] {p f : ℕ}
    (hp : p.Prime) (he : Nat.card K = p ^ f) (hf : 0 < f) (hp2 : p ≠ 2) :
    (2 : K) ≠ 0 := by
  classical
  intro h20
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨p', hc', n, hp', hq'⟩ := FiniteField.card' K
  haveI : CharP K p' := hc'
  have hdvd : p' ∣ 2 := (CharP.cast_eq_zero_iff K p' 2).mp h20
  have hp'eq : p' = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · have h2le := hp'.two_le
      omega
    · exact h2
  have hpow : p ^ f = p' ^ (n : ℕ) := by
    rw [← he, Nat.card_eq_fintype_card, hq']
  have hpow2 : p ^ f = 2 ^ (n : ℕ) := by rw [hpow, hp'eq]
  have hnpos : 0 < (n : ℕ) := n.pos
  have huniq := hp.pow_inj' Nat.prime_two hf.ne' hnpos.ne' hpow2
  exact hp2 huniq.1

/-- In the weighted table every even-field row outside split dimension eight
has outer multiple twice its field exponent. -/
theorem quadRows_even_t :
    quadRows.all (fun r => decide (2 ∣ r.q → r.s ≠ 1 →
      (r.d = 4 ∧ r.s = 0) ∨ r.t = 2 * r.q.factorization 2)) = true := by
  decide +kernel

/-- In the weighted table every odd-field row has outer multiple twice its
field exponent when `s = 1` and eight times when `s ≠ 1`, apart from the
split eight-dimensional rows `(4, q, 0)` which retain the original table
multiple. -/
theorem quadRows_odd_t :
    quadRows.all (fun r => decide (¬ 2 ∣ r.q →
      (r.s = 1 → r.t = 2 * r.f) ∧
      (r.s ≠ 1 → (r.d = 4 ∧ r.s = 0) ∨ r.t = 8 * r.f))) = true := by
  decide +kernel

/-- In the weighted table every split eight-dimensional row carries the
manuscript outer multiple `6 * gcd(4, q^4 - 1) * f`. -/
theorem quadRows_split_t :
    quadRows.all (fun r => decide (r.d = 4 → r.s = 0 →
      r.t = 6 * Nat.gcd 4 (r.q ^ 4 - 1) * r.f)) = true := by
  decide +kernel

/-- Every finite extension with simple socle isomorphic to the paired
characteristic-two quadratic model outside split dimension eight is of HS
type, with no residual-row divisibility input. -/
theorem quadratic_extension_char_two {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (h2zero : (2 : K) = 0) :
    CosetIndexRepetition G := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have hp2 : p = 2 := eq_two_of_two_eq_zero hp he hf h2zero
  have he2 : Nat.card K = 2 ^ f := by
    rw [← hp2]
    exact he
  have hp' : Nat.Prime 2 := hp2 ▸ hp
  have htwo : (2 : K) = 0 := h2zero
  have ho2 : s = 1 → (2 : ℕ) ≠ 2 := by
    intro hs1 _
    exact hc hs1 htwo
  have hRow : (d, Nat.card K, s) ∈ quadRows.map ExtRow.key →
      ∃ r ∈ quadRows, r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t := by
    intro hmem
    obtain ⟨r, hr, hk⟩ := List.mem_map.mp hmem
    refine ⟨r, hr, hk, ?_⟩
    have hrd : r.d = d := congrArg (fun x : ℕ × ℕ × ℕ => x.1) hk
    have hrq : r.q = Nat.card K := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hk
    have hrs : r.s = s := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hk
    have hidx : (Omega (form Q d)).index ≤ 2 := by
      have hb := omega_index_form_le (Q := Q) h (d - 2)
      rw [show d - 2 + 2 = d by omega] at hb
      by_cases hK2 : Nat.card K = 2
      · by_cases hdim0 : Module.finrank K E = 0
        · exact omega_index_form_le_two_of_card_zero hK2 hdim0 h hd
        · have hne1 : Module.finrank K E ≠ 1 := by
            intro h1
            have hs1 : s = 1 := by omega
            exact hc hs1 htwo
          have hs2 : Module.finrank K E = 2 := by have := hs; omega
          exact hb.trans (form_two_index_le_two_of_card_two (Q := Q) h hs2 hK2)
      · exact hb.trans (form_two_index_le_two_of_char_two (Q := Q) h hs hl hc htwo
          (fun hh => hK2 hh.1))
    have houter_dvd : Nat.card (OuterAut (POmega Q d)) ∣ 2 * Nat.card (K ≃+* K) :=
      outer_card_dvd_of_char_two (Q := Q) h hd htri htwo hidx
    have hfcard : Nat.card (K ≃+* K) = f := fieldAut_card_eq hp' he2 hf
    have houter_dvd2 : Nat.card (OuterAut (POmega Q d)) ∣ 2 * f := by
      rwa [hfcard] at houter_dvd
    have hdvd := quotient_card_dvd_outer N hC
    have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
      Nat.card_congr (outerAutCongr e).toEquiv
    rw [hcongr] at hdvd
    have hGdvd : Nat.card (G ⧸ N) ∣ 2 * f := hdvd.trans houter_dvd2
    have hsne1 : r.s ≠ 1 := by
      intro h1
      have hs1 : s = 1 := by omega
      exact hc hs1 htwo
    have hnotex : ¬(r.d = 4 ∧ r.s = 0) := by
      rintro ⟨hd4, hs0⟩
      have hd4' : d = 4 := by omega
      have hs0' : s = 0 := by omega
      apply htri
      refine ⟨hd4', ?_⟩
      rw [hs, hs0']
    have hrqpow : r.q = 2 ^ f := hrq.trans he2
    have heven : 2 ∣ r.q := by
      rw [hrqpow]
      exact dvd_pow_self 2 hf.ne'
    have hfac : r.q.factorization 2 = f := by
      rw [hrqpow, Nat.factorization_pow_self Nat.prime_two]
    have hrow := of_decide_eq_true (List.all_eq_true.mp quadRows_even_t r hr)
    have hdisj := hrow heven hsne1
    rcases hdisj with hex | ht
    · exact (hnotex hex).elim
    · rw [hfac] at ht
      rw [ht]
      exact hGdvd
  exact quadratic_extension_core N Q h hs hl hc hd htri e hC hRow

/-- Every finite extension with simple socle isomorphic to the paired
quadratic model outside split dimension eight in odd characteristic is of HS
type, with no residual-row divisibility input. -/
theorem quadratic_extension_odd {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (h2 : (2 : K) ≠ 0) :
    CosetIndexRepetition G := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have hp2 : p ≠ 2 := ne_two_of_two_ne_zero hp he hf h2
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hRow : (d, Nat.card K, s) ∈ quadRows.map ExtRow.key →
      ∃ r ∈ quadRows, r.key = (d, Nat.card K, s) ∧ Nat.card (G ⧸ N) ∣ r.t := by
    intro hmem
    obtain ⟨r, hr, hk⟩ := List.mem_map.mp hmem
    refine ⟨r, hr, hk, ?_⟩
    have hrd : r.d = d := congrArg (fun x : ℕ × ℕ × ℕ => x.1) hk
    have hrq : r.q = Nat.card K := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hk
    have hrs : r.s = s := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hk
    have hacc := quadRows_valid r hr
    have htag : BinaryGeometry.fastPrime r.p = true ∧ r.q = r.p ^ r.f := by
      unfold ExtRow.Accepted at hacc
      try dsimp only at hacc
      exact ⟨hacc.1, hacc.2.1⟩
    have hpprime : r.p.Prime := BinaryGeometry.fastPrime_sound r.p htag.1
    have hrqpow : r.q = r.p ^ r.f := htag.2
    have hrfpos : 0 < r.f := by
      by_contra hfz
      have hf0 : r.f = 0 := by omega
      rw [hf0, pow_zero] at hrqpow
      have : Nat.card K = 1 := by rw [← hrq, hrqpow]
      omega
    have huniq : r.p = p ∧ r.f = f := by
      refine hpprime.pow_inj' hp hrfpos.ne' hf.ne' ?_
      rw [← hrqpow, hrq, he]
    have hrf : r.f = f := huniq.2
    have hodd : ¬ 2 ∣ r.q := by
      intro hdvd2
      have hdvd_p : 2 ∣ r.p := by
        rw [hrqpow] at hdvd2
        exact Nat.prime_two.dvd_of_dvd_pow hdvd2
      rcases (Nat.dvd_prime hpprime).mp hdvd_p with h1 | h2
      · omega
      · exact hp2 (h2.trans huniq.1).symm
    have hrowr := of_decide_eq_true (List.all_eq_true.mp quadRows_odd_t r hr) hodd
    have hdvd0 := quotient_card_dvd_outer N hC
    have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
      Nat.card_congr (outerAutCongr e).toEquiv
    rw [hcongr] at hdvd0
    have hfcard : Nat.card (K ≃+* K) = f := fieldAut_card_eq hp he hf
    by_cases hs1 : s = 1
    · have hout := outer_card_dvd_of_odd_s_one (Q := Q) h hs hl hc h2 hs1 hd htri
      have hdvd : Nat.card (G ⧸ N) ∣ 2 * f := by
        have h' : Nat.card (G ⧸ N) ∣ 2 * Nat.card (K ≃+* K) := hdvd0.trans hout
        rwa [hfcard] at h'
      have hr1 : r.s = 1 := by omega
      have ht : r.t = 2 * r.f := hrowr.1 hr1
      rw [ht, hrf]
      exact hdvd
    · have hout := outer_card_dvd_of_odd_four (Q := Q) h hs hl hc h2 hd htri
      have hdvd : Nat.card (G ⧸ N) ∣ 8 * f := by
        have h' : Nat.card (G ⧸ N) ∣ 8 * Nat.card (K ≃+* K) := hdvd0.trans hout
        rwa [hfcard] at h'
      have hrs' : r.s ≠ 1 := by omega
      rcases hrowr.2 hrs' with hex | ht
      · obtain ⟨hd4, hs0⟩ := hex
        have hd4' : d = 4 := by omega
        have hs0' : s = 0 := by omega
        exact (htri ⟨hd4', by rw [hs, hs0']⟩).elim
      · rw [ht, hrf]
        exact hdvd
  exact quadratic_extension_core N Q h hs hl hc hd htri e hC hRow

/-- Every finite extension with simple socle isomorphic to the paired
quadratic model outside split dimension eight is of HS type, with no
residual-row divisibility input in any characteristic. -/
theorem quadratic_extension_no_split {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  by_cases hp2 : p = 2
  · have he2 : Nat.card K = 2 ^ f := by rw [← hp2]; exact he
    have h2zero : (2 : K) = 0 := two_eq_zero_of_card_eq_two_pow he2 hf
    exact quadratic_extension_char_two N Q h hs hl hc hd htri e hC h2zero
  · have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_card_eq_odd_pow hp he hf hp2
    exact quadratic_extension_odd N Q h hs hl hc hd htri e hC h2ne

/-- The unconditional orthogonal extension theorem outside split dimension
eight: no residual-row divisibility, characteristic or field-data input
remains. -/
theorem quadratic_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (htri : ¬(d = 4 ∧ Module.finrank K E = 0))
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1) :
    CosetIndexRepetition G :=
  quadratic_extension_no_split N Q h hs hl hc hd htri e hC

/-- Weighted middle-field estimate without the outer-solvability step: the
quotient repetition premise is supplied directly, so this version also
applies to the split eight-dimensional triality case. -/
theorem middle_extension_of_repetition {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : Nat}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d) (hu : 2*d+s ≤ 102)
    (hn : 7 ≤ 2*d+s) (e : N ≃* POmega Q d)
    (hq : wcutoff (2*d+s) ≤ Nat.card K)
    (hbound : quotientMassBound (Nat.card (G ⧸ N)) ≤ 8)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  have hi := residual_index Q h hs hl hc hd e
  have ho : Nat.card N ∣ BinaryMass.linearSize (Nat.card K) (2*d+s) := by
    have h0 := (Nat.card_congr e.toEquiv).dvd.trans (ambient_size Q d)
    have hnat : 2*d + Module.finrank K E = 2*d + s := by rw [hs]
    rw [hnat] at h0
    exact h0
  have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hmass := mid_mass_weighted (X := N) (n := 2*d+s) (q := Nat.card K)
    (t := Nat.card (G ⧸ N)) hn hu hq1 hq ho hi hbound
  exact normal_extension N Nat.card_pos.ne' (dvd_refl _) hQ hmass

/-- Assembly including the split eight-dimensional case.  The
non-split branch is `quadratic_extension_no_split`; only the split
eight-dimensional rows, the binary plus-type quotient divisibility and
the split outer-order bound remain as split-specific inputs. -/
theorem quadratic_extension_all {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hRow : (4, Nat.card K, 0) ∈ quadRows.map ExtRow.key →
      ∃ r ∈ quadRows, r.key = (4, Nat.card K, 0) ∧ Nat.card (G ⧸ N) ∣ r.t)
    (hPlus : d = 4 → s = 0 → Nat.card K = 2 → Nat.card (G ⧸ N) ∣ 6)
    (hOuter : d = 4 → Module.finrank K E = 0 →
      Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K))
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  obtain ⟨p, f, hp, he, hf⟩ := exists_prime_pow_card K
  have ho : s = 1 → p ≠ 2 := by
    intro hs1
    exact ne_two_of_two_ne_zero hp he hf (hc hs1)
  by_cases ht : d = 4 ∧ Module.finrank K E = 0
  · obtain ⟨hd4, hf0⟩ := ht
    have hOuter' : Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K) :=
      hOuter hd4 hf0
    subst hd4
    have hs0 : s = 0 := hs.symm.trans hf0
    subst hs0
    by_cases hK2 : Nat.card K = 2
    · have hD := hPlus rfl rfl hK2
      exact exception_binary_plus_eight N Q h hs hK2 e hD
    · by_cases hwide : 100 ≤ lengthBits (Nat.card K) 4
      · have ht' := quotient_le_lengthBits_sq N Q (by omega : 3 ≤ 4) e hC hOuter' hwide
        exact wide_extension_repetition Q N e (by omega) (by omega) hwide ht' hQ
      · have hwide' : lengthBits (Nat.card K) 4 < 100 := Nat.lt_of_not_ge hwide
        by_cases hq : wcutoff (2 * 4 + 0) ≤ Nat.card K
        · have hbound := quotient_mass_le_eight N Q (by omega : 3 ≤ 4) e hC hOuter' hwide'
          exact middle_extension_of_repetition N Q h hs hl hc hd (by decide) (by decide)
            e hq hbound hQ
        · have hqsmall : Nat.card K < wcutoff (2 * 4 + 0) := Nat.lt_of_not_ge hq
          have hcover := quadCover (d := 4) (q := Nat.card K) (s := 0) (p := p) (f := f)
            hd hl (by decide) hp he hf hqsmall ho
          rcases hcover with hmem | hexc
          · obtain ⟨r, hr, hk, hDiv⟩ := hRow hmem
            exact table_extension_quad N Q h hs hl hc hd e ⟨r, hr, hk, hDiv⟩ hQ
          · simp only [extExceptions, List.mem_cons, List.mem_nil_iff, or_false] at hexc
            rcases hexc with h330 | h340 | h322 | h420
            · have hd3 : 4 = 3 := by
                have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h330
                exact this
              omega
            · have hd3 : 4 = 3 := by
                have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h340
                exact this
              omega
            · have hd3 : 4 = 3 := by
                have := congrArg (fun x : ℕ × ℕ × ℕ => x.1) h322
                exact this
              omega
            · have hK2' : Nat.card K = 2 := by
                have hh := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h420
                simpa using hh
              exact (hK2 hK2').elim
  · exact quadratic_extension_no_split N Q h hs hl hc hd (fun hh => ht hh) e hC

/-- The split eight-dimensional branch of the quadratic extension theorem
reduced to the two structural facts about its outer automorphism group: the
manuscript multiple divides its order, and the outer group is solvable. -/
theorem quadratic_extension_all_of_split {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E) [IsSimpleGroup N] {s d : ℕ}
    (h : Q.Anisotropic) (hs : Module.finrank K E = s) (hl : s ≤ 2)
    (hc : s = 1 → (2 : K) ≠ 0) (hd : 3 ≤ d)
    (e : N ≃* POmega Q d)
    (hC : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    (hSplitDvd : d = 4 → Module.finrank K E = 0 →
      Nat.card (OuterAut (POmega Q d)) ∣
        6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K))
    (hSplitSolv : d = 4 → Module.finrank K E = 0 →
      Group.IsSolvable (OuterAut (POmega Q d))) :
    CosetIndexRepetition G := by
  by_cases ht : d = 4 ∧ Module.finrank K E = 0
  · obtain ⟨hd4, hf0⟩ := ht
    have hs0 : s = 0 := by omega
    haveI : Finite (OuterAut (POmega Q d)) :=
      inferInstanceAs (Finite ((MulAut (POmega Q d)) ⧸ innerAut (POmega Q d)))
    haveI : Nonempty (OuterAut (POmega Q d)) := ⟨1⟩
    have hq1 : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have hOuter : d = 4 → Module.finrank K E = 0 →
        Nat.card (OuterAut (POmega Q d)) ≤ 24 * Nat.card (K ≃+* K) := by
      intro h1 h2
      have hdvd := hSplitDvd h1 h2
      have hposR : 0 < 6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) := by
        have hpowpos : 0 < Nat.card K ^ 4 - 1 := by
          have h2 : 2 ≤ Nat.card K := hq1
          have hpow : 2 ^ 4 ≤ Nat.card K ^ 4 := Nat.pow_le_pow_left h2 4
          norm_num at hpow
          omega
        have hgcdpos : 0 < Nat.gcd 4 (Nat.card K ^ 4 - 1) := by
          rw [Nat.gcd_comm]
          exact Nat.gcd_pos_of_pos_left 4 hpowpos
        haveI : Nonempty (K ≃+* K) := ⟨1⟩
        have hcardpos : 0 < Nat.card (K ≃+* K) := Nat.card_pos
        positivity
      have hle : Nat.card (OuterAut (POmega Q d)) ≤
          6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) :=
        Nat.le_of_dvd hposR hdvd
      have hgcd : Nat.gcd 4 (Nat.card K ^ 4 - 1) ≤ 4 :=
        Nat.le_of_dvd (by decide : 0 < 4) (Nat.gcd_dvd_left 4 _)
      calc Nat.card (OuterAut (POmega Q d))
          ≤ 6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) := hle
        _ ≤ 6 * 4 * Nat.card (K ≃+* K) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hgcd)
        _ = 24 * Nat.card (K ≃+* K) := by ring
    have hPlus : d = 4 → s = 0 → Nat.card K = 2 →
        Nat.card (G ⧸ N) ∣ 6 := by
      intro _ _ hK2
      have hAut : Nat.card (K ≃+* K) = 1 := by
        have hle : Nat.card (K ≃+* K) ≤ 1 :=
          ringAut_card_le_one_of_card_two (K := K) hK2
        haveI : Nonempty (K ≃+* K) := ⟨1⟩
        have hpos : 0 < Nat.card (K ≃+* K) := Nat.card_pos
        omega
      have hdvd := hSplitDvd hd4 hf0
      have hKpow : Nat.card K ^ 4 - 1 = 15 := by rw [hK2]; decide
      rw [hKpow, hAut] at hdvd
      have hdvd6 : Nat.card (OuterAut (POmega Q d)) ∣ 6 := by
        simpa using hdvd
      have hq := quotient_card_dvd_outer N hC
      have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
        Nat.card_congr (outerAutCongr e).toEquiv
      rw [hcongr] at hq
      exact hq.trans hdvd6
    have hQ : CosetIndexRepetition (G ⧸ N) := by
      haveI : Group.IsSolvable (OuterAut (POmega Q d)) := hSplitSolv hd4 hf0
      haveI : Group.IsSolvable (OuterAut N) := Group.isSolvable_of_isSolvable_injective
        (f := (outerAutCongr e).toMonoidHom) (outerAutCongr e).injective
      haveI : Group.IsSolvable (G ⧸ N) := quotient_solvable_of_outer N hC
      exact cosetIndexRepetition_of_solvable (G ⧸ N)
    have hRow : (4, Nat.card K, 0) ∈ quadRows.map ExtRow.key →
        ∃ r ∈ quadRows, r.key = (4, Nat.card K, 0) ∧ Nat.card (G ⧸ N) ∣ r.t := by
      intro hmem
      obtain ⟨r, hr, hk⟩ := List.mem_map.mp hmem
      refine ⟨r, hr, hk, ?_⟩
      have hrd : r.d = 4 := congrArg (fun x : ℕ × ℕ × ℕ => x.1) hk
      have hrq : r.q = Nat.card K := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hk
      have hrs : r.s = 0 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hk
      have hacc := quadRows_valid r hr
      have htag : BinaryGeometry.fastPrime r.p = true ∧ r.q = r.p ^ r.f := by
        unfold ExtRow.Accepted at hacc
        try dsimp only at hacc
        exact ⟨hacc.1, hacc.2.1⟩
      have hpprime : r.p.Prime := BinaryGeometry.fastPrime_sound r.p htag.1
      have hrqpow : r.q = r.p ^ r.f := htag.2
      have hrfpos : 0 < r.f := by
        by_contra hfz
        have hf0' : r.f = 0 := by omega
        rw [hf0', pow_zero] at hrqpow
        have : Nat.card K = 1 := by rw [← hrq, hrqpow]
        omega
      have hfrow : Nat.card (K ≃+* K) = r.f :=
        fieldAut_card_eq hpprime (hrq.symm.trans hrqpow) hrfpos
      have hrow := of_decide_eq_true
        (List.all_eq_true.mp quadRows_split_t r hr) hrd
      have hrt : r.t = 6 * Nat.gcd 4 (r.q ^ 4 - 1) * r.f := hrow hrs
      have hdvd0 := quotient_card_dvd_outer N hC
      have hcongr : Nat.card (OuterAut N) = Nat.card (OuterAut (POmega Q d)) :=
        Nat.card_congr (outerAutCongr e).toEquiv
      rw [hcongr] at hdvd0
      have hdvd := hSplitDvd hd4 hf0
      have hcomb : Nat.card (G ⧸ N) ∣
          6 * Nat.gcd 4 (Nat.card K ^ 4 - 1) * Nat.card (K ≃+* K) :=
        hdvd0.trans hdvd
      rw [hrt, hrq, ← hfrow]
      exact hcomb
    exact quadratic_extension_all N Q h hs hl hc hd e hC
      hRow hPlus hOuter hQ
  · exact quadratic_extension_no_split N Q h hs hl hc hd
      (fun hh => ht hh) e hC

#print axioms fieldAut_card_eq
#print axioms f_le_lengthBits
#print axioms f_le_forty_eight_of_lengthBits_lt
#print axioms quotient_card_le_outer
#print axioms quotient_card_le_outer_mul_fieldAut
#print axioms quotient_le_lengthBits_sq
#print axioms quotient_mass_le_eight
#print axioms lengthBits_ge_hundred

#print axioms exists_prime_pow_card
#print axioms ne_two_of_two_ne_zero
#print axioms eq_two_of_two_eq_zero
#print axioms fieldAut_card_le_lengthBits
#print axioms fieldAut_card_le_forty_eight_of_lengthBits_lt
#print axioms two_eq_zero_of_card_eq_two_pow
#print axioms quadRows_even_t
#print axioms quadratic_extension_char_two
#print axioms two_ne_zero_of_card_eq_odd_pow
#print axioms quadRows_odd_t
#print axioms quadratic_extension_odd
#print axioms quadratic_extension_no_split
#print axioms quadRows_split_t
#print axioms quadratic_extension_all_of_split

#print axioms exception_binary_minus_eight
#print axioms exception_binary_plus_eight
#print axioms quadratic_extension
#print axioms middle_extension_of_repetition
#print axioms quadratic_extension_all

end
end HS.AlmostSimple.Quadratic
