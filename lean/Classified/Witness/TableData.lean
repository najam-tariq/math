module

public import Witness.TableCertificate
public import Witness.SmallQuotients

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple

/-- The six residual classical rows and the thirteen sporadic/Tits rows in the
archived evidence table, with each maximal order factored to make Lean's
numerical check tractable. This is input data, not a subgroup classification. -/
def citedOrderTables : List OrderTable := [
  ⟨"L3(2)", 168, 2,
    [[(2,3), (3,1)],
     [(3,1), (7,1)]]⟩,
  ⟨"L3(3)", 5616, 2,
    [[(2,4), (3,3)],
     [(3,1), (13,1)],
     [(2,3), (3,1)]]⟩,
  ⟨"L3(4)", 20160, 12,
    [[(2,6), (3,1), (5,1)],
     [(2,3), (3,2), (5,1)],
     [(2,3), (3,1), (7,1)],
     [(2,3), (3,2)]]⟩,
  ⟨"L4(3)", 6065280, 4,
    [[(2,4), (3,6), (13,1)],
     [(2,7), (3,4), (5,1)],
     [(2,6), (3,6)],
     [(2,6), (3,2), (5,1)],
     [(2,4), (3,2), (5,1)],
     [(2,6), (3,2)]]⟩,
  ⟨"L5(2)", 9999360, 2,
    [[(2,10), (3,2), (5,1), (7,1)],
     [(2,10), (3,2), (7,1)],
     [(5,1), (31,1)]]⟩,
  ⟨"L6(2)", 20158709760, 2,
    [[(2,15), (3,2), (5,1), (7,1), (31,1)],
     [(2,15), (3,3), (5,1), (7,1)],
     [(2,15), (3,2), (7,2)],
     [(2,9), (3,4), (5,1), (7,1)],
     [(2,7), (3,4), (5,1), (7,1)],
     [(2,7), (3,2), (7,2)],
     [(2,3), (3,3), (7,2)]]⟩,
  ⟨"M12", 95040, 2,
    [[(2,4), (3,2), (5,1), (11,1)],
     [(2,5), (3,2), (5,1)],
     [(2,2), (3,1), (5,1), (11,1)],
     [(2,4), (3,3)],
     [(2,4), (3,1), (5,1)],
     [(2,6), (3,1)],
     [(2,3), (3,2)]]⟩,
  ⟨"M22", 443520, 2,
    [[(2,6), (3,2), (5,1), (7,1)],
     [(2,7), (3,2), (5,1)],
     [(2,3), (3,2), (5,1), (7,1)],
     [(2,7), (3,1), (5,1)],
     [(2,6), (3,1), (7,1)],
     [(2,4), (3,2), (5,1)],
     [(2,2), (3,1), (5,1), (11,1)]]⟩,
  ⟨"J2", 604800, 2,
    [[(2,5), (3,3), (7,1)],
     [(2,4), (3,3), (5,1)],
     [(2,7), (3,1), (5,1)],
     [(2,7), (3,2)],
     [(2,4), (3,2), (5,1)],
     [(2,3), (3,1), (5,2)],
     [(2,4), (3,1), (7,1)],
     [(2,2), (3,1), (5,2)],
     [(2,2), (3,1), (5,1)]]⟩,
  ⟨"HS", 44352000, 2,
    [[(2,7), (3,2), (5,1), (7,1), (11,1)],
     [(2,5), (3,2), (5,3), (7,1)],
     [(2,7), (3,2), (5,1), (7,1)],
     [(2,8), (3,2), (5,1)],
     [(2,9), (3,1), (7,1)],
     [(2,4), (3,2), (5,1), (11,1)],
     [(2,9), (3,1), (5,1)],
     [(2,6), (3,2), (5,1)],
     [(2,4), (3,1), (5,2)]]⟩,
  ⟨"J3", 50232960, 2,
    [[(2,5), (3,1), (5,1), (17,1)],
     [(2,2), (3,2), (5,1), (19,1)],
     [(2,6), (3,2), (5,1)],
     [(2,4), (3,2), (17,1)],
     [(2,4), (3,3), (5,1)],
     [(2,3), (3,5)],
     [(2,7), (3,1), (5,1)],
     [(2,7), (3,2)]]⟩,
  ⟨"McL", 898128000, 2,
    [[(2,7), (3,6), (5,1), (7,1)],
     [(2,7), (3,2), (5,1), (7,1), (11,1)],
     [(2,4), (3,2), (5,3), (7,1)],
     [(2,4), (3,6), (5,1)],
     [(2,7), (3,2), (5,1), (7,1)],
     [(2,4), (3,2), (5,1), (11,1)],
     [(2,3), (3,1), (5,3)]]⟩,
  ⟨"He", 4030387200, 2,
    [[(2,9), (3,2), (5,2), (17,1)],
     [(2,9), (3,3), (5,1), (7,1)],
     [(2,10), (3,3), (5,1)],
     [(2,10), (3,1), (7,1)],
     [(2,4), (3,1), (7,3)],
     [(2,4), (3,3), (5,1), (7,1)],
     [(2,1), (3,2), (7,3)],
     [(2,6), (3,2), (7,1)],
     [(2,3), (3,2), (7,2)],
     [(2,4), (3,1), (5,2)]]⟩,
  ⟨"Suz", 448345497600, 2,
    [[(2,12), (3,3), (5,2), (7,1), (13,1)],
     [(2,8), (3,7), (5,1), (7,1)],
     [(2,10), (3,5), (5,1), (11,1)],
     [(2,13), (3,4), (5,1)],
     [(2,4), (3,7), (5,1), (11,1)],
     [(2,8), (3,3), (5,2), (7,1)],
     [(2,13), (3,3), (5,1)],
     [(2,9), (3,3), (5,1), (7,1)],
     [(2,13), (3,2), (5,1)],
     [(2,7), (3,3), (5,1), (11,1)],
     [(2,6), (3,7)],
     [(2,6), (3,3), (5,2)],
     [(2,6), (3,4), (5,1)],
     [(2,5), (3,3), (13,1)],
     [(2,3), (3,1), (5,2), (13,1)],
     [(2,3), (3,2), (5,1), (7,1)]]⟩,
  ⟨"ON", 460815505920, 2,
    [[(2,6), (3,2), (7,3), (19,1)],
     [(2,3), (3,1), (5,1), (7,1), (11,1), (19,1)],
     [(2,9), (3,2), (5,1), (7,1)],
     [(2,6), (3,4), (5,1)],
     [(2,5), (3,1), (5,1), (31,1)],
     [(2,9), (3,1), (7,1)],
     [(2,4), (3,2), (5,1), (11,1)],
     [(2,3), (3,2), (5,1), (7,1)]]⟩,
  ⟨"Fi22", 64561751654400, 2,
    [[(2,16), (3,6), (5,1), (7,1), (11,1)],
     [(2,9), (3,9), (5,1), (7,1), (13,1)],
     [(2,13), (3,6), (5,2), (7,1)],
     [(2,17), (3,2), (5,1), (7,1), (11,1)],
     [(2,15), (3,4), (5,1), (7,1)],
     [(2,17), (3,4), (5,1)],
     [(2,9), (3,7), (5,1), (7,1)],
     [(2,11), (3,3), (5,2), (13,1)],
     [(2,17), (3,3), (5,1)],
     [(2,8), (3,9)],
     [(2,8), (3,4), (5,2), (7,1)],
     [(2,6), (3,3), (5,1), (11,1)]]⟩,
  ⟨"HN", 273030912000000, 2,
    [[(2,9), (3,5), (5,2), (7,1), (11,1)],
     [(2,11), (3,2), (5,3), (7,1), (11,1)],
     [(2,9), (3,5), (7,1), (19,1)],
     [(2,14), (3,2), (5,2)],
     [(2,6), (3,2), (5,4), (7,1)],
     [(2,7), (5,6)],
     [(2,12), (3,4), (5,1)],
     [(2,9), (3,4), (5,2)],
     [(2,14), (3,2), (7,1)],
     [(2,4), (3,1), (5,6)],
     [(2,7), (3,3), (5,1), (11,1)],
     [(2,7), (3,6)],
     [(2,4), (3,6), (5,1)]]⟩,
  ⟨"F3+", 1255205709190661721292800, 2,
    [[(2,18), (3,13), (5,2), (7,1), (11,1), (13,1), (17,1), (23,1)],
     [(2,19), (3,9), (5,2), (7,1), (11,1), (13,1)],
     [(2,13), (3,14), (5,2), (7,1), (13,1)],
     [(2,20), (3,6), (5,2), (7,1), (11,1), (17,1)],
     [(2,9), (3,16), (5,1), (7,1), (13,1)],
     [(2,11), (3,16), (5,1), (11,1)],
     [(2,21), (3,3), (5,1), (7,1), (11,1), (23,1)],
     [(2,18), (3,7), (5,1), (7,1), (11,1)],
     [(2,21), (3,7), (5,1), (7,1)],
     [(2,5), (3,16), (13,1)],
     [(2,6), (3,16), (5,1)],
     [(2,15), (3,7), (5,2), (7,1)],
     [(2,11), (3,3), (5,2), (7,3), (17,1)],
     [(2,21), (3,3), (5,1), (7,1)],
     [(2,8), (3,8), (7,1), (13,1)],
     [(2,9), (3,5), (5,2), (7,1)],
     [(2,6), (3,5), (5,1), (7,1)],
     [(2,4), (3,3), (5,1), (7,2)],
     [(2,6), (3,3), (7,1)],
     [(2,3), (3,1), (7,1), (13,1)],
     [(2,1), (7,1), (29,1)]]⟩,
  ⟨"2F4(2)'", 17971200, 2,
    [[(2,5), (3,3), (13,1)],
     [(2,11), (5,1)],
     [(2,3), (3,1), (5,2), (13,1)],
     [(2,11), (3,1)],
     [(2,5), (3,2), (5,1)],
     [(2,4), (3,1), (5,2)]]⟩
]

/-- Literal claimed sizes and maximal orders from the dossier's
tables.json, together with the manuscript's outer multiples. -/
def citedLiteralOrderTables : List (String × ℕ × ℕ × List ℕ) := [
  ("L3(2)", 168, 2, [24, 21]),
  ("L3(3)", 5616, 2, [432, 39, 24]),
  ("L3(4)", 20160, 12, [960, 360, 168, 72]),
  ("L4(3)", 6065280, 4, [151632, 51840, 46656, 2880, 720, 576]),
  ("L5(2)", 9999360, 2, [322560, 64512, 155]),
  ("L6(2)", 20158709760, 2, [319979520, 30965760, 14450688, 1451520, 362880, 56448, 10584]),
  ("M12", 95040, 2, [7920, 1440, 660, 432, 240, 192, 72]),
  ("M22", 443520, 2, [20160, 5760, 2520, 1920, 1344, 720, 660]),
  ("J2", 604800, 2, [6048, 2160, 1920, 1152, 720, 600, 336, 300, 60]),
  ("HS", 44352000, 2, [443520, 252000, 40320, 11520, 10752, 7920, 7680, 2880, 1200]),
  ("J3", 50232960, 2, [8160, 3420, 2880, 2448, 2160, 1944, 1920, 1152]),
  ("McL", 898128000, 2, [3265920, 443520, 126000, 58320, 40320, 7920, 3000]),
  ("He", 4030387200, 2, [1958400, 483840, 138240, 21504, 16464, 15120, 6174, 4032, 3528, 1200]),
  ("Suz", 448345497600, 2, [251596800, 19595520, 13685760, 3317760, 1924560, 1209600, 1105920, 483840, 368640, 190080, 139968, 43200, 25920, 11232, 7800, 2520]),
  ("ON", 460815505920, 2, [3753792, 175560, 161280, 25920, 14880, 10752, 7920, 2520]),
  ("Fi22", 64561751654400, 2, [18393661440, 4585351680, 1045094400, 454164480, 92897280, 53084160, 39191040, 17971200, 17694720, 5038848, 3628800, 95040]),
  ("HN", 273030912000000, 2, [239500800, 177408000, 16547328, 3686400, 2520000, 2000000, 1658880, 1036800, 1032192, 750000, 190080, 93312, 58320]),
  ("F3+", 1255205709190661721292800, 2, [4089470473293004800, 258247006617600, 89139236659200, 25015379558400, 10028164124160, 4848782653440, 501397585920, 220723937280, 160526499840, 17907435936, 13774950720, 12541132800, 8060774400, 1981808640, 152845056, 21772800, 544320, 105840, 12096, 2184, 406]),
  ("2F4(2)'", 17971200, 2, [11232, 10240, 7800, 6144, 1440, 1200])
]

/-- Independently multiply out the prime-power certificates and match
the exact entries recorded in the attached source data. -/
theorem citedOrderTables_recover_literal :
    citedOrderTables.map (fun r =>
      (r.label,r.size,r.outerMultiple,r.maximalOrders.map factorValue)) = citedLiteralOrderTables := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem citedOrderTables_checked : ∀ r ∈ citedOrderTables, r.Check := by
  have h : (citedOrderTables.all (fun r => decide r.Check)) = true := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem citedOrderTables_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {r : OrderTable} (hr : r ∈ citedOrderTables) (hSize : Nat.card N = r.size)
    (hMax : ∀ H : Subgroup N, IsCoatom H → Nat.card H ∈ r.allowed)
    (hOut : Nat.card (G ⧸ N) ∣ r.outerMultiple)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G :=
  r.extension_of_check N (citedOrderTables_checked r hr) hSize hMax hOut hQ

/-- Separately, the source's A₆ calculation uses a list of all distinct
proper subgroup orders, rather than the union of the maximal divisors. -/
def alternatingSixProperOrders : Finset ℕ :=
  {1,2,3,4,5,6,8,9,10,12,18,24,36,60}

theorem alternatingSix_score :
    ((∑ i ∈ alternatingSixProperOrders, (i : ℚ)) / 360) * quotientMassBound 4 = 77/80 := by
  rw [← Nat.cast_sum]
  decide +kernel

theorem alternatingSix_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hSize : Nat.card N = 360)
    (hOrders : ∀ H : Subgroup N, H ≠ ⊤ → Nat.card H ∈ alternatingSixProperOrders)
    (hOut : Nat.card (G ⧸ N) ∣ 4)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G := by
  have h := kernelMass_le_order_sum (X := N) alternatingSixProperOrders hOrders
  rw [hSize] at h
  have hq : 0 ≤ quotientMassBound 4 := by decide +kernel
  apply normal_extension N (by decide : (4:ℕ) ≠ 0) hOut hQ
  exact (mul_le_mul_of_nonneg_right h hq).trans_lt (by
    rw [Nat.cast_ofNat, alternatingSix_score]
    norm_num)

/-- Every checked table uses a divisor of four as its outer multiple,
except the linear degree-three row over the field of order four. -/
theorem citedOrderTables_outer_divides_four {r : OrderTable} (hr : r ∈ citedOrderTables)
    (h : r.outerMultiple ≠ 12) : r.outerMultiple ∣ 4 := by
  have he : (citedOrderTables.all (fun r => decide (r.outerMultiple = 12 ∨ r.outerMultiple ∣ 4))) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp he r hr) :
    r.outerMultiple = 12 ∨ r.outerMultiple ∣ 4).resolve_left h

/-- For eighteen of the nineteen numerical rows the quotient repetition
premise follows inside Lean from the actual quotient order bound. The
maximal-subgroup classification input remains explicit. -/
theorem citedOrderTables_two_power_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {r : OrderTable} (hr : r ∈ citedOrderTables) (ht : r.outerMultiple ≠ 12)
    (hSize : Nat.card N = r.size)
    (hMax : ∀ H : Subgroup N, IsCoatom H → Nat.card H ∈ r.allowed)
    (hOut : Nat.card (G ⧸ N) ∣ r.outerMultiple) :
    CosetIndexRepetition G := by
  have h : Nat.card (G ⧸ N) ∣ 2^2 := hOut.trans (citedOrderTables_outer_divides_four hr ht)
  exact citedOrderTables_extension N hr hSize hMax hOut
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two h)

theorem alternatingSix_two_power_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hSize : Nat.card N = 360)
    (hOrders : ∀ H : Subgroup N, H ≠ ⊤ → Nat.card H ∈ alternatingSixProperOrders)
    (hOut : Nat.card (G ⧸ N) ∣ 4) : CosetIndexRepetition G :=
  alternatingSix_extension N hSize hOrders hOut
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 2) hOut)

/-- All cited rows, including PSL₃(4), now discharge quotient
repetition from the outer multiple. No claim is made here that the
maximal-subgroup tables cover an arbitrary almost-simple group. -/
theorem citedOrderTables_extension_from_cover {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {r : OrderTable} (hr : r ∈ citedOrderTables)
    (hSize : Nat.card N = r.size)
    (hMax : ∀ H : Subgroup N, IsCoatom H → Nat.card H ∈ r.allowed)
    (hOut : Nat.card (G ⧸ N) ∣ r.outerMultiple) : CosetIndexRepetition G := by
  have h : (citedOrderTables.all (fun r => decide (r.outerMultiple ∣ 12))) = true := by
    decide +kernel
  have ht : r.outerMultiple ∣ 12 := of_decide_eq_true (List.all_eq_true.mp h r hr)
  exact citedOrderTables_extension N hr hSize hMax hOut
    (cosetIndexRepetition_of_card_dvd_twelve (hOut.trans ht))

#print axioms citedOrderTables_recover_literal
#print axioms citedOrderTables_extension_from_cover
#print axioms citedOrderTables_two_power_extension
#print axioms alternatingSix_two_power_extension
#print axioms citedOrderTables_checked
#print axioms citedOrderTables_extension
#print axioms alternatingSix_score
#print axioms alternatingSix_extension

end HS.AlmostSimple
