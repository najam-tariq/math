module

public import Witness.PrefixCheck

@[expose] public section

/-! Numerical certificates for the 26 sporadic orders and the Tits order.
Orders: Garonzi–Margolis, arXiv:2509.25118v2, Table 1. Indices below
are sufficient cutoffs computed from the divisor bound, NOT group-theory
statements about actual subgroups. M24 is handled separately. -/
namespace HS.AlmostSimple

noncomputable section
open Function


/-- Names for arithmetic rows, not models of the simple groups. -/
inductive AtlasRow where
  | M11
  | M12
  | M22
  | M23
  | M24
  | J1
  | J2
  | HS
  | J3
  | McL
  | He
  | Ru
  | Suz
  | ON
  | Co3
  | Co2
  | Fi22
  | HN
  | Ly
  | Th
  | Fi23
  | Co1
  | J4
  | Fi24
  | B
  | M
  | Tits
  deriving DecidableEq, Repr

namespace AtlasRow

def size : AtlasRow → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .M22 => 443520
  | .M23 => 10200960
  | .M24 => 244823040
  | .J1 => 175560
  | .J2 => 604800
  | .HS => 44352000
  | .J3 => 50232960
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ON => 460815505920
  | .Co3 => 495766656000
  | .Co2 => 42305421312000
  | .Fi22 => 64561751654400
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .Fi23 => 4089470473293004800
  | .Co1 => 4157776806543360000
  | .J4 => 86775571046077562880
  | .Fi24 => 1255205709190661721292800
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000
  | .Tits => 17971200

def cutoff : AtlasRow → ℕ
  | .M11 => 11
  | .M12 => 12
  | .M22 => 19
  | .M23 => 23
  | .M24 => 28
  | .J1 => 16
  | .J2 => 17
  | .HS => 23
  | .J3 => 18
  | .McL => 29
  | .He => 28
  | .Ru => 33
  | .Suz => 43
  | .ON => 46
  | .Co3 => 41
  | .Co2 => 41
  | .Fi22 => 43
  | .HN => 43
  | .Ly => 56
  | .Th => 58
  | .Fi23 => 82
  | .Co1 => 71
  | .J4 => 71
  | .Fi24 => 127
  | .B => 222
  | .M => 576
  | .Tits => 16

def doubledFactors : AtlasRow → List (ℕ × ℕ)
  | .M11 => [(2,5), (3,2), (5,1), (11,1)]
  | .M12 => [(2,7), (3,3), (5,1), (11,1)]
  | .M22 => [(2,8), (3,2), (5,1), (7,1), (11,1)]
  | .M23 => [(2,8), (3,2), (5,1), (7,1), (11,1), (23,1)]
  | .M24 => [(2,11), (3,3), (5,1), (7,1), (11,1), (23,1)]
  | .J1 => [(2,4), (3,1), (5,1), (7,1), (11,1), (19,1)]
  | .J2 => [(2,8), (3,3), (5,2), (7,1)]
  | .HS => [(2,10), (3,2), (5,3), (7,1), (11,1)]
  | .J3 => [(2,8), (3,5), (5,1), (17,1), (19,1)]
  | .McL => [(2,8), (3,6), (5,3), (7,1), (11,1)]
  | .He => [(2,11), (3,3), (5,2), (7,3), (17,1)]
  | .Ru => [(2,15), (3,3), (5,3), (7,1), (13,1), (29,1)]
  | .Suz => [(2,14), (3,7), (5,2), (7,1), (11,1), (13,1)]
  | .ON => [(2,10), (3,4), (5,1), (7,3), (11,1), (19,1), (31,1)]
  | .Co3 => [(2,11), (3,7), (5,3), (7,1), (11,1), (23,1)]
  | .Co2 => [(2,19), (3,6), (5,3), (7,1), (11,1), (23,1)]
  | .Fi22 => [(2,18), (3,9), (5,2), (7,1), (11,1), (13,1)]
  | .HN => [(2,15), (3,6), (5,6), (7,1), (11,1), (19,1)]
  | .Ly => [(2,9), (3,7), (5,6), (7,1), (11,1), (31,1), (37,1), (67,1)]
  | .Th => [(2,16), (3,10), (5,3), (7,2), (13,1), (19,1), (31,1)]
  | .Fi23 => [(2,19), (3,13), (5,2), (7,1), (11,1), (13,1), (17,1), (23,1)]
  | .Co1 => [(2,22), (3,9), (5,4), (7,2), (11,1), (13,1), (23,1)]
  | .J4 => [(2,22), (3,3), (5,1), (7,1), (11,3), (23,1), (29,1), (31,1), (37,1), (43,1)]
  | .Fi24 => [(2,22), (3,16), (5,2), (7,3), (11,1), (13,1), (17,1), (23,1), (29,1)]
  | .B => [(2,42), (3,13), (5,6), (7,2), (11,1), (13,1), (17,1), (19,1), (23,1), (31,1), (47,1)]
  | .M => [(2,47), (3,20), (5,9), (7,6), (11,2), (13,3), (17,1), (19,1), (23,1), (29,1), (31,1), (41,1), (47,1), (59,1), (71,1)]
  | .Tits => [(2,12), (3,3), (5,2), (13,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem arithmetic (r : AtlasRow) :
    verifiesTail (r.size * 2) r.cutoff r.doubledFactors = true := by
  cases r <;> decide +kernel

theorem strict (r : AtlasRow) :
    orderTail (r.size * 2) r.cutoff < r.size * 2 :=
  verifiesTail_sound (arithmetic r)

theorem extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : AtlasRow) (hs : Nat.card N = r.size) (hq : Nat.card (G ⧸ N) ∣ 2)
    (hm : ∀ U : Subgroup N, U ≠ ⊤ → r.cutoff ≤ U.index) :
    CosetIndexRepetition G := by
  apply extension_distinct_tail N Nat.prime_two (e:=1) (by simpa using hq) hm
  rw [pow_one,hs]
  exact r.strict

#print axioms arithmetic
#print axioms strict
#print axioms extension
end AtlasRow

end

end HS.AlmostSimple
