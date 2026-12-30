module

public import Witness.BinaryPrefix

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem check11 : PrefixCheck 11 8
    [(2,55), (3,6), (5,2), (7,3), (11,1), (17,1), (23,1), (31,2), (73,1), (89,1), (127,1)] := by decide +kernel

private theorem check12 : PrefixCheck 12 9
    [(2,66), (3,8), (5,3), (7,4), (11,1), (13,1), (17,1), (23,1), (31,2), (73,1), (89,1), (127,1)] := by decide +kernel

private theorem check13 : PrefixCheck 13 9
    [(2,78), (3,8), (5,3), (7,4), (11,1), (13,1), (17,1), (23,1), (31,2), (73,1), (89,1), (127,1), (8191,1)] := by decide +kernel

private theorem check14 : PrefixCheck 14 10
    [(2,91), (3,9), (5,3), (7,4), (11,1), (13,1), (17,1), (23,1), (31,2), (43,1), (73,1), (89,1), (127,2), (8191,1)] := by decide +kernel

private theorem check15 : PrefixCheck 15 10
    [(2,105), (3,9), (5,3), (7,5), (11,1), (13,1), (17,1), (23,1), (31,3), (43,1), (73,1), (89,1), (127,2), (151,1), (8191,1)] := by decide +kernel

private theorem check16 : PrefixCheck 16 10
    [(2,120), (3,10), (5,4), (7,5), (11,1), (13,1), (17,2), (23,1), (31,3), (43,1), (73,1), (89,1), (127,2), (151,1), (257,1), (8191,1)] := by decide +kernel

private theorem check17 : PrefixCheck 17 10
    [(2,136), (3,10), (5,4), (7,5), (11,1), (13,1), (17,2), (23,1), (31,3), (43,1), (73,1), (89,1), (127,2), (151,1), (257,1), (8191,1), (131071,1)] := by decide +kernel

private theorem check18 : PrefixCheck 18 10
    [(2,153), (3,13), (5,4), (7,6), (11,1), (13,1), (17,2), (19,1), (23,1), (31,3), (43,1), (73,2), (89,1), (127,2), (151,1), (257,1), (8191,1), (131071,1)] := by decide +kernel

private theorem check19 : PrefixCheck 19 10
    [(2,171), (3,13), (5,4), (7,6), (11,1), (13,1), (17,2), (19,1), (23,1), (31,3), (43,1), (73,2), (89,1), (127,2), (151,1), (257,1), (8191,1), (131071,1), (524287,1)] := by decide +kernel

private theorem check20 : PrefixCheck 20 11
    [(2,190), (3,14), (5,6), (7,6), (11,2), (13,1), (17,2), (19,1), (23,1), (31,4), (41,1), (43,1), (73,2), (89,1), (127,2), (151,1), (257,1), (8191,1), (131071,1), (524287,1)] := by decide +kernel

theorem binary_11_20 {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 11≤n) (hn' : n≤20) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  interval_cases n
  · exact prefix_extension N (by decide) e hC check11
  · exact prefix_extension N (by decide) e hC check12
  · exact prefix_extension N (by decide) e hC check13
  · exact prefix_extension N (by decide) e hC check14
  · exact prefix_extension N (by decide) e hC check15
  · exact prefix_extension N (by decide) e hC check16
  · exact prefix_extension N (by decide) e hC check17
  · exact prefix_extension N (by decide) e hC check18
  · exact prefix_extension N (by decide) e hC check19
  · exact prefix_extension N (by decide) e hC check20

#print axioms binary_11_20

end HS.AlmostSimple.BinaryGeometry
