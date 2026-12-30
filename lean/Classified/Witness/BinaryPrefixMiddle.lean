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

private theorem check21 : PrefixCheck 21 11
    [(2,210), (3,14), (5,6), (7,8), (11,2), (13,1), (17,2), (19,1), (23,1), (31,4), (41,1), (43,1), (73,2), (89,1), (127,3), (151,1), (257,1), (337,1), (8191,1), (131071,1), (524287,1)] := by decide +kernel

private theorem check22 : PrefixCheck 22 11
    [(2,231), (3,15), (5,6), (7,8), (11,2), (13,1), (17,2), (19,1), (23,2), (31,4), (41,1), (43,1), (73,2), (89,2), (127,3), (151,1), (257,1), (337,1), (683,1), (8191,1), (131071,1), (524287,1)] := by decide +kernel

private theorem check23 : PrefixCheck 23 11
    [(2,253), (3,15), (5,6), (7,8), (11,2), (13,1), (17,2), (19,1), (23,2), (31,4), (41,1), (43,1), (47,1), (73,2), (89,2), (127,3), (151,1), (257,1), (337,1), (683,1), (8191,1), (131071,1), (178481,1), (524287,1)] := by decide +kernel

private theorem check24 : PrefixCheck 24 12
    [(2,276), (3,17), (5,7), (7,9), (11,2), (13,2), (17,3), (19,1), (23,2), (31,4), (41,1), (43,1), (47,1), (73,2), (89,2), (127,3), (151,1), (241,1), (257,1), (337,1), (683,1), (8191,1), (131071,1), (178481,1), (524287,1)] := by decide +kernel

private theorem check25 : PrefixCheck 25 12
    [(2,300), (3,17), (5,7), (7,9), (11,2), (13,2), (17,3), (19,1), (23,2), (31,5), (41,1), (43,1), (47,1), (73,2), (89,2), (127,3), (151,1), (241,1), (257,1), (337,1), (601,1), (683,1), (1801,1), (8191,1), (131071,1), (178481,1), (524287,1)] := by decide +kernel

private theorem check26 : PrefixCheck 26 12
    [(2,325), (3,18), (5,7), (7,9), (11,2), (13,2), (17,3), (19,1), (23,2), (31,5), (41,1), (43,1), (47,1), (73,2), (89,2), (127,3), (151,1), (241,1), (257,1), (337,1), (601,1), (683,1), (1801,1), (2731,1), (8191,2), (131071,1), (178481,1), (524287,1)] := by decide +kernel

private theorem check27 : PrefixCheck 27 12
    [(2,351), (3,18), (5,7), (7,10), (11,2), (13,2), (17,3), (19,1), (23,2), (31,5), (41,1), (43,1), (47,1), (73,3), (89,2), (127,3), (151,1), (241,1), (257,1), (337,1), (601,1), (683,1), (1801,1), (2731,1), (8191,2), (131071,1), (178481,1), (262657,1), (524287,1)] := by decide +kernel

private theorem check28 : PrefixCheck 28 12
    [(2,378), (3,19), (5,8), (7,10), (11,2), (13,2), (17,3), (19,1), (23,2), (29,1), (31,5), (41,1), (43,2), (47,1), (73,3), (89,2), (113,1), (127,4), (151,1), (241,1), (257,1), (337,1), (601,1), (683,1), (1801,1), (2731,1), (8191,2), (131071,1), (178481,1), (262657,1), (524287,1)] := by decide +kernel

private theorem check29 : PrefixCheck 29 12
    [(2,406), (3,19), (5,8), (7,10), (11,2), (13,2), (17,3), (19,1), (23,2), (29,1), (31,5), (41,1), (43,2), (47,1), (73,3), (89,2), (113,1), (127,4), (151,1), (233,1), (241,1), (257,1), (337,1), (601,1), (683,1), (1103,1), (1801,1), (2089,1), (2731,1), (8191,2), (131071,1), (178481,1), (262657,1), (524287,1)] := by decide +kernel

private theorem check30 : PrefixCheck 30 12
    [(2,435), (3,21), (5,8), (7,11), (11,3), (13,2), (17,3), (19,1), (23,2), (29,1), (31,6), (41,1), (43,2), (47,1), (73,3), (89,2), (113,1), (127,4), (151,2), (233,1), (241,1), (257,1), (331,1), (337,1), (601,1), (683,1), (1103,1), (1801,1), (2089,1), (2731,1), (8191,2), (131071,1), (178481,1), (262657,1), (524287,1)] := by decide +kernel

theorem binary_21_30 {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 21≤n) (hn' : n≤30) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  interval_cases n
  · exact prefix_extension N (by decide) e hC check21
  · exact prefix_extension N (by decide) e hC check22
  · exact prefix_extension N (by decide) e hC check23
  · exact prefix_extension N (by decide) e hC check24
  · exact prefix_extension N (by decide) e hC check25
  · exact prefix_extension N (by decide) e hC check26
  · exact prefix_extension N (by decide) e hC check27
  · exact prefix_extension N (by decide) e hC check28
  · exact prefix_extension N (by decide) e hC check29
  · exact prefix_extension N (by decide) e hC check30

#print axioms binary_21_30

end HS.AlmostSimple.BinaryGeometry
