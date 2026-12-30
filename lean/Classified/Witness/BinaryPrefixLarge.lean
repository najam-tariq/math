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

private theorem check31 : PrefixCheck 31 12
    [(2,465), (3,21), (5,8), (7,11), (11,3), (13,2), (17,3), (19,1), (23,2), (29,1), (31,6), (41,1), (43,2), (47,1), (73,3), (89,2), (113,1), (127,4), (151,2), (233,1), (241,1), (257,1), (331,1), (337,1), (601,1), (683,1), (1103,1), (1801,1), (2089,1), (2731,1), (8191,2), (131071,1), (178481,1), (262657,1), (524287,1), (2147483647,1)] := by decide +kernel

private theorem check32 : PrefixCheck 32 12
    [(2,496), (3,22), (5,9), (7,11), (11,3), (13,2), (17,4), (19,1), (23,2), (29,1), (31,6), (41,1), (43,2), (47,1), (73,3), (89,2), (113,1), (127,4), (151,2), (233,1), (241,1), (257,2), (331,1), (337,1), (601,1), (683,1), (1103,1), (1801,1), (2089,1), (2731,1), (8191,2), (65537,1), (131071,1), (178481,1), (262657,1), (524287,1), (2147483647,1)] := by decide +kernel

theorem binary_31_32 {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 31≤n) (hn' : n≤32) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  interval_cases n
  · exact prefix_extension N (by decide) e hC check31
  · exact prefix_extension N (by decide) e hC check32

#print axioms binary_31_32

end HS.AlmostSimple.BinaryGeometry
