module

public import Witness.SymplecticMass

set_option backward.privateInPublic true

@[expose] public section
namespace HS.AlmostSimple.BinarySp
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem check3 : Pass 3 4
    [(2,9), (3,4), (5,1), (7,1)] := by decide +kernel

private theorem check4 : Pass 4 5
    [(2,16), (3,5), (5,2), (7,1), (17,1)] := by decide +kernel

private theorem check5 : Pass 5 6
    [(2,25), (3,6), (5,2), (7,1), (11,1), (17,1), (31,1)] := by decide +kernel

private theorem check6 : Pass 6 7
    [(2,36), (3,8), (5,3), (7,2), (11,1), (13,1), (17,1), (31,1)] := by decide +kernel

private theorem check7 : Pass 7 7
    [(2,49), (3,9), (5,3), (7,2), (11,1), (13,1), (17,1), (31,1), (43,1), (127,1)] := by decide +kernel

private theorem check8 : Pass 8 8
    [(2,64), (3,10), (5,4), (7,2), (11,1), (13,1), (17,2), (31,1), (43,1), (127,1), (257,1)] := by decide +kernel

private theorem check9 : Pass 9 8
    [(2,81), (3,13), (5,4), (7,3), (11,1), (13,1), (17,2), (19,1), (31,1), (43,1), (73,1), (127,1), (257,1)] := by decide +kernel

private theorem check10 : Pass 10 9
    [(2,100), (3,14), (5,6), (7,3), (11,2), (13,1), (17,2), (19,1), (31,2), (41,1), (43,1), (73,1), (127,1), (257,1)] := by decide +kernel

private theorem check11 : Pass 11 9
    [(2,121), (3,15), (5,6), (7,3), (11,2), (13,1), (17,2), (19,1), (23,1), (31,2), (41,1), (43,1), (73,1), (89,1), (127,1), (257,1), (683,1)] := by decide +kernel

private theorem check12 : Pass 12 10
    [(2,144), (3,17), (5,7), (7,4), (11,2), (13,2), (17,3), (19,1), (23,1), (31,2), (41,1), (43,1), (73,1), (89,1), (127,1), (241,1), (257,1), (683,1)] := by decide +kernel

private theorem check13 : Pass 13 10
    [(2,169), (3,18), (5,7), (7,4), (11,2), (13,2), (17,3), (19,1), (23,1), (31,2), (41,1), (43,1), (73,1), (89,1), (127,1), (241,1), (257,1), (683,1), (2731,1), (8191,1)] := by decide +kernel

private theorem check14 : Pass 14 10
    [(2,196), (3,19), (5,8), (7,4), (11,2), (13,2), (17,3), (19,1), (23,1), (29,1), (31,2), (41,1), (43,2), (73,1), (89,1), (113,1), (127,2), (241,1), (257,1), (683,1), (2731,1), (8191,1)] := by decide +kernel

private theorem check15 : Pass 15 10
    [(2,225), (3,21), (5,8), (7,5), (11,3), (13,2), (17,3), (19,1), (23,1), (29,1), (31,3), (41,1), (43,2), (73,1), (89,1), (113,1), (127,2), (151,1), (241,1), (257,1), (331,1), (683,1), (2731,1), (8191,1)] := by decide +kernel

private theorem check16 : Pass 16 10
    [(2,256), (3,22), (5,9), (7,5), (11,3), (13,2), (17,4), (19,1), (23,1), (29,1), (31,3), (41,1), (43,2), (73,1), (89,1), (113,1), (127,2), (151,1), (241,1), (257,2), (331,1), (683,1), (2731,1), (8191,1), (65537,1)] := by decide +kernel


theorem finite_mass {X : Type} [Group X] [Finite X] {d : ℕ}
    (hn : 3≤d) (hu : d≤16) (hd : Nat.card X ∣ bound d)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2^(2*d) ≤ 4*H.index) :
    kernelMass X < 1 := by
  interval_cases d
  · exact short check3 hd hi
  · exact short check4 hd hi
  · exact short check5 hd hi
  · exact short check6 hd hi
  · exact short check7 hd hi
  · exact short check8 hd hi
  · exact short check9 hd hi
  · exact short check10 hd hi
  · exact short check11 hd hi
  · exact short check12 hd hi
  · exact short check13 hd hi
  · exact short check14 hd hi
  · exact short check15 hd hi
  · exact short check16 hd hi

#print axioms finite_mass
end HS.AlmostSimple.BinarySp
