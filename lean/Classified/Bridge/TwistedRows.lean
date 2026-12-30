module
public import Bridge.FieldTable

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 2048

@[expose] def eGraphCut : ℕ → ℕ
  | _ => 12

@[expose] def eGraphrows : TestTable
  | 2 => (341, [(2,36), (3,9), (5,2), (7,2), (11,1), (13,1), (17,1), (19,1)])
  | 4 => (673, [(2,72), (3,6), (5,7), (7,2), (13,3), (17,2), (37,1), (41,1), (109,1), (241,1), (257,1)])
  | 8 => (1079, [(2,108), (3,15), (5,2), (7,4), (11,1), (13,2), (17,1), (19,3), (37,1), (73,2), (109,1), (241,1), (331,1), (87211,1)])
  | 3 => (367, [(2,19), (3,36), (5,2), (7,3), (13,2), (19,1), (37,1), (41,1), (61,1), (73,1)])
  | 9 => (505, [(2,21), (3,72), (5,7), (7,2), (13,2), (17,1), (41,2), (73,3), (193,1), (1181,1), (6481,1), (530713,1)])
  | 5 => (190, [(2,17), (3,9), (5,36), (7,3), (13,2), (31,2), (313,1), (521,1), (601,1), (5167,1)])
  | 7 => (430, [(2,25), (3,6), (5,4), (7,36), (11,1), (13,1), (19,2), (43,3), (181,1), (191,1), (1201,1), (117307,1)])
  | 11 => (489, [(2,19), (3,9), (5,4), (7,2), (11,36), (13,1), (19,2), (37,3), (61,2), (1117,1), (7321,1), (13421,1), (590077,1)])
  | _ => (0,[])

@[expose] def eGraphCases : List (ℕ × ℕ) := [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(7,1),(11,1)]

theorem eGraphrow2 : testCase .e6Twisted 10 eGraphrows 2 1 := by decide +kernel
theorem eGraphrow4 : testCase .e6Twisted 10 eGraphrows 2 2 := by decide +kernel
theorem eGraphrow8 : testCase .e6Twisted 10 eGraphrows 2 3 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,108),(3,15),(5,2),(7,4),(11,1),(13,2),(17,1),(19,3),(37,1),(73,2),(109,1),(241,1),(331,1),(87211,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem eGraphrow3 : testCase .e6Twisted 10 eGraphrows 3 1 := by decide +kernel
theorem eGraphrow9 : testCase .e6Twisted 10 eGraphrows 3 2 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,21),(3,72),(5,7),(7,2),(13,2),(17,1),(41,2),(73,3),(193,1),(1181,1),(6481,1),(530713,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem eGraphrow5 : testCase .e6Twisted 10 eGraphrows 5 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,17),(3,9),(5,36),(7,3),(13,2),(31,2),(313,1),(521,1),(601,1),(5167,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem eGraphrow7 : testCase .e6Twisted 10 eGraphrows 7 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,25),(3,6),(5,4),(7,36),(11,1),(13,1),(19,2),(43,3),(181,1),(191,1),(1201,1),(117307,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
theorem eGraphrow11 : testCase .e6Twisted 10 eGraphrows 11 1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,19),(3,9),(5,4),(7,2),(11,36),(13,1),(19,2),(37,3),(61,2),(1117,1),(7321,1),(13421,1),(590077,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]


theorem eGraphcovered {p f : ℕ} (h : (p,f) ∈ eGraphCases) :
    testCase .e6Twisted 10 eGraphrows p f := by
  simp only [eGraphCases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eGraphrow2
  · exact eGraphrow4
  · exact eGraphrow8
  · exact eGraphrow3
  · exact eGraphrow9
  · exact eGraphrow5
  · exact eGraphrow7
  · exact eGraphrow11


theorem eGraphcover : ∀ p ∈ List.range 125, ∀ f ∈ List.range 8,
    p.Prime → 0 < f → firstField .e6Twisted ≤ p^f → p^f < eGraphCut f →
    (p,f) ∈ eGraphCases := by decide +kernel

theorem eGraphcheck : ∀ j ∈ List.range 15, threshold .e6Twisted 10 (eGraphCut (j+1)) (j+1) := by
  decide +kernel

theorem eGraphlimits (f : ℕ) :
    eGraphCut f < 125 ∧ (8 ≤ f → eGraphCut f ≤ 2^f) := by
  by_cases hf : f < 8
  · interval_cases f <;> decide +kernel
  · have hx : eGraphCut f = 12 := by
      rfl
    rw [hx]
    exact ⟨by decide,fun he => le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) he)⟩

#print axioms eGraphcover
#print axioms eGraphcheck
#print axioms eGraphcovered
end HS.Classified
