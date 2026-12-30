module
public import Bridge.Growth
public import Bridge.PrimeTail
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem certLarge8 : Estimate (groupOrder (2^3) .f4Twisted) (outer .f4Twisted (2^3) 3) 106
    [(2,36),(3,5),(5,2),(7,2),(13,2),(19,1),(37,1),(109,1)] := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,36),(3,5),(5,2),(7,2),(13,2),(19,1),(37,1),(109,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
#print axioms certLarge8

theorem certLarge32 : Estimate (groupOrder (2^5) .f4Twisted) (outer .f4Twisted (2^5) 5) 65
    [(2,60),(3,3),(5,4),(11,2),(13,1),(31,2),(41,2),(61,1),(331,1),(1321,1)] := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,60),(3,3),(5,4),(11,2),(13,1),(31,2),(41,2),(61,1),(331,1),(1321,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
#print axioms certLarge32

theorem certLarge128 : Estimate (groupOrder (2^7) .f4Twisted) (outer .f4Twisted (2^7) 7) 31
    [(2,84),(3,3),(5,2),(13,1),(29,2),(43,2),(113,2),(127,2),(1429,1),(5419,1),(14449,1)] := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,84),(3,3),(5,2),(13,1),(29,2),(43,2),(113,2),(127,2),(1429,1),(5419,1),(14449,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
#print axioms certLarge128

end HS.Classified
