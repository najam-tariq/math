module

public import Witness.UnitLucas

@[expose] public section

namespace HS.AlmostSimple.Hermitian

def lowPool : List Lucas := [
  ⟨1041421,11,[2,2,3,5,17,1021]⟩,
  ⟨1238411,6,[2,5,59,2099]⟩,
  ⟨1824841,13,[2,2,2,3,3,5,37,137]⟩,
  ⟨2383081,11,[2,2,2,3,5,7,2837]⟩,
  ⟨3341101,6,[2,2,3,5,5,7,37,43]⟩,
  ⟨3416953,13,[2,2,2,3,7,11,43,43]⟩,
  ⟨4778021,2,[2,2,5,13,17,23,47]⟩,
  ⟨13842121,7,[2,2,2,3,5,31,61,61]⟩]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
theorem lowPool_valid : lowPool.all (fun a => a.test lowPool)=true := by
  decide +kernel

#print axioms lowPool_valid
end HS.AlmostSimple.Hermitian
