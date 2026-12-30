import Witness.LanfordBulkPrefix100To102Cut12Cell100Complete
import Witness.LanfordBulkPrefix100To102Cut12Cell101Complete
import Witness.LanfordBulkPrefix100To102Cut12Cell102Complete

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12
open Set

theorem reference : LanfordShellReference (Icc ((28393621:ℝ)/10^8) ((29893621:ℝ)/10^8)) :=
  BulkPrefix100To102Cut12Cell100.reference.join_closed (BulkPrefix100To102Cut12Cell101.reference.join_closed (BulkPrefix100To102Cut12Cell102.reference))

#print axioms reference

end FeigenbaumTangency.LanfordGrid.BulkPrefix100To102Cut12
