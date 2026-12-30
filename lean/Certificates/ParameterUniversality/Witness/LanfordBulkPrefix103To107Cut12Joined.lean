import Witness.LanfordBulkPrefix103To107Cut12Cell103Complete
import Witness.LanfordBulkPrefix103To107Cut12Cell104Complete
import Witness.LanfordBulkPrefix103To107Cut12Cell105Complete
import Witness.LanfordBulkPrefix103To107Cut12Cell106Complete
import Witness.LanfordBulkPrefix103To107Cut12Cell107Complete

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12
open Set

theorem reference : LanfordShellReference (Icc ((29893621:ℝ)/10^8) ((32393621:ℝ)/10^8)) :=
  BulkPrefix103To107Cut12Cell103.reference.join_closed (BulkPrefix103To107Cut12Cell104.reference.join_closed (BulkPrefix103To107Cut12Cell105.reference.join_closed (BulkPrefix103To107Cut12Cell106.reference.join_closed (BulkPrefix103To107Cut12Cell107.reference))))

#print axioms reference

end FeigenbaumTangency.LanfordGrid.BulkPrefix103To107Cut12
