import Witness.LanfordBulkPrefix080To087Cut11Data

namespace FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem analyticEntry : BulkEntryCheck datum := by
  have hHigh : datum.right≤lanfordDepth32High := by
    norm_num [BulkCell.right,datum,bulkGrid,lanfordDepth32High]
  exact ⟨by decide +kernel,hHigh,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms analyticEntry

end FeigenbaumTangency.LanfordGrid.BulkPrefix080To087Cut11
