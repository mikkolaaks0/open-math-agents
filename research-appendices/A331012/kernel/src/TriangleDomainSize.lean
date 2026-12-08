import TriangleCodeDefs

namespace TriangleRecords

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certified_domain_size : totalCount = 1060532 := by decide +kernel

end TriangleRecords
