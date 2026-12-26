import Bobbies.EndToEnd

namespace Bobbies

-- Exhaustive finite permutation-and-cursor checks, in the actual packed
-- board, not just comparison with an abstract controller.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stageAudit4 : stageAudit 4 = true := by native_decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stageAudit5 : stageAudit 5 = true := by native_decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem stageAudit6 : stageAudit 6 = true := by native_decide

end Bobbies
