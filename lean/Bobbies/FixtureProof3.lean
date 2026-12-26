import Bobbies.Fixtures
namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certified3 : (case3.check = true) := by native_decide
theorem shortest3 : case3.Claim := fixture_sound certified3
end Bobbies
