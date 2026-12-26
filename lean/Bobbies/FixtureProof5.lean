import Bobbies.Fixtures
namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certified5 : (case5.check = true) := by native_decide
theorem shortest5 : case5.Claim := fixture_sound certified5
end Bobbies
