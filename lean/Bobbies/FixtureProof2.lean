import Bobbies.Fixtures
namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certified2 : (case2.check = true) := by native_decide
theorem shortest2 : case2.Claim := fixture_sound certified2
end Bobbies
