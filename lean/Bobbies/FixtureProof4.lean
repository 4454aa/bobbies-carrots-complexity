import Bobbies.Fixtures
namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certified4 : (case4.check = true) := by native_decide
theorem shortest4 : case4.Claim := fixture_sound certified4
end Bobbies
