import Bobbies.Fixtures
namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem certified6 : (case6.check = true) := by native_decide
theorem shortest6 : case6.Claim := fixture_sound certified6
end Bobbies
