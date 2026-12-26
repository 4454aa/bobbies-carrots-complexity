import Bobbies.LocalTape
import Bobbies.Ring

namespace Bobbies

def pointDir (p : Slot n) : Dir → Slot n
  | .left => leftCell p | .right => rightCell p | _ => p
def pointWord (p : Slot n) : List Dir → Slot n
  | [] => p
  | d::ds => pointWord (pointDir p d) ds

-- The actual compiler folds these three consecutive direction words.
-- The ring interpretation is independent of the slot count.
theorem fold_h_ring (p : Slot n) :
    pointWord p ("DDLRLL".toList.map Dir.read) =
      pointWord p ("DDLL".toList.map Dir.read) := by
  simp [pointWord,pointDir,Dir.read,left_right,right_left,String.toList]
theorem fold_v_ring (p : Slot n) :
    pointWord p ("RRLLRR".toList.map Dir.read) =
      pointWord p ("RRLR".toList.map Dir.read) := by
  simp [pointWord,pointDir,Dir.read,left_right,right_left,String.toList]
theorem fold_sv_ring (p : Slot n) :
    pointWord p ("RRLRLLRR".toList.map Dir.read) =
      pointWord p ("RRLR".toList.map Dir.read) := by
  simp [pointWord,pointDir,Dir.read,left_right,right_left,String.toList]

def localGuardResult (rows : List String) (p : Nat) (phase : Bool) (w : String) : Option State :=
  let b:=Board.ofRows rows
  guardRun b ⟨#[some p],phase,if phase then 2^b.gates.length-1 else 0⟩ (w.toList.map Dir.read)

theorem fold_guards :
    localGuardResult ordinaryGuard (3*6+3) false "DDLRLL" = localGuardResult ordinaryGuard (3*6+3) false "DDLL" ∧
    localGuardResult sentinelGuard (4*8+3) false "DDLRLL" = localGuardResult sentinelGuard (4*8+3) false "DDLL" ∧
    localGuardResult ordinaryGuard (3*6+3) true "RRLLRR" = localGuardResult ordinaryGuard (3*6+3) true "RRLR" ∧
    localGuardResult sentinelGuard (4*8+3) true "RRLLRR" = localGuardResult sentinelGuard (4*8+3) true "RRLR" ∧
    localGuardResult sentinelGuard (3*8+5) true "RRLRLLRR" = localGuardResult sentinelGuard (3*8+5) true "RRLR" ∧
    localGuardResult ordinaryGuard (3*6+1) true "RRLRLLRR" = localGuardResult ordinaryGuard (3*6+1) true "RRLR" := by native_decide

end Bobbies
