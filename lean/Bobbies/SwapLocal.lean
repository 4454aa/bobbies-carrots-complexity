import Bobbies.PairFrame
namespace Bobbies
-- Positions of the original left and right data records after each primitive
-- input of RULURLDD in the two-slot active window. The first R is a ring shift.
def swapLeft : Array Nat := #[21,14,13,7,10,10,16,22]
def swapRight : Array Nat := #[23,23,22,16,16,14,20,20]
def swapDirs : Array Dir := #[.up,.left,.up,.right,.left,.down,.down]
def swapLoc (k : Nat) (left : Bool) : Nat := (if left then swapLeft else swapRight)[k]!
def swapBit (k : Nat) (left r : Bool) : Bool :=
  if k=0 && left then true else if k=2 && !left then false else if k=4 && !left then true else if k=5 && left then false else r

def swapLocalBefore (k : Nat) (left otherDone r : Bool) : State :=
  ⟨#[some (swapLoc k left),some (swapLoc (if otherDone then k+1 else k) (!left))],r,0⟩
def swapLocalAfter (k : Nat) (left otherDone r : Bool) : State :=
  ⟨#[some (swapLoc (k+1) left),some (swapLoc (if otherDone then k+1 else k) (!left))],swapBit k left r,0⟩

theorem swap_local_micro (k : Fin 7) (left otherDone r : Bool) :
    windowBoundAudit 0 6 16 [] (swapLocalBefore k.val left otherDone r) swapDirs[k.val]! =true ∧
    phase windowBoard 0 16 [] (swapLocalBefore k.val left otherDone r) swapDirs[k.val]! =some (swapLocalAfter k.val left otherDone r) := by
  revert k left otherDone r; native_decide
end Bobbies
