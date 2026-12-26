import Bobbies.SentinelPlan
import Bobbies.SwapLocal
namespace Bobbies

def swapStart (c : Nat) := sentStart c true
def swapRoundBit (k : Nat) (r : Bool) : Bool := if k=0∨k=4 then true else if k=2∨k=5 then false else r

def swapFixed (c : Nat) : Nat→State
  | 0 => (fixedRound (swapStart c) .right).getD (swapStart c)
  | k+1 => let v:=swapFixed c k; (fixedRound (recolor v (swapRoundBit k v.red)) swapDirs[k]!).getD v

theorem swap_fixed_first (c : Nat) (hc:c=1590∨c=251) :
    fixedControllerNotGoal (swapStart c)=true ∧ fixedRound (swapStart c) .right=some (swapFixed c 0) ∧ normalizedGates (swapFixed c 0) := by
  unfold normalizedGates; rcases hc with rfl|rfl <;> native_decide

theorem swap_fixed_each (c : Nat) (hc:c=1590∨c=251) (k : Fin 7) :
    fixedControllerNotGoal (swapFixed c k.val)=true ∧
    normalizedGates (swapFixed c k.val) ∧
    (∀ a,fixedTick (recolor (swapFixed c k.val) (swapRoundBit k.val (swapFixed c k.val).red)) 2 swapDirs[k.val]! =some a→normalizedGates a) ∧
    fixedRound (recolor (swapFixed c k.val) (swapRoundBit k.val (swapFixed c k.val).red)) swapDirs[k.val]! =some (swapFixed c (k.val+1)) ∧
    normalizedGates (swapFixed c (k.val+1)) := by
  have aux : ∀ c, (c=1590∨c=251) → ∀ k : Fin 7,
      (fixedTick (recolor (swapFixed c k.val) (swapRoundBit k.val (swapFixed c k.val).red)) 2 swapDirs[k.val]!).isSome=true ∧
      normalizedGates ((fixedTick (recolor (swapFixed c k.val) (swapRoundBit k.val (swapFixed c k.val).red)) 2 swapDirs[k.val]!).getD (swapFixed c k.val)) := by
    intro c hc; unfold normalizedGates; rcases hc with rfl|rfl <;> native_decide
  have h:=aux c hc k
  have hBasic : fixedControllerNotGoal (swapFixed c k.val)=true ∧ normalizedGates (swapFixed c k.val) ∧
      fixedRound (recolor (swapFixed c k.val) (swapRoundBit k.val (swapFixed c k.val).red)) swapDirs[k.val]! =some (swapFixed c (k.val+1)) ∧
      normalizedGates (swapFixed c (k.val+1)) := by
    clear h; unfold normalizedGates; rcases hc with rfl|rfl <;> revert k <;> native_decide
  refine ⟨hBasic.1,hBasic.2.1,?_,hBasic.2.2⟩
  intro a ha; rw [ha] at h; exact h.2

theorem swap_fixed_last (c : Nat) (hc:c=1590∨c=251) : atomicFixed .swap true (swapStart c)=some (swapFixed c 7) := by
  rcases hc with rfl|rfl <;> native_decide
end Bobbies
