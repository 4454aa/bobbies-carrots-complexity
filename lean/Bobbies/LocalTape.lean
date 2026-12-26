import Bobbies.Rules

namespace Bobbies

-- A red button is active exactly when it matches the shared phase.
-- Visiting it leaves the other button active, independent of the
-- previous phase.
def press (active button : Bool) : Bool := if active=button then !active else active

theorem press_complement (active button : Bool) :
    press active button = !button := by cases active <;> cases button <;> decide

theorem two_button_order (active first : Bool) :
    press (press active first) (!first) = first := by
  rw [press_complement, Bool.not_not]

-- Literal first-six-column window of the data tape, unchanged for
-- every room with at least three slots. Other records use the ring
-- floor in Ring.lean; the following words never leave this window
-- except for their independent ordinary-ring motions.
def tapeWindow : List String :=
  [">>>>>>","^ >> #","^ R<r#","^ @ @ ","#r^###","##^###","##^<<<","######","######","o#####"]
def windowBoard : Board := Board.ofRows tapeWindow
def windowState (first : Bool) (bit : Bool) : State :=
  {(windowBoard.start (if first then [0,1] else [1,0])) with red := bit}

theorem swap_window_complete :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let s := windowState first bit
      let t := action windowBoard s "RULURLDD"
      t.pos == s.pos.reverse)) = true := by native_decide

theorem numeric_window_complete :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let s := windowState first bit
      let t := action windowBoard s "UD"
      t.pos == s.pos && (windowBoard.tile t (2*6+2) == 'R') == first)) = true := by native_decide

def ordinaryGuard : List String :=
  ["######","v<<<##","v>> ##",">o<@-X","###-##","###X##","######","######","######","######"]
def sentinelGuard : List String :=
  ["########",">R>>>>>v","^>>v#v <","^^#vv@-X","^^ o<-##","^<<##X##","########","########","########","########"]

def sentinelChart : Board := Board.ofRows
  ((tapeWindow.zip sentinelGuard).map (fun (a,b) => a ++ "#" ++ b))

-- Before checking the sentinel, its reference guard is on local (3,4).
-- The sentinel acts after that guard; ordinary data labels act before it.
def sentinelState (case : Nat) (phase : Bool) : State :=
  let left := 3*15+2; let right := 3*15+4; let ref := 4*15+7+3
  let ps := match case with
    | 0 => #[right,ref,left]   -- left slot contains the sentinel
    | 1 => #[left,ref,right]   -- right slot contains the sentinel
    | 2 => #[left,right,ref]   -- neither slot contains it
    | _ => #[right,left,ref]
  ⟨ps.map some,phase,if phase then 3 else 0⟩

theorem sentinel_window_complete :
    (List.range 4).all (fun c => [false,true].all (fun bit =>
      let s := sentinelState c bit
      let t := action sentinelChart s "LDRRL"
      (sentinelChart.tile t (2*15+2) == 'R') == (c==0) &&
      t.pos.contains (some (3*15+2)) && t.pos.contains (some (3*15+4)) &&
      t.pos.contains (some (3*15+7+5)))) = true := by native_decide

-- A local guard is evaluated by its individual serial phase, even when
-- it temporarily stands on its target. Global victory is not checked
-- until all compulsory goals are covered.
def guardRun (b : Board) : State → List Dir → Option State
  | s, [] => some s
  | s, d::ds => do
    let t ← phase b 0 (b.grid.size*8*2^b.gates.length+1) [] s d
    guardRun b t ds

def guardState (b : Board) (bit : Bool) : State :=
  {b.start with red:=bit,turn:=if bit then 2^b.gates.length-1 else 0}

def guardResult (b : Board) (bit : Bool) (w : String) : Option (Option Nat) :=
  (guardRun b (guardState b bit) (w.toList.map Dir.read)).map (fun t => t.pos.getD 0 none)

theorem wrong_compare_twice_fatal :
    guardResult (Board.ofRows ordinaryGuard) false "RR" = some none ∧
    guardResult (Board.ofRows ordinaryGuard) true "DD" = some none ∧
    guardResult (Board.ofRows sentinelGuard) false "RR" = some none ∧
    guardResult (Board.ofRows sentinelGuard) true "DD" = some none := by native_decide

theorem correct_compare_returns :
    guardResult (Board.ofRows ordinaryGuard) false "DDLR" = some (some (3*6+1)) ∧
    guardResult (Board.ofRows ordinaryGuard) true "RRLL" = some (some (3*6+1)) ∧
    guardResult (Board.ofRows sentinelGuard) false "DDLR" = some (some (4*8+3)) ∧
    guardResult (Board.ofRows sentinelGuard) true "RRLRLL" = some (some (4*8+3)) := by native_decide

end Bobbies
