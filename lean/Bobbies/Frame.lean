import Bobbies.LocalTape
import Bobbies.Ring

namespace Bobbies

-- During every local operation, far records all have the same offset
-- from their even-numbered home cells. One serial rabbit may be at its
-- new offset while a later rabbit is still at its old offset.
theorem distinct_far_cells {i j : Nat} {u v : Int}
    (h : i≠j) (huv : -1≤u-v ∧ u-v≤1) :
    2*(i:Int)+u ≠ 2*(j:Int)+v := by omega

-- The actual far floor row has ordinary adjacent cells, a wall above
-- except the two far return-belt cells (which bounce back), and a wall
-- below unless at the last odd cell. Only these four local contacts are
-- used by the three short operation words; D at the last odd cell is
-- deliberately excluded since that enters a return belt.
def FarStep (s : Nat) (x : Int) (d : Dir) (y : Int) : Prop :=
  match d with
  | .right => 5≤x ∧ x<2*(s:Int)+1 ∧ y=x+1
  | .left => 5<x ∧ x≤2*(s:Int)+1 ∧ y=x-1
  | .up => 5≤x ∧ x≤2*(s:Int)+1 ∧ y=x
  | .down => 5≤x ∧ x≤2*(s:Int) ∧ y=x

inductive FarPath (s : Nat) : Int → List Dir → Int → Prop
  | nil x : FarPath s x [] x
  | cons : FarStep s x d y → FarPath s y ds z → FarPath s x (d::ds) z

theorem far_swap (s : Nat) (x : Int) (h : 6≤x ∧ x≤2*(s:Int)) :
    FarPath s x ("RULURLDD".toList.map Dir.read) x := by
  change FarPath s x [.right,.up,.left,.up,.right,.left,.down,.down] x
  refine .cons (y:=x+1) ?_ (.cons (y:=x+1) ?_ (.cons (y:=x) ?_ (.cons (y:=x) ?_
    (.cons (y:=x+1) ?_ (.cons (y:=x) ?_ (.cons (y:=x) ?_ (.cons (y:=x) ?_ (.nil _))))))))
  all_goals simp [FarStep] <;> omega

theorem far_numeric (s : Nat) (x : Int) (h : 6≤x ∧ x≤2*(s:Int)) :
    FarPath s x ("UD".toList.map Dir.read) x := by
  change FarPath s x [.up,.down] x
  refine .cons (y:=x) ?_ (.cons (y:=x) ?_ (.nil _))
  all_goals simp [FarStep] <;> omega

theorem far_sentinel (s : Nat) (x : Int) (h : 6≤x ∧ x≤2*(s:Int)) :
    FarPath s x ("LDRRL".toList.map Dir.read) x := by
  change FarPath s x [.left,.down,.right,.right,.left] x
  refine .cons (y:=x-1) ?_ (.cons (y:=x-1) ?_ (.cons (y:=x) ?_
    (.cons (y:=x+1) ?_ (.cons (y:=x) ?_ (.nil _)))))
  all_goals simp [FarStep] <;> omega

-- Instrument only the reading footprint, not the physical transition.
-- Test every microstep of the actual local charts. This rules out an
-- apparent wall caused merely by chopping off a neighboring far record.
def safeProbe (b : Board) (s : State) (i : Nat) (d : Dir) (bound : Nat) : Bool :=
  match s.pos.getD i none with
  | none => true
  | some p =>
    let x:=p%b.width
    x<bound && (d != .right || x+1<bound) && (d != .left || x>0)

def checkedPhase (b : Board) (i : Nat) (bounded : Bool) (bound : Nat) :
    Nat → List Mark → State → Dir → Option State
  | 0,_,_,_ => none
  | fuel+1, seen,s,d =>
    if bounded && !safeProbe b s i d bound then none else
    if seen.contains (mark s i d) then none else
    match micro b s i d with
    | none => some s
    | some (t,none) => some t
    | some (t,some e) => checkedPhase b i bounded bound fuel (mark s i d::seen) t e

def checkedRound (b : Board) (isData : List Nat) (bound : Nat) (d : Dir) :
    List Nat → State → Option State
  | [],s => some s
  | i::is,s => do
      let t ← checkedPhase b i (isData.contains i) bound
        (b.grid.size*8*2^b.gates.length+1) [] s d
      checkedRound b isData bound d is t

def checkedWord (b : Board) (isData : List Nat) :
    List (Dir × Nat) → State → Option State
  | [],s => some s
  | (d,bound)::ds,s => do
    let t ← checkedRound b isData bound d (List.range s.pos.size) s
    checkedWord b isData ds t

def annotated (word : String) (bounds : List Nat) : List (Dir × Nat) :=
  (word.toList.map Dir.read).zip bounds

-- Minimum x of any far record (whether before or after its own turn).
theorem swap_probe_frame :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let s:=windowState first bit
      checkedWord windowBoard [0,1] (annotated "RULURLDD" [6,7,6,6,6,6,6,6]) s ==
        some (action windowBoard s "RULURLDD"))) = true := by native_decide

theorem numeric_probe_frame :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let s:=windowState first bit
      checkedWord windowBoard [0,1] (annotated "UD" [6,6]) s ==
        some (action windowBoard s "UD"))) = true := by native_decide

theorem sentinel_probe_frame :
    (List.range 4).all (fun c => [false,true].all (fun bit =>
      let s:=sentinelState c bit
      let isData:=if c<2 then [0,2] else [0,1]
      checkedWord sentinelChart isData (annotated "LDRRL" [5,5,5,6,6]) s ==
        some (action sentinelChart s "LDRRL"))) = true := by native_decide

end Bobbies
