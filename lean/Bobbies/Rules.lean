import Std

namespace Bobbies

inductive Dir where | up | down | left | right
  deriving DecidableEq, BEq, Repr, Inhabited

def dirs : List Dir := [.up,.down,.left,.right]
def Dir.read : Char → Dir
  | 'U' => .up | 'D' => .down | 'L' => .left | _ => .right

structure Board where
  width : Nat
  height : Nat
  grid : Array Char
  gates : List Nat
  goals : Array Nat
  deriving Repr

structure State where
  pos : Array (Option Nat)
  red : Bool := false
  turn : Nat := 0
  deriving DecidableEq, BEq, Repr

def Board.ofRows (rows : List String) : Board := Id.run do
  let width := (rows.headD "").length
  let grid := (rows.flatMap String.toList).toArray
  let indices := List.range grid.size
  return ⟨width,rows.length,grid,
    indices.filter (fun i => ['-','|'].contains (grid.getD i '#')),
    (indices.filter (fun i => grid.getD i '#' == 'o')).toArray⟩

def Board.start (b : Board) (order : List Nat := []) : State :=
  let ps := (List.range b.grid.size).filter (fun p => b.grid.getD p '#' == '@')
  ⟨(if order.isEmpty then ps else order.map (fun i => ps.getD i b.grid.size)).map some |>.toArray,false,0⟩

def rot : Char → Char
  | '-' => '|' | '|' => '-' | 'R' => 'r' | 'r' => 'R' | c => c

def Board.tile (b : Board) (s : State) (p : Nat) : Char :=
  let c := b.grid.getD p '#'
  let g := b.gates.idxOf p
  if g < b.gates.length then if s.turn.testBit g then rot c else c
  else if c == 'R' || c == 'r' then if s.red then rot c else c
  else if c == '@' then ' ' else c

def Board.neighbor (b : Board) (p : Nat) (d : Dir) : Option Nat :=
  let x := p % b.width; let y := p / b.width
  if p >= b.grid.size then none else match d with
  | .up => if y > 0 then some (p-b.width) else none
  | .down => if y+1 < b.height then some (p+b.width) else none
  | .left => if x > 0 then some (p-1) else none
  | .right => if x+1 < b.width then some (p+1) else none

def permits : Char → Dir → Bool
  | '-', d => d == .left || d == .right
  | '|', d => d == .up || d == .down
  | _, _ => true

def belt : Char → Option Dir
  | '^' => some .up | 'v' => some .down | '<' => some .left | '>' => some .right | _ => none

def living (s : State) : Nat := (s.pos.toList.filter Option.isSome).length

def lost (b : Board) (s : State) : Bool := living s < b.goals.size
def won (b : Board) (s : State) : Bool :=
  !lost b s && b.goals.all (fun g => s.pos.contains (some g))

/-- One rabbit's elementary arrival. Other rabbits stay stationary in serial mode. -/
def micro (b : Board) (s : State) (i : Nat) (d : Dir) : Option (State × Option Dir) := do
  let p ← s.pos.getD i none
  let q ← b.neighbor p d
  let a := b.tile s p; let c := b.tile s q
  if c == '#' || c == '.' || s.pos.contains (some q) ||
      !permits a d || !permits c d then none else
  let g := b.gates.idxOf p
  let turn := if g < b.gates.length then s.turn.xor (2^g) else s.turn
  if c == 'X' then some ({s with pos := s.pos.set! i none, turn := turn},none)
  else
    let (r,t) := if c == 'R' then (!s.red,turn.xor (2^b.gates.length-1)) else (s.red,turn)
    some ({pos := s.pos.set! i (some q), red := r, turn := t},belt c)

abbrev Mark := Option Nat × Dir × Bool × Nat
def mark (s : State) (i : Nat) (d : Dir) : Mark := (s.pos.getD i none,d,s.red,s.turn)

/-- The finite visited-state check reproduces conveyor-cycle rollback. -/
def phase (b : Board) (i : Nat) : Nat → List Mark → State → Dir → Option State
  | 0, _, _, _ => none
  | fuel+1, seen, s, d =>
    if seen.contains (mark s i d) then none else
    match micro b s i d with
    | none => some s
    | some (t,none) => some t
    | some (t,some e) => if lost b t then some t else
      phase b i fuel (mark s i d :: seen) t e

def serial (b : Board) (d : Dir) (fuel : Nat) : List Nat → State → Option State
  | [], s => some s
  | i::is, s =>
    if lost b s then some s else
    if (s.pos.getD i none).isNone then serial b d fuel is s else do
      let t ← phase b i fuel [] s d
      serial b d fuel is t

/-- An input is a round, not a conveyor microstep. Unbounded visits are never
needed: during one rabbit's phase the position, direction, red bit and gate
bits describe the changing part, giving the bound below. -/
def step (b : Board) (s : State) (d : Dir) : State × Bool :=
  if lost b s || won b s then (s,false)
  else match serial b d (b.grid.size * 8 * 2^b.gates.length + 1)
      (List.range s.pos.size) s with
  | some t => (t,false)
  | none => (s,true)

def run (b : Board) : State → List Dir → State
  | s, [] => s
  | s, d::ds => run b (step b s d).1 ds

def action (b : Board) (s : State) (word : String) : State :=
  run b s (word.toList.map Dir.read)

theorem rollback_identity {b s d} (h : (step b s d).2 = true) :
    (step b s d).1 = s := by
  unfold step at *
  split at h <;> simp_all
  split at h <;> simp_all

theorem run_append (b : Board) (s : State) (a c : List Dir) :
    run b s (a ++ c) = run b (run b s a) c := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [run, ih]

end Bobbies
