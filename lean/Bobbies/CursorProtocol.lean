import Bobbies.Cursor
import Bobbies.Protocol

namespace Bobbies

def cursorBlock (a : List Nat) : List Nat :=
  match a with
  | [] => []
  | x::xs =>
    match chooseCursor (scanAux [] x xs) with
    | some z => contents (carryAux z.left z.focus z.right)
    | none => carry (a.length-1) a -- initial full carry before the first scan

theorem choose_none (z : Cursor) (h : chooseCursor z = none) : z.right=[] := by
  cases z with
  | mk l x r =>
    cases r with
    | nil => rfl
    | cons y ys =>
      cases ys <;> simp [chooseCursor] at h

theorem cursorBlock_eq (a : List Nat) (h : 2≤a.length) :
    cursorBlock a = controllerCycle a := by
  cases a with
  | nil => simp at h
  | cons x xs =>
    simp only [cursorBlock]
    cases he : chooseCursor (scanAux [] x xs) with
    | some z =>
      exact (cursor_block_correct x xs h he).trans (cycle_eq _ h).symm
    | none =>
      have hs := (scan_halt_iff x xs).mp (choose_none _ he)
      have hh : select (x::xs) = (x::xs).length-1 := by
        rw [select_eq,hs]
        simp
      unfold controllerCycle
      rw [hh]

def executeCursor : List Nat → List Event → Option (List Nat × Nat)
  | a,[] => some (a,0)
  | a,.idle::es => do
      let (b,k)←executeCursor a es
      return (b,k+1)
  | _,.fatal::_ => none
  | a,.advance::es => do
      let (b,k)←executeCursor (cursorBlock a) es
      return (b,k+blockCost a)

theorem execute_cursor_equiv (a : List Nat) (es : List Event) (h : 2≤a.length) :
    executeCursor a es = execute a es := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | fatal => rfl
    | idle => simp [executeCursor,execute,ih _ h]
    | advance =>
      simp only [executeCursor,execute,cursorBlock_eq a h]
      rw [ih (controllerCycle a) (by rw [cycle_length];exact h)]

theorem cursor_protocol_minimum (n : Nat) (hn : 3≤n) :
    (∃ es : List Event, 0<advances es ∧ executeCursor (startPerm n) es = some (startPerm n,optimum n)) ∧
    ∀ (es : List Event) (k : Nat), 0<advances es →
      executeCursor (startPerm n) es = some (startPerm n,k) → optimum n≤k := by
  have hs : 2≤(startPerm n).length := by simpa [startPerm] using (show 2≤n by omega)
  simpa only [execute_cursor_equiv _ _ hs] using normalized_minimum n hn

def halted : List Nat → Prop
  | [] => True
  | x::xs => (scanAux [] x xs).right=[]

theorem halt_iff_return (n : Nat) (hn : 2≤n) {a : List Nat}
    (hp : a.Perm (startPerm n)) : halted a ↔ a=startPerm n := by
  cases a with
  | nil =>
    have h0 := hp.length_eq
    simp [startPerm] at h0
    omega
  | cons x xs => exact physical_scan_halts_iff hp

theorem first_cursor_halt (n : Nat) (hn : 2≤n) :
    halted (orbit (fac n) (startPerm n)) ∧
    ∀ k, 0<k → k<fac n → ¬halted (orbit k (startPerm n)) := by
  have hp : 2≤(startPerm n).length := by simpa [startPerm] using hn
  constructor
  · exact (halt_iff_return n hn (orbit_perm _ hp _)).mpr (external_coollex_cycle n hn).1
  · intro k h0 hk h
    exact (external_coollex_cycle n hn).2 k h0 hk ((halt_iff_return n hn (orbit_perm _ hp _)).mp h)

end Bobbies
