import Bobbies.Permutation

namespace Bobbies

-- A carry consists solely of neighboring slot exchanges, not a global
-- permutation assignment.
def carry : Nat → List Nat → List Nat
  | 0,a => a
  | _+1,[] => []
  | k+1,x::xs =>
    match carry k xs with
    | [] => [x]
    | y::ys => y::x::ys

theorem carry_split (pre post : List Nat) (x : Nat) :
    carry pre.length (pre ++ x::post) = x::(pre++post) := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [carry,ih]

theorem carry_eq {k : Nat} {a : List Nat} (h : k < a.length) :
    carry k a = a[k] :: (a.take k ++ a.drop (k+1)) := by
  have hh : (a.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt h)]
  have ht := carry_split (a.take k) (a.drop (k+1)) a[k]
  rw [hh,← List.drop_eq_getElem_cons h,List.take_append_drop] at ht
  exact ht

inductive Adjacent : List Nat → List Nat → Prop
  | head x y xs : Adjacent (x::y::xs) (y::x::xs)
  | tail x : Adjacent a b → Adjacent (x::a) (x::b)

inductive Exchanges : Nat → List Nat → List Nat → Prop
  | zero a : Exchanges 0 a a
  | cons : Adjacent a b → Exchanges k b c → Exchanges (k+1) a c

theorem Exchanges.prefix (x : Nat) (h : Exchanges k a b) :
    Exchanges k (x::a) (x::b) := by
  induction h with
  | zero => exact .zero _
  | cons h _ ih => exact .cons (.tail x h) ih

theorem Exchanges.snoc (h : Exchanges k a b) (e : Adjacent b c) :
    Exchanges (k+1) a c := by
  induction h with
  | zero => exact .cons e (.zero _)
  | cons d _ ih => exact .cons d (ih e)

theorem carry_realized (pre post : List Nat) (x : Nat) :
    Exchanges pre.length (pre ++ x::post) (x::(pre++post)) := by
  induction pre with
  | nil => exact .zero _
  | cons y ys ih =>
    exact (Exchanges.prefix y ih).snoc (.head y x (ys++post))

def compareScan (x : Nat) : List Nat → Nat
  | [] => 1
  | y::ys => if x>y then 1+compareScan y ys else 1

theorem scan_eq (x : Nat) (xs : List Nat) :
    compareScan x xs = descending (x::xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [compareScan,descending,ih]

-- Select the carry position by consecutive adjacent comparisons and a final
-- comparison two slots apart. The cursor's sentinel supplies the end test.
def select (a : List Nat) : Nat :=
  let m := match a with
    | [] => 0
    | x::xs => compareScan x xs
  if m >= a.length-1 then a.length-1
  else if a.getD (m+1) 0 > a.getD (m-1) 0 then m else m+1

def controllerCycle (a : List Nat) : List Nat := carry (select a) a

theorem select_eq (a : List Nat) :
    select a = (let m:=descending a; if m >= a.length-1 then a.length-1
       else if a.getD (m+1) 0 > a.getD (m-1) 0 then m else m+1) := by
  cases a with
  | nil => simp [select,descending]
  | cons x xs => simp [select,scan_eq]

theorem select_bound (a : List Nat) (h : 2 ≤ a.length) : select a < a.length := by
  rw [select_eq]
  dsimp only
  split <;> try omega
  split <;> omega

theorem cycle_eq (a : List Nat) (h : 2 ≤ a.length) :
    controllerCycle a = cool a := by
  let k := select a
  have hk : k < a.length := select_bound a h
  unfold controllerCycle
  change carry k a = _
  rw [carry_eq hk]
  unfold cool
  dsimp only
  rw [← select_eq]
  change _ = (a[k]?).elim a _
  rw [List.getElem?_eq_getElem hk]
  rfl

theorem cycle_by_adjacent_exchanges (a : List Nat) (h : 2 ≤ a.length) :
    Exchanges (select a) a (cool a) := by
  let k := select a
  have hk : k < a.length := select_bound a h
  have hh : (a.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt hk)]
  have ht := carry_realized (a.take k) (a.drop (k+1)) a[k]
  rw [hh,← List.drop_eq_getElem_cons hk,List.take_append_drop] at ht
  rw [← cycle_eq a h]
  unfold controllerCycle
  change Exchanges k a (carry k a)
  rw [carry_eq hk]
  exact ht

end Bobbies
