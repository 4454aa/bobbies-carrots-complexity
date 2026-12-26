import Bobbies.Rules

namespace Bobbies

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def descending : List Nat → Nat
  | [] => 0
  | [x] => 1
  | x::y::xs => if x > y then 1+descending (y::xs) else 1

/-- Inverse of the prefix rotation in Holroyd–Ruskey–Williams (2012). -/
def cool (a : List Nat) : List Nat :=
  let m := descending a
  let n := a.length
  let k := if m >= n-1 then n-1
    else if a.getD (m+1) 0 > a.getD (m-1) 0 then m else m+1
  (a[k]?).elim a (fun x => x :: (a.take k ++ a.drop (k+1)))

def startPerm (n : Nat) : List Nat := (List.range n).reverse.map (·+1)

def orbit : Nat → List Nat → List Nat
  | 0,a => a
  | k+1,a => orbit k (cool a)

-- External theorem only: inverse orientation of Holroyd, Ruskey, Williams,
-- "Shorthand Universal Cycles for Permutations", Algorithmica 64 (2012),
-- §5.3; DOI 10.1007/s00453-011-9544-z. The rule lists all n! permutations
-- in one cyclic orbit, so the inverse has the same first return.
theorem external_coollex_cycle (n : Nat) (hn : 2 ≤ n) :
    orbit (fac n) (startPerm n) = startPerm n ∧
    ∀ k, 0 < k → k < fac n → orbit k (startPerm n) ≠ startPerm n := by
  sorry

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => simp [fac]
  | succ n ih => simpa [fac] using Nat.mul_pos (by omega : 0 < n+1) ih

inductive Event | advance | idle | fatal
  deriving DecidableEq, BEq, Repr

def advances : List Event → Nat
  | [] => 0
  | .advance::xs => 1+advances xs
  | _::xs => advances xs

def good (w : List Event) : Prop := Event.fatal ∉ w

def complete (n : Nat) (w : List Event) : Prop :=
  good w ∧ 0 < advances w ∧ orbit (advances w) (startPerm n) = startPerm n

theorem advances_le (w : List Event) : advances w ≤ w.length := by
  induction w with
  | nil => simp [advances]
  | cons e es ih => cases e <;> simp [advances] <;> omega

theorem mandatory_checkpoints {n : Nat} (hn : 2 ≤ n) {w : List Event}
    (hw : complete n w) : fac n ≤ advances w := by
  by_cases h : fac n ≤ advances w
  · exact h
  · have hk : advances w < fac n := by omega
    exact False.elim ((external_coollex_cycle n hn).2 _ hw.2.1 hk hw.2.2)

theorem advance_replicate (k : Nat) :
    advances (List.replicate k .advance) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, advances, ih, Nat.add_comm]

theorem checkpoint_minimum (n : Nat) (hn : 2 ≤ n) :
    (∃ w : List Event, complete n w ∧ w.length = fac n) ∧
    ∀ w : List Event, complete n w → fac n ≤ w.length := by
  constructor
  · refine ⟨List.replicate (fac n) .advance, ?_, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [good]
    · simpa [advance_replicate] using fac_pos n
    · simpa [advance_replicate] using (external_coollex_cycle n hn).1
  · intro w hw
    exact Nat.le_trans (mandatory_checkpoints hn hw) (advances_le w)

-- A factorial lower bound already has the superexponential order required.
theorem fac_tail (n k : Nat) : n^k * fac n ≤ fac (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (n^(k+1))*fac n ≤ fac ((n+k)+1)
    simp only [fac, Nat.pow_succ]
    have h := Nat.mul_le_mul (show n ≤ n+k+1 by omega) ih
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

theorem fac_superexp (n : Nat) : (n/2)^(n/2) ≤ fac n := by
  have h := fac_tail (n/2) (n-n/2)
  rw [show n/2 + (n-n/2) = n by omega] at h
  have f := fac_pos (n/2)
  have h1 : (n/2)^(n-n/2) ≤ fac n := by
    exact Nat.le_trans (by simpa using Nat.mul_le_mul_left ((n/2)^(n-n/2)) (show 1 ≤ fac (n/2) by omega)) h
  by_cases hn : n/2=0
  · simp [hn]
    exact fac_pos n
  · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h1

def tick : Dir → Nat
  | .right | .down => 1
  | _ => 0
def ticks (ds : List Dir) : Nat := (ds.map tick).sum
def periodTarget (t : Nat) : Bool := [2,3,5,7].all (fun p => t % p == p-1)

theorem period_209 : periodTarget 209 = true ∧
    (List.range 209).all (fun t => !(periodTarget t)) = true := by native_decide

theorem tick_bound (ds : List Dir) : ticks ds ≤ ds.length := by
  induction ds with
  | nil => simp [ticks]
  | cons d ds ih => cases d <;> simp [ticks,tick,List.sum_cons] at * <;> omega

theorem period_lower (ds : List Dir) (h : periodTarget (ticks ds) = true) :
    209 ≤ ds.length := by
  by_cases hh : 209 ≤ ds.length
  · exact hh
  · have h0 : ticks ds < 209 := by have := tick_bound ds; omega
    have hm : ticks ds ∈ List.range 209 := List.mem_range.mpr h0
    have hx := List.all_eq_true.mp period_209.2 (ticks ds) hm
    simp [h] at hx

theorem period_witness : ticks (List.replicate 209 .right) = 209 ∧
    periodTarget (ticks (List.replicate 209 .right)) = true := by native_decide

end Bobbies
