import Bobbies.Tape
import Bobbies.Cost

namespace Bobbies

-- A completed program block: scan adjacent records, choose the end case or
-- one extra compare, carry the selected record by successive exchanges.
-- The lengths are the costs of the actual compiled control paths:
-- init 11; carry 21/13; scan 6/4 and 13/13; choose 16/13 and 9/21.
-- The initial full carry and terminal scan are charged together to the
-- unique descending checkpoint.
def blockCost (a : List Nat) : Nat :=
  let n:=a.length; let m:=descending a
  if m=n then 28+40*(n-1)
  else 40*m+13 +
    if m+1=n then 13
    else 16 + if a.getD (m+1) 0 > a.getD (m-1) 0 then 21 else 9

theorem descending_le (a : List Nat) : descending a ≤ a.length := by
  induction a using descending.induct with
  | case1 => decide
  | case2 x => simp [descending]
  | case3 x y xs h ih =>
    simp only [descending,if_pos h,List.length_cons]
    simp only [List.length_cons] at ih
    omega
  | case4 x y xs h =>
    simp [descending,h]

theorem carry_length (k : Nat) (a : List Nat) : (carry k a).length = a.length := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      have hh := ih xs
      simp only [carry]
      split <;> simp_all

theorem cycle_length (a : List Nat) : (controllerCycle a).length = a.length :=
  carry_length _ _

theorem blockCost_pos (a : List Nat) : 1 ≤ blockCost a := by
  unfold blockCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem blockCost_bound (a : List Nat) (h : 2 ≤ a.length) : blockCost a ≤ 70*a.length := by
  have hd := descending_le a
  unfold blockCost
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- The tape-and-guard protocol after the local geometry is contracted.
Each accepted block is computed by the actual local comparison/bubble program,
not defined by a permutation rank or by a requested goal. A wrong decision
commits a fatal guard action. A rollback/idle costs one direction input. -/
def execute : List Nat → List Event → Option (List Nat × Nat)
  | a, [] => some (a,0)
  | a, .idle::es => do
    let (b,k) ← execute a es
    return (b,k+1)
  | _, .fatal::_ => none
  | a, .advance::es => do
    let (b,k) ← execute (controllerCycle a) es
    return (b,k+blockCost a)

def pathCost : Nat → List Nat → Nat
  | 0,_ => 0
  | k+1,a => blockCost a + pathCost k (controllerCycle a)

theorem pathCost_mono (a : List Nat) {n m : Nat} (h : n≤m) :
    pathCost n a ≤ pathCost m a := by
  induction n generalizing m a with
  | zero => simp [pathCost]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [pathCost]
      have h' := ih (controllerCycle a) (m := m) (by omega)
      omega

theorem pathCost_lower (a : List Nat) (n : Nat) : n ≤ pathCost n a := by
  induction n generalizing a with
  | zero => simp [pathCost]
  | succ n ih =>
    simp only [pathCost]
    have := blockCost_pos a
    have := ih (controllerCycle a)
    omega

theorem pathCost_upper (a : List Nat) (n : Nat) (h : 2≤a.length) :
    pathCost n a ≤ 70*a.length*n := by
  induction n generalizing a with
  | zero => simp [pathCost]
  | succ n ih =>
    have h0 := blockCost_bound a h
    have h1 := ih (controllerCycle a) (by rw [cycle_length]; exact h)
    rw [cycle_length] at h1
    simp only [pathCost,Nat.mul_succ]
    omega

theorem execute_sound {a : List Nat} {es : List Event} {b : List Nat} {k : Nat}
    (h : 2≤a.length) (he : execute a es = some (b,k)) :
    b = orbit (advances es) a ∧ pathCost (advances es) a ≤ k := by
  induction es generalizing a b k with
  | nil => simp [execute] at he; obtain ⟨rfl,rfl⟩ := he; simp [orbit,advances,pathCost]
  | cons e es ih =>
    cases e with
    | fatal => simp [execute] at he
    | idle =>
      cases h' : execute a es with
      | none => simp [execute,h'] at he
      | some pair =>
        obtain ⟨b',k'⟩ := pair
        simp [execute,h'] at he
        obtain ⟨rfl,rfl⟩ := he
        have h0 := ih h h'
        exact ⟨h0.1,Nat.le_trans h0.2 (by omega)⟩
    | advance =>
      cases h' : execute (controllerCycle a) es with
      | none => simp [execute,h'] at he
      | some pair =>
        obtain ⟨b',k'⟩ := pair
        simp [execute,h'] at he
        obtain ⟨rfl,rfl⟩ := he
        have h0 := ih (a:=controllerCycle a) (by rw [cycle_length]; exact h) h'
        simp only [advances,Nat.add_comm 1 (advances es),orbit,pathCost]
        rw [← cycle_eq a h]
        exact ⟨h0.1,by omega⟩

theorem execution_witness (a : List Nat) (n : Nat) (h : 2≤a.length) :
    execute a (List.replicate n .advance) = some (orbit n a,pathCost n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,execute]
    rw [ih (controllerCycle a) (by rw [cycle_length]; exact h)]
    simp [orbit,pathCost,cycle_eq a h,Nat.add_comm]

def optimum (n : Nat) : Nat := pathCost (fac n) (startPerm n)

theorem normalized_minimum (n : Nat) (hn : 3≤n) :
    (∃ es : List Event, 0<advances es ∧ execute (startPerm n) es = some (startPerm n,optimum n)) ∧
    ∀ (es : List Event) (k : Nat), 0<advances es →
      execute (startPerm n) es = some (startPerm n,k) → optimum n ≤ k := by
  have hs : 2≤(startPerm n).length := by simpa [startPerm] using (show 2≤n by omega)
  constructor
  · refine ⟨List.replicate (fac n) .advance,?_,?_⟩
    · rw [advance_replicate]; exact fac_pos n
    · rw [execution_witness _ _ hs, (external_coollex_cycle n (by omega)).1]
      rfl
  · intro es k hpos h
    obtain ⟨heq,hc⟩ := execute_sound hs h
    have hc' : fac n ≤ advances es := by
      by_cases hle : fac n ≤ advances es
      · exact hle
      · exact False.elim ((external_coollex_cycle n (by omega)).2 _ hpos (by omega) heq.symm)
    exact Nat.le_trans (pathCost_mono _ hc') hc

theorem optimum_bounds (n : Nat) (hn : 3≤n) :
    fac n ≤ optimum n ∧ optimum n ≤ 70*n*fac n := by
  constructor
  · exact pathCost_lower _ _
  · simpa [optimum,startPerm] using pathCost_upper (startPerm n) (fac n) (by simp [startPerm];omega)

-- No asymptotic argument relies on the exact prefix-distribution formula:
-- the uniform O(n) block bound suffices with the proved factorial cycle.
theorem normalized_area_growth (n : Nat) (hn : 5600 ≤ n) :
    (area n)^(area n/5600) ≤ optimum n ∧ optimum n ≤ (area n)^(area n+2) := by
  obtain ⟨ha,hA⟩ := area_bounds n (by omega)
  obtain ⟨hf,hu⟩ := optimum_bounds n (by omega)
  constructor
  · have h1 : area n ≤ (n/2)^2 := by
      rw [Nat.pow_succ,Nat.pow_one]
      have hx := Nat.mul_le_mul_right (n/2) (show 2800≤n/2 by omega)
      omega
    have hd := Nat.mul_div_le (area n) 5600
    have he : 2*(area n/5600) ≤ n/2 := by omega
    calc
      (area n)^(area n/5600) ≤ ((n/2)^2)^(area n/5600) := Nat.pow_le_pow_left h1 _
      _ = (n/2)^(2*(area n/5600)) := (Nat.pow_mul _ _ _).symm
      _ ≤ (n/2)^(n/2) := Nat.pow_le_pow_right (by omega) he
      _ ≤ fac n := fac_superexp n
      _ ≤ optimum n := hf
  · have hp : fac n ≤ area n ^ area n := Nat.le_trans (fac_upper n)
       (Nat.le_trans (Nat.pow_le_pow_left ha n) (Nat.pow_le_pow_right (by omega) ha))
    calc
      optimum n ≤ 70*n*fac n := hu
      _ ≤ (area n*area n)*(area n^area n) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) ha) hp
      _ = area n^(area n+2) := by simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem checkpoint_examples :
    optimum 3 = exactCost 3 ∧ optimum 4 = exactCost 4 ∧ optimum 5 = exactCost 5 ∧
    optimum 6 = exactCost 6 ∧ optimum 7 = exactCost 7 := by native_decide

end Bobbies
