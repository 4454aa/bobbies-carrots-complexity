import Bobbies.Tape

namespace Bobbies

-- The cursor is the read head of the cyclic tape; the sentinel is
-- represented by either end of the list. It is never exchanged with data.
structure Cursor where
  left : List Nat  -- records strictly to the left, reversed
  focus : Nat
  right : List Nat

def contents (z : Cursor) : List Nat := z.left.reverse ++ z.focus::z.right

def scanAux (left : List Nat) (x : Nat) : List Nat → Cursor
  | [] => ⟨left,x,[]⟩
  | y::ys => if x>y then scanAux (x::left) y ys else ⟨left,x,y::ys⟩

theorem scan_contents (left : List Nat) (x : Nat) (right : List Nat) :
    contents (scanAux left x right) = left.reverse ++ x::right := by
  induction right generalizing left x with
  | nil => rfl
  | cons y ys ih =>
    simp only [scanAux]
    split
    · rw [ih,List.reverse_cons,List.append_assoc]
      rfl
    · rfl

theorem scan_position (left : List Nat) (x : Nat) (right : List Nat) :
    (scanAux left x right).left.length+1 = left.length+compareScan x right := by
  induction right generalizing left x with
  | nil => simp [scanAux,compareScan]
  | cons y ys ih =>
    simp only [scanAux,compareScan]
    split
    · have h:=ih (x::left) y
      simp only [List.length_cons] at h
      omega
    · rfl

theorem scan_at_prefix (x : Nat) (xs : List Nat) :
    contents (scanAux [] x xs) = x::xs ∧
    (scanAux [] x xs).left.length+1 = descending (x::xs) := by
  constructor
  · exact scan_contents [] x xs
  · simpa [scan_eq] using scan_position [] x xs

theorem scan_halt_iff (x : Nat) (xs : List Nat) :
    (scanAux [] x xs).right = [] ↔ descending (x::xs) = (x::xs).length := by
  let z:=scanAux [] x xs
  have hz := scan_at_prefix x xs
  have hl := congrArg List.length hz.1
  simp [contents] at hl
  change z.right = [] ↔ descending (x::xs) = (x::xs).length
  rw [← hz.2]
  change z.right = [] ↔ z.left.length+1 = (x::xs).length
  change z.left.length+(z.right.length+1) = xs.length+1 at hl
  constructor
  · intro h
    simp [h] at hl
    simp
    omega
  · intro h
    simp only [List.length_cons] at h
    have h0 : z.right.length=0 := by omega
    exact List.eq_nil_of_length_eq_zero h0

-- After an ascent the cursor moves to the next record. The sentinel
-- tests whether the next slot is already the end; otherwise one extra
-- comparison chooses the immediate or farther record.
def chooseCursor (z : Cursor) : Option Cursor :=
  match z.right with
  | [] => none
  | [y] => some ⟨z.focus::z.left,y,[]⟩
  | y::w::ys =>
    some (if w > z.focus then ⟨z.focus::z.left,y,w::ys⟩
       else ⟨y::z.focus::z.left,w,ys⟩)

theorem choose_contents {z t : Cursor} (h : chooseCursor z = some t) :
    contents t = contents z := by
  cases z with
  | mk left x right =>
    cases right with
    | nil => simp [chooseCursor] at h
    | cons y ys =>
      cases ys with
      | nil =>
        simp [chooseCursor] at h
        rw [←h]
        simp [contents,List.reverse_cons,List.append_assoc]
      | cons w ws =>
        simp only [chooseCursor] at h
        split at h <;> simp only [Option.some.injEq] at h <;> rw [←h] <;>
          simp [contents,List.reverse_cons,List.append_assoc]

theorem choose_index {z t : Cursor} (h : chooseCursor z = some t) :
    t.left.length =
      match z.right with
      | [] => 0
      | [_] => z.left.length+1
      | _::w::_ => if w>z.focus then z.left.length+1 else z.left.length+2 := by
  cases z with
  | mk left x right =>
    cases right with
    | nil => simp [chooseCursor] at h
    | cons y ys =>
      cases ys with
      | nil => simp [chooseCursor] at h; rw [←h]; rfl
      | cons w ws =>
        simp only [chooseCursor] at h
        split at h <;> simp only [Option.some.injEq] at h <;>
          rw [←h] <;> simp_all <;> (try split) <;> omega

def carryAux : List Nat → Nat → List Nat → Cursor
  | [],x,right => ⟨[],x,right⟩
  | y::ys,x,right => carryAux ys x (y::right)

theorem carry_cursor (left : List Nat) (x : Nat) (right : List Nat) :
    contents (carryAux left x right) = x::(left.reverse++right) := by
  induction left generalizing right with
  | nil => rfl
  | cons y ys ih => simp [carryAux,ih,List.reverse_cons,List.append_assoc]

theorem carry_cursor_swaps (z : Cursor) :
    Exchanges z.left.length (contents z) (contents (carryAux z.left z.focus z.right)) := by
  rw [carry_cursor]
  have h := carry_realized z.left.reverse z.right z.focus
  simpa [contents] using h

theorem carry_cursor_exact (z : Cursor) :
    contents (carryAux z.left z.focus z.right) = carry z.left.length (contents z) := by
  rw [carry_cursor]
  have h := carry_split z.left.reverse z.right z.focus
  simpa [contents] using h.symm


theorem get_from_focus (z : Cursor) (k : Nat) :
    (contents z).getD (z.left.length+k) 0 = (z.focus::z.right).getD k 0 := by
  simp only [contents,List.getD]
  rw [List.getElem?_append_right (by simp),List.length_reverse]
  rw [show z.left.length+k-z.left.length=k by omega]

theorem choose_select {a : List Nat} {z t : Cursor} (hc : contents z = a)
    (hm : z.left.length+1 = descending a) (h : chooseCursor z = some t) :
    t.left.length = select a := by
  have hi := choose_index h
  have hlen := congrArg List.length hc
  rw [select_eq,←hm]
  dsimp only
  have hlead : a.getD (z.left.length+1-1) 0 = z.focus := by
    rw [show z.left.length+1-1=z.left.length+0 by omega,←hc,get_from_focus]
    rfl
  have hfar : a.getD (z.left.length+1+1) 0 = (z.focus::z.right).getD 2 0 := by
    rw [show z.left.length+1+1=z.left.length+2 by omega,←hc,get_from_focus]
  rw [hlead,hfar]
  cases z with
  | mk l x r =>
    simp [contents] at hlen
    cases r with
    | nil => simp [chooseCursor] at h
    | cons y ys =>
      cases ys with
      | nil =>
        simp at hi hlen
        have he : l.length+1 ≥ a.length-1 := by omega
        change t.left.length = (if l.length+1 ≥ a.length-1 then a.length-1 else _)
        rw [if_pos he]
        omega
      | cons w ws =>
        simp at hi hlen
        have he : ¬l.length+1 ≥ a.length-1 := by omega
        change t.left.length = (if l.length+1 ≥ a.length-1 then a.length-1 else if w>x then l.length+1 else l.length+1+1)
        rw [if_neg he]
        simpa [Nat.add_assoc] using hi

-- A complete nonterminal cursor block is literally the Cool-lex update.
theorem cursor_block_correct (x : Nat) (xs : List Nat) (hsize : 2≤(x::xs).length)
    {z : Cursor} (h : chooseCursor (scanAux [] x xs) = some z) :
    contents (carryAux z.left z.focus z.right) = cool (x::xs) := by
  obtain ⟨hc,hm⟩ := scan_at_prefix x xs
  have hz := choose_contents h
  rw [hc] at hz
  have hi := choose_select hc hm h
  rw [carry_cursor_exact,hz,hi]
  exact cycle_eq (x::xs) hsize


theorem Adjacent.permutation (h : Adjacent a b) : a.Perm b := by
  induction h with
  | head x y xs => exact (List.Perm.swap x y xs).symm
  | tail x h ih => exact .cons x ih

theorem Exchanges.permutation (h : Exchanges k a b) : a.Perm b := by
  induction h with
  | zero => exact .refl _
  | cons h _ ih => exact h.permutation.trans ih

theorem orbit_perm (a : List Nat) (h : 2≤a.length) (k : Nat) :
    (orbit k a).Perm a := by
  induction k generalizing a with
  | zero => exact .refl _
  | succ k ih =>
    have hp := (cycle_by_adjacent_exchanges a h).permutation
    have hl := hp.length_eq
    exact (ih (cool a) (by omega)).trans hp.symm

theorem descending_pairwise (a : List Nat) (h : descending a = a.length) :
    a.Pairwise (fun x y => x>y) := by
  induction a using descending.induct with
  | case1 => simp
  | case2 x => simp
  | case3 x y xs hxy ih =>
    have hh : descending (y::xs)=(y::xs).length := by
      simp only [descending,if_pos hxy,List.length_cons] at h
      simp only [List.length_cons]
      omega
    have ht := ih hh
    rw [List.pairwise_cons] at ht ⊢
    refine ⟨?_,List.pairwise_cons.mpr ht⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hxy
    · exact Nat.lt_trans (ht.1 _ hz) hxy
  | case4 x y xs hxy =>
    simp [descending,hxy] at h

theorem pairwise_descending (a : List Nat) (h : a.Pairwise (fun x y => x>y)) :
    descending a = a.length := by
  induction a using descending.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y xs hxy ih =>
    simp only [descending,if_pos hxy,List.length_cons]
    have hh := ih (List.pairwise_cons.mp h).2
    simp only [List.length_cons] at hh
    omega
  | case4 x y xs hxy =>
    have hh := (List.pairwise_cons.mp h).1 y (by simp)
    exact False.elim (hxy hh)

theorem start_sorted (n : Nat) : (startPerm n).Pairwise (fun x y => x>y) := by
  unfold startPerm
  rw [List.pairwise_map,List.pairwise_reverse]
  exact List.Pairwise.imp (fun h => by omega) List.pairwise_lt_range

theorem sorted_return_iff {n : Nat} {a : List Nat} (hp : a.Perm (startPerm n)) :
    descending a = a.length ↔ a = startPerm n := by
  constructor
  · intro hs
    exact List.Perm.eq_of_sorted (le := fun x y : Nat => y ≤ x) (fun x y _ _ h1 h2 => by omega)
      ((descending_pairwise a hs).imp (fun h => by omega))
      ((start_sorted n).imp (fun h => by omega)) hp
  · intro he
    rw [he]
    exact pairwise_descending _ (start_sorted n)

-- The sentinel's actual scan rule halts precisely on the unique descending
-- permutation. This ties the paper's first return to the local control
-- program, instead of postulating that "return to start" is the goal.
theorem physical_scan_halts_iff {n x xs} (hp : (x::xs).Perm (startPerm n)) :
    (scanAux [] x xs).right=[] ↔ x::xs=startPerm n :=
  (scan_halt_iff x xs).trans (sorted_return_iff hp)

end Bobbies
