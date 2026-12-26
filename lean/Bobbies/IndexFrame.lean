import Bobbies.ProductFrame

namespace Bobbies

-- A single rabbit's conveyor phase does not depend on the array index
-- assigned to it. This allows the exact local-frame result at index 0 to
-- be used at its position in the original, interleaved serial order.
def focusSwap (s : State) (i : Nat) : State :=
  {s with pos:=s.pos.swapIfInBounds 0 i}

theorem focus_lookup (s : State) (i : Nat) (hi : i<s.pos.size) :
    (focusSwap s i).pos.getD i none=s.pos.getD 0 none := by
  have h0 : 0<s.pos.size := by omega
  have hswap : (focusSwap s i).pos = s.pos.swap 0 i h0 hi := by
    simp [focusSwap,Array.swapIfInBounds,h0,hi]
  rw [hswap]
  have h1 : i<(s.pos.swap 0 i h0 hi).size := by simpa using hi
  simp [Array.getD,h1,h0,Nat.not_le.mpr hi]

theorem focus_perm (s : State) (i : Nat) (hi : i<s.pos.size) :
    (focusSwap s i).pos.Perm s.pos := by
  have h0 : 0<s.pos.size := by omega
  simp [focusSwap,Array.swapIfInBounds,h0,hi,Array.swap_perm]

theorem focus_contains (s : State) (i : Nat) (hi : i<s.pos.size) (p : Nat) :
    (focusSwap s i).pos.contains (some p)=s.pos.contains (some p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem,Array.mem_def]
  exact (focus_perm s i hi).mem_iff

theorem focus_write (s : State) (i : Nat) (hi : i<s.pos.size) (v : Option Nat) :
    (focusSwap s i).pos.set! i v =
      (focusSwap {s with pos:=s.pos.set! 0 v} i).pos := by
  have h0 : 0<s.pos.size := by omega
  have h0' : 0<(s.pos.set! 0 v).size := by simpa [Array.set!] using h0
  have hi' : i<(s.pos.set! 0 v).size := by simpa [Array.set!] using hi
  simp only [focusSwap,Array.swapIfInBounds,h0,hi,h0',hi',if_true]
  apply Array.ext
  · simp [Array.set!]
  · intro k hk hl
    have hf : k<(s.pos.swap 0 i h0 hi).size := by simpa [Array.set!] using hk
    have hp : k<s.pos.size := by simpa using hf
    have hq : k<(s.pos.set! 0 v).size := by simpa [Array.set!] using hp
    have he : ((s.pos.swap 0 i h0 hi).set! i v)[k]? =
      ((s.pos.set! 0 v).swap 0 i h0' hi')[k]? := by
      simp only [Array.set!,Array.getElem?_setIfInBounds,Array.getElem?_swap h0 hi,
        Array.getElem?_swap (by simpa using h0 : 0<(s.pos.setIfInBounds 0 v).size)
          (by simpa using hi : i<(s.pos.setIfInBounds 0 v).size),Array.size_swap,Array.size_setIfInBounds]
      split <;> simp_all [Array.getElem_setIfInBounds_self,Array.getElem_setIfInBounds_ne]
      split <;> simp_all [Array.getElem_setIfInBounds_self,Array.getElem_setIfInBounds_ne] <;> try omega
      all_goals symm; apply Array.getElem_setIfInBounds_ne hi; omega
    exact Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans (he.trans (Array.getElem?_eq_getElem hl)))

theorem focus_micro (b : Board) (s : State) (i : Nat) (d : Dir) (hi : i<s.pos.size) :
    micro b (focusSwap s i) i d =
      (micro b s 0 d).map (fun (t,e) => (focusSwap t i,e)) := by
  have ht : ∀ p, b.tile (focusSwap s i) p=b.tile s p := fun _ => rfl
  unfold micro
  simp only [focus_lookup _ _ hi,ht]
  cases hp : s.pos.getD 0 none with
  | none => rfl
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [hq]
    | some q =>
      simp only [Option.bind_eq_bind,Option.some_bind,hq,focus_contains s i hi q]
      split
      · rfl
      · split
        · have hh:=focus_write s i hi none
          simp [Option.map,focusSwap] at hh ⊢
          exact hh
        · have hh:=focus_write s i hi (some q)
          simp [Option.map,focusSwap] at hh ⊢
          exact hh

theorem focus_living (s : State) (i : Nat) (hi : i<s.pos.size) :
    living (focusSwap s i)=living s := by
  have h:=focus_perm s i hi
  unfold living
  exact (h.filter _).length_eq

theorem focus_mark (s : State) (i : Nat) (d : Dir) (hi : i<s.pos.size) :
    mark (focusSwap s i) i d=mark s 0 d := by
  unfold mark
  rw [focus_lookup _ _ hi]
  rfl

theorem focus_phase (b : Board) (s : State) (i k : Nat) (d : Dir) (seen : List Mark)
    (hi : i<s.pos.size) :
    phase b i k seen (focusSwap s i) d = (phase b 0 k seen s d).map (fun t => focusSwap t i) := by
  induction k generalizing s d seen with
  | zero => rfl
  | succ k ih =>
    simp only [phase,focus_mark _ _ _ hi]
    split
    · rfl
    · rw [focus_micro _ _ _ _ hi]
      cases he : micro b s 0 d with
      | none => rfl
      | some pair =>
        obtain ⟨t,op⟩:=pair
        cases op with
        | none => rfl
        | some e =>
          have hsize:=micro_size he
          have hi' : i<t.pos.size := by omega
          change (if lost b (focusSwap t i) then some (focusSwap t i) else
            phase b i k (mark s 0 d::seen) (focusSwap t i) e) =
            (if lost b t then some t else phase b 0 k (mark s 0 d::seen) t e).map (fun t => focusSwap t i)
          have hl : lost b (focusSwap t i)=lost b t := by simp [lost,focus_living _ _ hi']
          rw [hl]
          split
          · rfl
          · exact ih _ _ _ hi'

end Bobbies
