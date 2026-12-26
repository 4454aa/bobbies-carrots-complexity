import Bobbies.Frame
import Bobbies.Stage

namespace Bobbies

-- The added stationary rabbits occupy cells outside the inspected probe.
-- They do not contribute any red/gate writes during this individual phase.
def augment (s : State) (extra : Array (Option Nat)) : State :=
  {s with pos := s.pos ++ extra}

def clearProbe (b : Board) (s : State) (i : Nat) (d : Dir)
    (extra : Array (Option Nat)) : Prop :=
  ∀ p q, s.pos.getD i none = some p → b.neighbor p d = some q →
    some q ∉ extra

theorem append_lookup (s : State) (extra : Array (Option Nat)) (i : Nat)
    (hi : i < s.pos.size) : (augment s extra).pos.getD i none = s.pos.getD i none := by
  simp [augment,←Array.getD_getElem?,Array.getElem?_append,hi]

theorem append_contains (s : State) (extra : Array (Option Nat)) (q : Nat)
    (h : some q ∉ extra) :
    (augment s extra).pos.contains (some q) = s.pos.contains (some q) := by
  apply Bool.eq_iff_iff.mpr
  simp [Array.contains_iff_mem,augment,Array.mem_append,h]

theorem append_set (s : State) (extra : Array (Option Nat)) (i : Nat)
    (h : i<s.pos.size) (v : Option Nat) :
    (augment s extra).pos.set! i v = s.pos.set! i v ++ extra := by
  simp [augment,Array.set!,Array.setIfInBounds_append,h]

theorem tile_augment (b : Board) (s : State) (extra : Array (Option Nat)) (p : Nat) :
    b.tile (augment s extra) p = b.tile s p := rfl

/-- Exact frame lemma for a geometry microstep. The map and shared switch
state are unchanged; an arbitrarily large extra tape contributes only an
occupancy query which is proved not to affect the local phase. -/
theorem micro_frame (b : Board) (s : State) (extra : Array (Option Nat))
    (i : Nat) (d : Dir) (hi : i<s.pos.size) (hc : clearProbe b s i d extra) :
    micro b (augment s extra) i d =
      (micro b s i d).map (fun (t,e) => (augment t extra,e)) := by
  have hlookup := append_lookup s extra i hi
  unfold micro
  simp only [hlookup,tile_augment]
  cases hp : s.pos.getD i none with
  | none => rfl
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [hq]
    | some q =>
      have hocc := append_contains s extra q (hc p q hp hq)
      simp only [Option.bind_eq_bind,Option.some_bind,hq,hocc]
      split
      · rfl
      · split
        · simp [augment,Array.setIfInBounds_append,hi]
        · simp [augment,Array.setIfInBounds_append,hi]

theorem mark_augment (s : State) (extra : Array (Option Nat)) (i : Nat)
    (hi : i < s.pos.size) (d : Dir) :
    mark (augment s extra) i d = mark s i d := by
  unfold mark; rw [append_lookup _ _ _ hi]; rfl

theorem micro_size {b : Board} {s t : State} {i : Nat} {d : Dir} {e : Option Dir}
    (h : micro b s i d=some (t,e)) : t.pos.size=s.pos.size := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at h
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at h
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at h
      split at h
      · simp at h
      · split at h <;> simp only [Option.some.injEq,Prod.mk.injEq] at h
        all_goals rw [← h.1]; simp [Array.set!]

-- Check only the probes performed by the actual microstep trace; the
-- extra list can have arbitrary length. Loss is checked at conveyor
-- continuation just as in the original serial engine.
def phaseSafe (b : Board) (i : Nat) (extra : Array (Option Nat)) :
    Nat → List Mark → State → Dir → Prop
  | 0,_,_,_ => True
  | k+1,seen,s,d =>
    i<s.pos.size ∧
    if seen.contains (mark s i d) then True
    else clearProbe b s i d extra ∧
      match micro b s i d with
      | some (t,some e) =>
        lost b t = lost b (augment t extra) ∧
        if lost b t then True else phaseSafe b i extra k (mark s i d::seen) t e
      | _ => True

theorem phase_frame (b : Board) (i : Nat) (extra : Array (Option Nat))
    (k : Nat) (seen : List Mark) (s : State) (d : Dir)
    (h : phaseSafe b i extra k seen s d) :
    phase b i k seen (augment s extra) d =
      (phase b i k seen s d).map (fun t => augment t extra) := by
  induction k generalizing seen s d with
  | zero => rfl
  | succ k ih =>
    simp only [phaseSafe] at h
    obtain ⟨hi,h⟩:=h
    simp only [phase,mark_augment _ _ _ hi]
    split
    · rfl
    · rename_i hs
      rw [if_neg hs] at h
      obtain ⟨hp,hr⟩:=h
      rw [micro_frame _ _ _ _ _ hi hp]
      cases hm : micro b s i d with
      | none => rfl
      | some pair =>
        obtain ⟨t,e⟩:=pair
        cases e with
        | none => rfl
        | some e =>
          simp only [hm] at hr
          obtain ⟨hl,hnext⟩:=hr
          change (if lost b (augment t extra) then some (augment t extra) else phase b i k (mark s i d::seen) (augment t extra) e) =
            (if lost b t then some t else phase b i k (mark s i d::seen) t e).map (fun t => augment t extra)
          rw [hl]
          by_cases hd : lost b (augment t extra)=true
          · simp [hd]
          · have hlocal : lost b t=false := by
              rw [hl]; exact Bool.eq_false_iff.mpr hd
            rw [hlocal] at hnext
            simp only [Bool.false_eq_true,if_false] at hnext
            simp only [Option.map_some,hd,Bool.false_eq_true,if_false]
            exact ih _ _ _ hnext

theorem neighbor_column (b : Board) (p q : Nat) (d : Dir)
    (hw : 0<b.width) (h : b.neighbor p d=some q) :
    q%b.width = match d with
    | .left => p%b.width-1 | .right => p%b.width+1 | _ => p%b.width := by
  have hp := Nat.mod_add_div p b.width
  have hm := Nat.mod_lt p hw
  unfold Board.neighbor at h
  split at h
  · simp at h
  · cases d
    · simp only at h
      split at h
      · rename_i hy
        simp at h
        subst q
        have hge : b.width≤p := by
          have hmul := Nat.le_mul_of_pos_right b.width hy
          omega
        exact (Nat.mod_eq_sub_mod hge).symm
      · simp at h
    · simp only at h
      split at h
      · simp at h; subst q; exact Nat.add_mod_right p b.width
      · simp at h
    · simp only at h
      split at h
      · rename_i hx
        simp at h
        subst q
        change (p-1)%b.width=p%b.width-1
        rw [show p-1=(p%b.width-1)+b.width*(p/b.width) by omega]
        simp [Nat.mod_eq_of_lt (by omega : p%b.width-1 < b.width)]
      · simp at h
    · simp only at h
      split at h
      · rename_i hx
        simp at h
        subst q
        change (p+1)%b.width=p%b.width+1
        rw [show p+1=(p%b.width+1)+b.width*(p/b.width) by omega]
        simp [Nat.mod_eq_of_lt hx]
      · simp at h

theorem safe_probe_clear (b : Board) (s : State) (i : Nat) (d : Dir) (bound : Nat)
    (extra : Array (Option Nat)) (hw : 0<b.width)
    (h : safeProbe b s i d bound=true)
    (hout : ∀ q, some q∈extra → bound≤q%b.width) :
    clearProbe b s i d extra := by
  intro p q hp hq hm
  have hcol:=neighbor_column b p q d hw hq
  have hfar:=hout q hm
  simp [safeProbe,hp] at h
  cases d <;> simp_all [safeProbe] <;> try omega
  all_goals simp only [show (Dir.right != Dir.right)=false from rfl,Bool.false_eq_true,false_or] at h; omega

theorem living_augment (s : State) (extra : Array (Option Nat)) :
    living (augment s extra)=living s+(extra.toList.filter Option.isSome).length := by
  simp [living,augment,Array.toList_append,List.filter_append]

theorem living_move (s : State) (i p q : Nat) (hi : i<s.pos.size)
    (hp : s.pos.getD i none=some p) :
    living {s with pos:=s.pos.set! i (some q)}=living s := by
  have hl : i<s.pos.toList.length := by simpa using hi
  have hg : s.pos.toList[i]'hl=some p := by
    rw [Array.getElem_toList]
    have hh := getD_some hp
    rw [Array.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  have hn := List.boole_getElem_le_countP (p:=Option.isSome) hl
  rw [hg] at hn
  simp only [Option.isSome_some,if_true] at hn
  simp [living,Array.set!,←List.countP_eq_length_filter,List.countP_set hl,hg]
  have hn' : 1≤s.pos.countP Option.isSome := by simpa using hn
  omega

theorem living_micro_continue {b : Board} {s t : State} {i : Nat} {d e : Dir}
    (hi : i<s.pos.size) (h : micro b s i d=some (t,some e)) : living t=living s := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at h
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at h
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq,Prod.mk.injEq] at h
          rw [←h.1]
          exact living_move s i p q hi hp

-- A successful checked local phase with all probes before the bound lifts
-- into an arbitrarily large exterior on the same board. No loss shortcut
-- intervenes because every continued conveyor microstep preserves living.
theorem checked_phase_safe (b : Board) (i bound k : Nat) (extra : Array (Option Nat))
    (seen : List Mark) (s t : State) (d : Dir)
    (hw : 0<b.width) (hi : i<s.pos.size) (hl : lost b s=false)
    (hout : ∀ q, some q∈extra → bound≤q%b.width)
    (h : checkedPhase b i true bound k seen s d=some t) :
    phaseSafe b i extra k seen s d ∧ phase b i k seen s d=some t := by
  induction k generalizing seen s t d with
  | zero => simp [checkedPhase] at h
  | succ k ih =>
    simp only [checkedPhase,Bool.true_and] at h
    split at h
    · simp at h
    · rename_i hb
      have hp : safeProbe b s i d bound=true := by
        cases he : safeProbe b s i d bound <;> simp_all
      split at h
      · simp at h
      · rename_i hseen
        have hseen' : seen.contains (mark s i d)=false := Bool.eq_false_iff.mpr hseen
        have hc:=safe_probe_clear b s i d bound extra hw hp hout
        refine ⟨?_,?_⟩
        · simp only [phaseSafe,hi,true_and,hseen',if_false]
          refine ⟨hc,?_⟩
          cases hm : micro b s i d with
          | none => trivial
          | some pair =>
            obtain ⟨u,e⟩:=pair
            cases e with
            | none => trivial
            | some e =>
              have hsize:=micro_size hm
              have hli:=living_micro_continue hi hm
              have hlu : lost b u=false := by simpa [lost,hli] using hl
              have hla : lost b (augment u extra)=false := by
                have hge : ¬living u < b.goals.size := by simpa [lost] using hlu
                simp [lost,living_augment]; omega
              simp only [hlu,hla,if_false,Bool.false_eq_true,true_and]
              exact (ih _ _ _ _ (by omega) hlu (by simpa [hm] using h)).1
        · simp only [phase,hseen',if_false]
          cases hm : micro b s i d with
          | none => simpa [hm] using h
          | some pair =>
            obtain ⟨u,e⟩:=pair
            cases e with
            | none => simpa [hm] using h
            | some e =>
              have hsize:=micro_size hm
              have hli:=living_micro_continue hi hm
              have hlu : lost b u=false := by simpa [lost,hli] using hl
              simp only [hlu,if_false,Bool.false_eq_true]
              exact (ih _ _ _ _ (by omega) hlu (by simpa [hm] using h)).2

theorem checked_phase_extension (b : Board) (i bound k : Nat)
    (extra : Array (Option Nat)) (seen : List Mark) (s t : State) (d : Dir)
    (hw : 0<b.width) (hi : i<s.pos.size) (hl : lost b s=false)
    (hout : ∀ q, some q∈extra → bound≤q%b.width)
    (h : checkedPhase b i true bound k seen s d=some t) :
    phase b i k seen (augment s extra) d=some (augment t extra) := by
  obtain ⟨hs,ht⟩:=checked_phase_safe b i bound k extra seen s t d hw hi hl hout h
  rw [phase_frame _ _ _ _ _ _ _ hs,ht]
  rfl

end Bobbies
