import Bobbies.RoomFrame

namespace Bobbies

-- Distinguish a certified loop from hitting an artificial fuel bound.
def phaseSettled (b : Board) (i : Nat) : Nat→List Mark→State→Dir→Bool
  | 0,_,_,_=>false
  | k+1,seen,st,d=>
    if seen.contains (mark st i d) then true else
    match micro b st i d with
    | none => true
    | some (_,none) => true
    | some (t,some e) => if lost b t then true else
      phaseSettled b i k (mark st i d::seen) t e

theorem settled_fuel (b : Board) (i k K : Nat) (seen : List Mark)
    (st : State) (d : Dir) (hle : k≤K) (h : phaseSettled b i k seen st d=true) :
    phase b i K seen st d=phase b i k seen st d := by
  induction k generalizing K seen st d with
  | zero => simp [phaseSettled] at h
  | succ k ih =>
    cases K with
    | zero => omega
    | succ K =>
      simp only [phaseSettled] at h
      simp only [phase]
      split
      · rfl
      · rename_i hm
        rw [if_neg hm] at h
        cases he : micro b st i d with
        | none => rfl
        | some pair =>
          obtain ⟨t,e⟩:=pair
          cases e with
          | none => rfl
          | some e =>
            simp only [he] at h
            change (if lost b t then some t else phase b i K (mark st i d::seen) t e) =
              (if lost b t then some t else phase b i k (mark st i d::seen) t e)
            split
            · rfl
            · rename_i hl
              rw [if_neg hl] at h
              exact ih _ _ _ _ (by omega) h

def ctrlIndex (p : Nat) := packIndex (7+((p%74:Nat):Int),p/74)
def checkIndex (p : Nat) := packIndex (((p%3:Nat):Int),19+p/3)
def singleAt (p : Nat) (r : Bool) (t : Nat) : State := ⟨#[some p],r,t⟩
def packedControlBoard := goalFree (actualPackA 4)
def phaseBudget : Nat := 512

def positionResult (p : Option State) : Option (Option Nat) :=
  p.map (fun st=>st.pos.getD 0 none)

def localResult (b : Board) (p : Nat) (d : Dir) (f : Nat→Nat) : Option (Option Nat) :=
  (positionResult (localMove b p d)).map (Option.map f)

def actualRoomResult (p : Nat) (r : Bool) (g : Nat) (d : Dir) : Option (Option Nat) :=
  positionResult (phase packedControlBoard 0 phaseBudget [] (singleAt p r g) (rotateDir d))

def roomAudit (b : Board) (f : Nat→Nat) (ps : List Nat) : Bool :=
  ps.all (fun p=>dirs.all (fun d=>
    [false,true].all (fun r=>(List.range 16).all (fun g=>
      phaseSettled packedControlBoard 0 phaseBudget [] (singleAt (f p) r g) (rotateDir d) &&
      (actualRoomResult (f p) r g d == localResult b p d f)))))

def controlPositions := (stopNodes controller5).map Prod.fst
theorem packed_control_audited :
    roomAudit (Board.ofRows controller5.rows) ctrlIndex controlPositions=true := by native_decide

theorem packed_checker_audited :
    roomAudit checkerBoard checkIndex [7,13]=true := by native_decide

theorem room_audit_sound (b : Board) (f : Nat→Nat) (ps : List Nat)
    (ha : roomAudit b f ps=true) (p : Nat) (hp : p∈ps) (r : Bool) (g : Nat) (hg : g<16) (d : Dir) :
    phaseSettled packedControlBoard 0 phaseBudget [] (singleAt (f p) r g) (rotateDir d)=true ∧
      actualRoomResult (f p) r g d=localResult b p d f := by
  have hd : d∈dirs := dir_mem d
  have hr : r∈[false,true] := by cases r <;> decide
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ha p hp) d hd) r hr) g (List.mem_range.mpr hg)
  simpa using h

def indexResult (i : Nat) (p : Option State) : Option (Option Nat) :=
  p.map (fun st=>st.pos.getD i none)

theorem phase_size {b : Board} {i k : Nat} {seen : List Mark} {st t : State} {d : Dir}
    (h : phase b i k seen st d=some t) : t.pos.size=st.pos.size := by
  induction k generalizing seen st t d with
  | zero => simp [phase] at h
  | succ k ih =>
    simp only [phase] at h
    split at h
    · simp at h
    · cases hm : micro b st i d with
      | none => simp [hm] at h; subst t; rfl
      | some pair =>
        obtain ⟨u,e⟩:=pair
        have hu:=micro_size hm
        cases e with
        | none => simp [hm] at h; subst t; exact hu
        | some e =>
          simp only [hm] at h
          split at h
          · simp at h; subst t; exact hu
          · exact (ih h).trans hu

theorem index_focus_result (b : Board) (st : State) (i k : Nat) (d : Dir)
    (hi : i<st.pos.size) :
    indexResult i (phase b i k [] (focusSwap st i) d) = positionResult (phase b 0 k [] st d) := by
  rw [focus_phase _ _ _ _ _ _ hi]
  cases hm : phase b 0 k [] st d with
  | none => rfl
  | some t =>
    have ht:=phase_size hm
    have hi' : i<t.pos.size := by omega
    change some ((focusSwap t i).pos.getD i none)=some (t.pos.getD 0 none)
    rw [focus_lookup _ _ hi']

theorem augment_positionResult (b : Board) (st : State) (extra : Array (Option Nat))
    (k : Nat) (d : Dir) (hi : 0<st.pos.size) :
    positionResult ((phase b 0 k [] st d).map (fun t=>augment t extra)) =
      positionResult (phase b 0 k [] st d) := by
  cases hm : phase b 0 k [] st d with
  | none => rfl
  | some t =>
    have ht:=phase_size hm
    have hi' : 0<t.pos.size := by omega
    change some ((augment t extra).pos.getD 0 none)=some (t.pos.getD 0 none)
    rw [append_lookup _ _ _ hi']

theorem packed_control_locations :
    controlPositions.all (fun p=>decide (packPoint (ctrlIndex p)∈fixedRoomAt 0))=true := by native_decide
theorem packed_checker_locations :
    [7,13].all (fun p=>decide (packPoint (checkIndex p)∈fixedRoomAt 3))=true := by native_decide

def actualFuel (s : Nat) := (actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1

theorem actual_fuel_enough (s : Nat) : phaseBudget≤actualFuel s := by
  unfold actualFuel phaseBudget
  rw [actual_grid_size]
  have h : (actualPackA s).gates.length=4 := rfl
  rw [h]
  unfold packHeight
  omega

theorem packed_room_lift (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber)
    (b : Board) (f : Nat→Nat) (ps : List Nat) (ha : roomAudit b f ps=true)
    (p : Nat) (hp : p∈ps) (hpos : packPoint (f p)∈fixedRoomAt j)
    (r : Bool) (g : Nat) (hg : g<16) (d : Dir)
    (extra : Array (Option Nat)) (i : Nat)
    (hi : i<(augment (singleAt (f p) r g) extra).pos.size)
    (he : fixedExterior s j extra)
    (hl : lost (actualPackA s) (augment (singleAt (f p) r g) extra)=false) :
    indexResult i (phase (actualPackA s) i (actualFuel s) []
      (focusSwap (augment (singleAt (f p) r g) extra) i) (rotateDir d)) =
    localResult b p d f := by
  have hR : Located (fun p=>packPoint p∈fixedRoomAt j) (singleAt (f p) r g) 0 := by
    intro q hq
    simp [singleAt] at hq
    subst q
    exact hpos
  have ha':=room_audit_sound b f ps ha p hp r g hg d
  rw [index_focus_result _ _ _ _ _ hi]
  rw [actual_fixed_frame s hs j hj (singleAt (f p) r g) extra 0 (actualFuel s)
    (rotateDir d) [] (by simp [singleAt]) hR he hl]
  rw [augment_positionResult _ _ _ _ _ (by simp [singleAt])]
  change positionResult (phase packedControlBoard 0 (actualFuel s) [] (singleAt (f p) r g) (rotateDir d))=_
  rw [settled_fuel _ _ _ _ _ _ _ (actual_fuel_enough s) ha'.1]
  exact ha'.2

theorem actual_controller_phase_projection (s : Nat) (hs : 4≤s) (p : Nat)
    (hp : p∈controlPositions) (r : Bool) (g : Nat) (hg : g<16) (d : Dir)
    (extra : Array (Option Nat)) (i : Nat)
    (hi : i<(augment (singleAt (ctrlIndex p) r g) extra).pos.size)
    (he : fixedExterior s 0 extra)
    (hl : lost (actualPackA s) (augment (singleAt (ctrlIndex p) r g) extra)=false) :
    indexResult i (phase (actualPackA s) i (actualFuel s) []
      (focusSwap (augment (singleAt (ctrlIndex p) r g) extra) i) (rotateDir d)) =
    localResult (Board.ofRows controller5.rows) p d ctrlIndex :=
  packed_room_lift s hs 0 (by decide) _ _ _ packed_control_audited p hp
    (of_decide_eq_true (List.all_eq_true.mp packed_control_locations p hp))
    r g hg d extra i hi he hl

theorem actual_checker_phase_projection (s : Nat) (hs : 4≤s) (p : Nat)
    (hp : p∈[7,13]) (r : Bool) (g : Nat) (hg : g<16) (d : Dir)
    (extra : Array (Option Nat)) (i : Nat)
    (hi : i<(augment (singleAt (checkIndex p) r g) extra).pos.size)
    (he : fixedExterior s 3 extra)
    (hl : lost (actualPackA s) (augment (singleAt (checkIndex p) r g) extra)=false) :
    indexResult i (phase (actualPackA s) i (actualFuel s) []
      (focusSwap (augment (singleAt (checkIndex p) r g) extra) i) (rotateDir d)) =
    localResult checkerBoard p d checkIndex :=
  packed_room_lift s hs 3 (by decide) _ _ _ packed_checker_audited p hp
    (of_decide_eq_true (List.all_eq_true.mp packed_checker_locations p hp))
    r g hg d extra i hi he hl

end Bobbies
