import Bobbies.EmbedFrame
import Bobbies.Packing

namespace Bobbies

-- Literal coordinate formula from base.rooms and mapOf. The bottom dummy
-- goal is only for the independent tape chart (not an extra game goal).
def tapeChar (s x y : Nat) : Char :=
  let k:=2*s
  if y=0 then
    if x<k then '>' else if x=k then 'v' else '#'
  else if y=1 then
    if x=0 then '^' else if x=k then 'v' else
    if x=1 ∨ x=4 then ' ' else if x=2 ∨ x=3 then '>' else '#'
  else if y=2 then
    if x=0 then '^' else if x=k ∨ x=k+1 then 'v' else
    if x=1 then ' ' else if x=2 then 'R' else if x=3 then '<' else if x=4 then 'r' else '#'
  else if y=3 then
    if x=0 then '^' else if x=k+2 then 'v' else
    if x≤k+1 then if x%2=0 then '@' else ' ' else '#'
  else if y=4 ∨ y=5 then
    if x=k+1 ∨ x=k+2 then 'v' else
    if x=2 then '^' else if y=4 ∧ x=1 then 'r' else '#'
  else if y=6 then
    if x=2 then '^' else if 3≤x ∧ x≤k+2 then '<' else '#'
  else if y=9 ∧ x=0 then 'o' else '#'

def tapeBoard (s : Nat) : Board :=
  let w:=2*s+3
  ⟨w,10,Array.ofFn (n:=w*10) (fun i => tapeChar s (i.val%w) (i.val/w)),[],#[9*w]⟩

theorem tape_dimensions (s : Nat) :
    (tapeBoard s).grid.size=(tapeBoard s).width*(tapeBoard s).height := by
  simp [tapeBoard]

theorem tape_char_near (s x y : Nat) (hs : 4≤s) (hx : x<6) :
    tapeChar s x y=tapeChar 4 x y := by
  have h1 : x<2*s := by omega
  have h2 : x≠2*s := by omega
  have h3 : x≠2*s+1 := by omega
  have h4 : x≠2*s+2 := by omega
  have h5 : x≤2*s+1 := by omega
  have h6 : x≤2*s+2 := by omega
  simp [tapeChar,h1,h2,h3,h4,h5,h6,
        show x<2*4 by omega,show x≠2*4 by omega,show x≠2*4+1 by omega,
        show x≠2*4+2 by omega,show x≤2*4+1 by omega,show x≤2*4+2 by omega]

def nearCharAudit : Bool :=
  (List.range 60).all (fun p =>
    windowBoard.grid.getD p '#' == tapeChar 4 (p%6) (p/6))
theorem near_char_audited : nearCharAudit=true := by native_decide

theorem near_char_exact (p : Nat) (hp : p<60) :
    windowBoard.grid.getD p '#' = tapeChar 4 (p%6) (p/6) :=
  beq_iff_eq.mp (List.all_eq_true.mp near_char_audited _ (List.mem_range.mpr hp))

theorem tape_board_char (s p : Nat) (hp : p<(2*s+3)*10) :
    (tapeBoard s).grid.getD p '#' = tapeChar s (p%(2*s+3)) (p/(2*s+3)) := by
  simp [tapeBoard,Array.getD, hp]

theorem window_dimensions : windowBoard.grid.size=windowBoard.width*windowBoard.height := by decide
theorem window_width : windowBoard.width=6 := by decide
theorem window_height : windowBoard.height=10 := by decide

theorem window_widen_char (s p : Nat) (hs : 4≤s) (hp : p<windowBoard.grid.size) :
    (tapeBoard s).grid.getD (widen windowBoard.width (tapeBoard s).width p) '#' =
      windowBoard.grid.getD p '#' := by
  have hw : 0<windowBoard.width := by decide
  have hW : windowBoard.width≤(tapeBoard s).width := by simp [window_width,tapeBoard]; omega
  have hheight : (tapeBoard s).height=windowBoard.height := by rfl
  have hv:=widen_valid hw hW hheight window_dimensions (tape_dimensions s) hp
  change widen windowBoard.width (2*s+3) p < (tapeBoard s).grid.size at hv
  rw [tape_dimensions] at hv
  change widen windowBoard.width (2*s+3) p < (2*s+3)*10 at hv
  rw [show (tapeBoard s).width=2*s+3 by rfl,tape_board_char _ _ hv]
  change windowBoard.width≤2*s+3 at hW
  rw [widen_column hw hW,widen_row hw hW]
  rw [window_width,tape_char_near _ _ _ hs (Nat.mod_lt _ (by decide)),←near_char_exact]
  exact hp

-- No comparison-chart cell on the left depends on total tape length.
theorem window_widen_tile (s p : Nat) (hs : 4≤s) (hp : p<windowBoard.grid.size) (st : State) :
    (tapeBoard s).tile (relabel (widen windowBoard.width (tapeBoard s).width) st)
        (widen windowBoard.width (tapeBoard s).width p) = windowBoard.tile st p := by
  have h := window_widen_char s p hs hp
  have hg : windowBoard.gates=[] := by decide
  unfold Board.tile
  simp only [tapeBoard,List.idxOf_nil,List.length_nil,Nat.not_lt_zero,if_false,relabel]
  change _ = _
  rw [hg]
  simp only [List.idxOf_nil,List.length_nil,Nat.not_lt_zero,if_false]
  rw [←h]
  rfl

def validWindowProbe (st : State) (i : Nat) (d : Dir) : Bool :=
  (st.pos.getD i none).all (fun p =>
    p<windowBoard.grid.size &&
    (d != .right || p%windowBoard.width+1<windowBoard.width))

theorem window_neighbor_bounds :
    (List.range 60).all (fun p => dirs.all (fun d =>
      (windowBoard.neighbor p d).all (fun q => q<60))) = true := by native_decide

theorem window_probe_embedding (s : Nat) (hs : 4≤s) (st : State) (i : Nat) (d : Dir)
    (h : validWindowProbe st i d=true) :
    ProbeEmbedding windowBoard (tapeBoard s) (widen windowBoard.width (tapeBoard s).width) st i d := by
  intro p hp
  simp only [validWindowProbe,hp,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨hp',hr⟩:=h
  have hW : windowBoard.width≤(tapeBoard s).width := by simp [window_width,tapeBoard]; omega
  have hw : 0<windowBoard.width := by decide
  have hheight : (tapeBoard s).height=windowBoard.height := rfl
  refine ⟨widen_neighbor hw hW hheight window_dimensions (tape_dimensions s) hp' d ?_,
          window_widen_tile s p hs hp' st,?_,?_⟩
  · intro he
    subst d
    simpa [show (Dir.right != Dir.right)=false from rfl] using hr
  · have hg : windowBoard.gates=[] := by decide
    simp [tapeBoard,hg]
  · intro q hq
    have hd : d∈dirs := by cases d <;> simp [dirs]
    have hh:=List.all_eq_true.mp (List.all_eq_true.mp window_neighbor_bounds p (List.mem_range.mpr hp')) d hd
    have hq' : q<60 := by simpa [hq] using hh
    exact window_widen_tile s q hs hq' st

def windowPhaseAudit (i : Nat) : Nat → List Mark → State → Dir → Bool
  | 0,_,_,_ => true
  | k+1,seen,st,d =>
    if seen.contains (mark st i d) then true else
      validWindowProbe st i d &&
      match micro windowBoard st i d with
      | some (t,some e) =>
        if lost windowBoard t then true else windowPhaseAudit i k (mark st i d::seen) t e
      | _ => true

theorem window_phase_embedding (s : Nat) (hs : 4≤s) (i k : Nat) (seen : List Mark)
    (st : State) (d : Dir) (h : windowPhaseAudit i k seen st d=true) :
    phaseEmbedding windowBoard (tapeBoard s) (widen windowBoard.width (tapeBoard s).width) i k seen st d := by
  induction k generalizing seen st d with
  | zero => trivial
  | succ k ih =>
    simp only [phaseEmbedding,windowPhaseAudit] at *
    split
    · trivial
    · rename_i hc
      rw [if_neg hc] at h
      simp only [Bool.and_eq_true] at h
      refine ⟨window_probe_embedding s hs st i d h.1,?_⟩
      cases hm : micro windowBoard st i d with
      | none => trivial
      | some pair =>
        obtain ⟨t,e⟩:=pair
        cases e with
        | none => trivial
        | some e =>
          change (if lost windowBoard t then True else phaseEmbedding windowBoard (tapeBoard s) _ i k (mark st i d::seen) t e)
          by_cases hl : lost windowBoard t=true
          · simp [hl]
          · have he:=h.2
            simp only [hm,hl,if_false] at he
            rw [if_neg hl]
            exact ih _ _ _ he

theorem actual_window_phase (s : Nat) (hs : 4≤s) (i k : Nat) (seen : List Mark)
    (st : State) (d : Dir) (h : windowPhaseAudit i k seen st d=true) :
    let f:=widen windowBoard.width (tapeBoard s).width
    phase (tapeBoard s) i k (seen.map (relabelMark f)) (relabel f st) d =
      (phase windowBoard i k seen st d).map (relabel f) := by
  have hW : windowBoard.width≤(tapeBoard s).width := by simp [window_width,tapeBoard]; omega
  have hw : 0<windowBoard.width := by decide
  have hg : (tapeBoard s).gates.length=windowBoard.gates.length := by rfl
  have hgoal : (tapeBoard s).goals.size=windowBoard.goals.size := by rfl
  exact phase_embedding windowBoard (tapeBoard s) _ i k seen st d
    (widen_injective hw hW) hg hgoal (window_phase_embedding s hs i k seen st d h)

def localAuditRound (d : Dir) : List Nat → State → Option State
  | [],st => some st
  | i::is,st => do
    let k:=windowBoard.grid.size*8+1
    if !lost windowBoard st && (st.pos.getD i none).isSome && windowPhaseAudit i k [] st d then
      let t ← phase windowBoard i k [] st d
      localAuditRound d is t
    else none

def localAuditWord : List Dir → State → Option State
  | [],st => some st
  | d::ds,st => do
    let t ← localAuditRound d [0,1] st
    localAuditWord ds t

theorem actual_chart_probes :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let st:=windowState first bit
      decide (localAuditWord (letters "RULURLDD") st = some (action windowBoard st "RULURLDD")) &&
      decide (localAuditWord (letters "UD") st = some (action windowBoard st "UD")))) = true := by native_decide

theorem phase_fuel_mono (b : Board) (i k K : Nat) (seen : List Mark)
    (st t : State) (d : Dir) (hf : k≤K)
    (h : phase b i k seen st d=some t) :
    phase b i K seen st d=some t := by
  induction k generalizing K seen st t d with
  | zero => simp [phase] at h
  | succ k ih =>
    cases K with
    | zero => omega
    | succ K =>
      simp only [phase] at h ⊢
      split at h <;> rename_i hs
      · simp at h
      · rw [if_neg hs]
        cases hm : micro b st i d with
        | none => simpa [hm] using h
        | some pair =>
          obtain ⟨u,e⟩:=pair
          cases e with
          | none => simpa [hm] using h
          | some e =>
            by_cases hl : lost b u=true
            · simpa [hm,hl] using h
            · simp only [hm,hl,if_false] at h ⊢
              exact ih _ _ _ _ _ (by omega) h

theorem local_audit_round_lift (s : Nat) (hs : 4≤s) (d : Dir)
    (is : List Nat) (st t : State)
    (h : localAuditRound d is st=some t) :
    let b:=tapeBoard s
    let f:=widen windowBoard.width b.width
    serial b d (b.grid.size*8+1) is (relabel f st)=some (relabel f t) := by
  let b:=tapeBoard s
  let f:=widen windowBoard.width b.width
  have hgoal : b.goals.size=windowBoard.goals.size := rfl
  have hfuel : windowBoard.grid.size*8+1≤b.grid.size*8+1 := by
    have hgs : b.grid.size=(2*s+3)*10 := by simp [b,tapeBoard]
    rw [hgs]
    change 60*8+1≤(2*s+3)*10*8+1
    omega
  induction is generalizing st t with
  | nil =>
    simp [localAuditRound] at h
    subst t
    rfl
  | cons i is ih =>
    simp only [localAuditRound] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hl,hi⟩,hprobe⟩:=hc
      have hnot : lost windowBoard st=false := by simpa using hl
      have hnot' : lost b (relabel f st)=false := by simpa [lost,living_relabel,hgoal] using hnot
      have hi' : ((relabel f st).pos.getD i none).isNone=false := by
        rw [relabel_lookup]
        cases he : st.pos.getD i none <;> simp_all
      change serial b d (b.grid.size*8+1) (i::is) (relabel f st)=some (relabel f t)
      simp only [serial,hnot',hi',Bool.false_eq_true,if_false]
      have hphase:=actual_window_phase s hs i (windowBoard.grid.size*8+1) [] st d hprobe
      change phase b i (windowBoard.grid.size*8+1) [] (relabel f st) d =
        (phase windowBoard i (windowBoard.grid.size*8+1) [] st d).map (relabel f) at hphase
      cases he : phase windowBoard i (windowBoard.grid.size*8+1) [] st d with
      | none => simp [he] at h
      | some u =>
        rw [he] at hphase
        have hp : phase b i (windowBoard.grid.size*8+1) [] (relabel f st) d = some (relabel f u) := hphase
        rw [phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hp]
        exact ih u t (by simpa [he] using h)
    · simp at h

-- A sequence of original serial rounds, restricted to the two records
-- in the comparison window. Other records are handled separately by
-- the frame theorem rather than inventing new geometry.
def serialWord (b : Board) (is : List Nat) : List Dir → State → Option State
  | [],st => some st
  | d::ds,st => do
    let t ← serial b d (b.grid.size*8+1) is st
    serialWord b is ds t

theorem local_audit_word_lift (s : Nat) (hs : 4≤s)
    (w : List Dir) (st t : State) (h : localAuditWord w st=some t) :
    let b:=tapeBoard s
    let f:=widen windowBoard.width b.width
    serialWord b [0,1] w (relabel f st)=some (relabel f t) := by
  induction w generalizing st t with
  | nil =>
    simp [localAuditWord] at h
    subst t
    rfl
  | cons d ds ih =>
    simp only [localAuditWord] at h
    cases he : localAuditRound d [0,1] st with
    | none => simp [he] at h
    | some u =>
      have hs' := local_audit_round_lift s hs d [0,1] st u he
      simp only [serialWord,hs',Option.bind_eq_bind,Option.some_bind]
      exact ih u t (by simpa [he] using h)

theorem actual_wide_swap (s : Nat) (hs : 4≤s) (first bit : Bool) :
    let b:=tapeBoard s
    let f:=widen windowBoard.width b.width
    let st:=windowState first bit
    serialWord b [0,1] (letters "RULURLDD") (relabel f st) =
      some (relabel f (action windowBoard st "RULURLDD")) := by
  have ha : first∈[false,true] := by cases first <;> decide
  have hb : bit∈[false,true] := by cases bit <;> decide
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp actual_chart_probes first ha) bit hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact local_audit_word_lift s hs _ _ _ hc.1

theorem actual_wide_numeric (s : Nat) (hs : 4≤s) (first bit : Bool) :
    let b:=tapeBoard s
    let f:=widen windowBoard.width b.width
    let st:=windowState first bit
    serialWord b [0,1] (letters "UD") (relabel f st) =
      some (relabel f (action windowBoard st "UD")) := by
  have ha : first∈[false,true] := by cases first <;> decide
  have hb : bit∈[false,true] := by cases bit <;> decide
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp actual_chart_probes first ha) bit hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact local_audit_word_lift s hs _ _ _ hc.2

def windowBoundAudit (i bound : Nat) : Nat → List Mark → State → Dir → Bool
  | 0,_,_,_ => true
  | k+1,seen,st,d =>
    if seen.contains (mark st i d) then true else
      validWindowProbe st i d && safeProbe windowBoard st i d bound &&
      match micro windowBoard st i d with
      | some (t,some e) =>
        if lost windowBoard t then true else windowBoundAudit i bound k (mark st i d::seen) t e
      | _ => true

theorem widen_safe_probe (s : Nat) (hs : 4≤s) (st : State) (i : Nat) (d : Dir)
    (bound : Nat) (h : safeProbe windowBoard st i d bound=true) :
    safeProbe (tapeBoard s) (relabel (widen windowBoard.width (tapeBoard s).width) st) i d bound=true := by
  have hw : 0<windowBoard.width := by decide
  have hW : windowBoard.width≤(tapeBoard s).width := by simp [window_width,tapeBoard]; omega
  simp only [safeProbe,relabel_lookup]
  cases he : st.pos.getD i none with
  | none => rfl
  | some p =>
    simp only [Option.map,widen_column hw hW]
    simpa [safeProbe,he] using h

-- Composition of the physical coordinate embedding with an arbitrary
-- amount of exterior tape. The exterior snapshot may be different
-- at each serial phase, so processing order need not put the two local
-- records first; only the stated bound and no-loss conditions are used.
theorem actual_window_extra_phase (s : Nat) (hs : 4≤s) (i bound k : Nat)
    (extra : Array (Option Nat)) (seen : List Mark) (st : State) (d : Dir)
    (hi : i<st.pos.size) (hl : lost windowBoard st=false)
    (hout : ∀ q, some q∈extra → bound≤q%(tapeBoard s).width)
    (h : windowBoundAudit i bound k seen st d=true) :
    let b:=tapeBoard s
    let f:=widen windowBoard.width b.width
    phase b i k (seen.map (relabelMark f)) (augment (relabel f st) extra) d =
      (phase windowBoard i k seen st d).map (fun t => augment (relabel f t) extra) := by
  let b:=tapeBoard s
  let f:=widen windowBoard.width b.width
  have hw : 0<windowBoard.width := by decide
  have hb : 0<b.width := by simp [b,tapeBoard]
  have hW : windowBoard.width≤b.width := by simp [window_width,b,tapeBoard]; omega
  have hf := widen_injective hw hW
  have hg : b.gates.length=windowBoard.gates.length := rfl
  have hgoal : b.goals.size=windowBoard.goals.size := rfl
  induction k generalizing seen st d with
  | zero => rfl
  | succ k ih =>
    have him : i<(relabel f st).pos.size := by simpa [relabel] using hi
    change phase b i (k+1) (seen.map (relabelMark f)) (augment (relabel f st) extra) d =
      (phase windowBoard i (k+1) seen st d).map (fun t => augment (relabel f t) extra)
    simp only [phase,mark_augment _ _ _ him,mark_embedding,mark_contains f hf]
    simp only [windowBoundAudit] at h
    split
    · rfl
    · rename_i hc
      rw [if_neg hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hprobe,hbound⟩,hnext⟩:=h
      have hclear:=safe_probe_clear b (relabel f st) i d bound extra hb
        (widen_safe_probe s hs st i d bound hbound) hout
      rw [micro_frame _ _ _ _ _ him hclear,
          micro_embedding _ _ _ _ _ _ hf hg (window_probe_embedding s hs st i d hprobe)]
      cases he : micro windowBoard st i d with
      | none => rfl
      | some pair =>
        obtain ⟨t,op⟩:=pair
        cases op with
        | none => rfl
        | some e =>
          have hsize:=micro_size he
          have hli:=living_micro_continue hi he
          have hlu : lost windowBoard t=false := by simpa [lost,hli] using hl
          have hla : lost b (augment (relabel f t) extra)=false := by
            have hge : ¬living t<windowBoard.goals.size := by simpa [lost] using hlu
            simp [lost,living_augment,living_relabel,hgoal]; omega
          change (if lost b (augment (relabel f t) extra) then some (augment (relabel f t) extra) else
            phase b i k (relabelMark f (mark st i d)::seen.map (relabelMark f)) (augment (relabel f t) extra) e) =
            (if lost windowBoard t then some t else phase windowBoard i k (mark st i d::seen) t e).map
              (fun u => augment (relabel f u) extra)
          simp only [hla,hlu,Bool.false_eq_true,if_false]
          simp only [he,hlu,Bool.false_eq_true,if_false] at hnext
          exact ih _ _ _ (by omega) hlu hnext

def boundedAuditRound (d : Dir) (bound : Nat) : List Nat → State → Option State
  | [],st => some st
  | i::is,st => do
    let k:=windowBoard.grid.size*8+1
    if !lost windowBoard st && (st.pos.getD i none).isSome && windowBoundAudit i bound k [] st d then
      let t ← phase windowBoard i k [] st d
      boundedAuditRound d bound is t
    else none

def boundedAuditWord : List (Dir×Nat) → State → Option State
  | [],st => some st
  | (d,bound)::ds,st => do
    let t ← boundedAuditRound d bound [0,1] st
    boundedAuditWord ds t

theorem actual_far_probe_certificate :
    [false,true].all (fun first => [false,true].all (fun bit =>
      let st:=windowState first bit
      decide (boundedAuditWord (annotated "RULURLDD" [6,7,6,6,6,6,6,6]) st = some (action windowBoard st "RULURLDD")) &&
      decide (boundedAuditWord (annotated "UD" [6,6]) st = some (action windowBoard st "UD")))) = true := by native_decide

-- These are genuine counterexamples to the tempting stronger locality
-- statements. They specify why the footprint and serial-order hypotheses
-- cannot simply be removed in an all-size proof.
theorem artificial_right_wall_counterexample :
    windowBoard.neighbor (3*6+5) .right=none ∧
    (tapeBoard 4).neighbor (widen 6 11 (3*6+5)) .right=some (3*11+6) := by decide

theorem read_collision_counterexample :
    (micro windowBoard (windowState true false) 0 .right).isSome=true ∧
    micro windowBoard (augment (windowState true false) #[some (3*6+3)]) 0 .right=none := by decide

theorem shared_red_order_counterexample (bit : Bool) :
    press (press bit false) true ≠ press (press bit true) false := by
  cases bit <;> decide

end Bobbies
