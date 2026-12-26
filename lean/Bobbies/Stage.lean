import Bobbies.PairBridge

namespace Bobbies

-- The original logical program at decision stops. Unlike the cyclic
-- permutation map, this executes one local comparator or one adjacent
-- exchange per transition.
inductive Stage where
  | init (z : Cursor)
  | carry (z : Cursor)
  | scan (z : Cursor)
  | cmp (z : Cursor)
  | endTest (z : Cursor)
  | choose (z : Cursor)
  | done

def stagePos : Stage → Nat
  | .init _ => 1316
  | .carry _ => 981 | .scan _ => 996 | .cmp _ => 1006
  | .endTest _ => 799 | .choose _ => 812 | .done => 1148

def advanceCursor (z : Cursor) : Option Cursor :=
  match z.right with
  | [] => none
  | y::ys => some ⟨z.focus::z.left,y,ys⟩

def stageStep : Stage → Option (List Dir × Stage)
  | .init z => some (initWord,.carry z)
  | .carry z =>
    match z.left with
    | [] => some (carryD,.scan z)
    | y::ys => some (carryR,.carry ⟨ys,z.focus,y::z.right⟩)
  | .scan z =>
    if z.right.isEmpty then some (scanD,.done) else some (scanR,.cmp z)
  | .cmp z => do
    let t ← advanceCursor z
    return if z.focus>t.focus then (cmpD,.scan t) else (cmpR,.endTest t)
  | .endTest z =>
    if z.right.isEmpty then some (chooseD,.carry z) else some (chooseR,.choose z)
  | .choose z =>
    match z.left,z.right with
    | x::_,y::ys =>
      if y>x then some (skipR,.carry z)
      else some (skipD,.carry ⟨z.left,y,z.focus::ys⟩)
    | _,_ => none
  | .done => none

-- This is the same finite controller-and-checker geometry for every data
-- tape size. In particular the local algorithm selects only actual
-- first-return corridors rather than arbitrary transitions between macros.
theorem stage_corridor {s w t} (h : stageStep s=some (w,t)) :
    firstCheck (stagePos s) w (stagePos t)=true := by
  obtain ⟨hi,hcR,hcD,hsR,hsD,hmD,hmR,heD,heR,hkD,hkR⟩:=first_checked
  cases s with
  | done => simp [stageStep] at h
  | init z => simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h; exact hi
  | carry z =>
    cases hz : z.left <;> simp [stageStep,hz] at h <;> obtain ⟨rfl,rfl⟩:=h
    · exact hcD
    · exact hcR
  | scan z =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h
    · exact hsD
    · exact hsR
  | cmp z =>
    simp only [stageStep] at h
    cases hz : advanceCursor z with
    | none => simp [hz] at h
    | some u =>
      simp [hz] at h
      split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h
      · exact hmD
      · exact hmR
  | endTest z =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h
    · exact heD
    · exact heR
  | choose z =>
    cases hl : z.left <;> cases hr : z.right <;> simp [stageStep,hl,hr] at h
    rename_i x xs y ys
    split at h <;> simp_all [advanceCursor] <;> obtain ⟨rfl,rfl⟩:=h
    · exact hkR
    · exact hkD

-- Serial stage executions consume all actual direction inputs of a
-- corridor; additional stuttering inputs can only increase cost.
inductive Stages : Stage → List Dir → Stage → Prop
  | nil : Stages s [] s
  | cons : stageStep s=some (w,t) → Stages t ws q → Stages s (w++ws) q

theorem Stages.append (h : Stages s w t) (k : Stages t v q) : Stages s (w++v) q := by
  induction h with
  | nil => exact k
  | cons he _ ih =>
    rw [List.append_assoc]
    exact .cons he (ih k)

theorem stage_one (h : stageStep s=some (w,t)) : Stages s w t := by
  exact List.append_nil w ▸ Stages.cons h .nil

theorem carry_stages (left : List Nat) (x : Nat) (right : List Nat) :
    Stages (.carry ⟨left,x,right⟩) (times carryR left.length ++ carryD)
      (.scan (carryAux left x right)) := by
  induction left generalizing right with
  | nil => exact stage_one rfl
  | cons y ys ih =>
    simp only [List.length_cons,times,carryAux,List.append_assoc]
    exact .cons rfl (ih (y::right))

theorem scan_stages (l : List Nat) (x : Nat) (r : List Nat) :
    let z:=scanAux l x r
    Stages (.scan ⟨l,x,r⟩) (scanTrace x r)
      (match advanceCursor z with | none => .done | some t => .endTest t) := by
  induction r generalizing l x with
  | nil => exact stage_one rfl
  | cons y ys ih =>
    simp only [scanTrace,scanAux]
    by_cases h : x>y
    · rw [if_pos h,if_pos h]
      rw [List.append_assoc]
      exact .cons rfl (.cons (by simp [stageStep,advanceCursor,h]) (ih (x::l) y))
    · rw [if_neg h,if_neg h]
      exact .cons rfl (stage_one (by simp [stageStep,advanceCursor,h]))

def chooseTrace (z : Cursor) : List Dir :=
    match z.right with
    | [] => []
    | [_] => chooseD
    | _::w::_ => chooseR ++ if w>z.focus then skipR else skipD

theorem choose_stages {z t} (h : chooseCursor z=some t) :
    Stages (.endTest ((advanceCursor z).getD z))
      (chooseTrace z ++ times carryR (z.left.length+1) ++ carryD)
      (.scan (carryAux t.left t.focus t.right)) := by
  cases z with
  | mk l x r =>
    cases r with
    | nil => simp [chooseCursor] at h
    | cons y ys =>
      cases ys with
      | nil =>
        simp [chooseCursor] at h
        subst t
        change Stages (.endTest ⟨x::l,y,[]⟩) (chooseD ++ times carryR (l.length+1) ++ carryD) _
        rw [List.append_assoc]
        exact .cons rfl (carry_stages (x::l) y [])
      | cons w ws =>
        simp [chooseCursor] at h
        by_cases hh : w>x
        · simp [hh] at h
          subst t
          simp only [chooseTrace,if_pos hh,advanceCursor,Option.getD_some,List.append_assoc]
          exact .cons rfl (.cons (by simp [stageStep,hh]) (carry_stages (x::l) y (w::ws)))
        · simp [hh] at h
          subst t
          simp only [chooseTrace,if_neg hh,advanceCursor,Option.getD_some,List.append_assoc]
          exact .cons rfl (.cons (by simp [stageStep,hh]) (carry_stages (x::l) w (y::ws)))

theorem carry_left_empty (l : List Nat) (x : Nat) (r : List Nat) :
    (carryAux l x r).left=[] := by
  induction l generalizing r with
  | nil => rfl
  | cons y ys ih => exact ih (y::r)

theorem advance_exists {z : Cursor} (h : z.right≠[]) :
    ∃ u, advanceCursor z=some u := by
  cases z with
  | mk l x r =>
    cases r with
    | nil => simp at h
    | cons y ys => simp [advanceCursor]

theorem choose_exists {z : Cursor} (h : z.right≠[]) :
    ∃ t, chooseCursor z=some t := by
  cases z with
  | mk l x r =>
    cases r with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => simp [chooseCursor]
      | cons w ws => simp [chooseCursor]

theorem choose_trace_formula (z : Cursor) (a : List Nat)
    (ht : contents z=a) (hm : z.left.length+1=descending a)
    (h : z.right≠[]) :
    chooseTrace z =
      (if descending a+1=a.length then chooseD else
       chooseR ++ if a.getD (descending a+1) 0 > a.getD (descending a-1) 0 then skipR else skipD) := by
  have hlen := congrArg List.length ht
  have h0 : a.getD (descending a-1) 0 = z.focus := by
    rw [←hm,show z.left.length+1-1=z.left.length+0 by omega,←ht,get_from_focus]; rfl
  have h1 : a.getD (descending a+1) 0 = (z.focus::z.right).getD 2 0 := by
    rw [←hm,show z.left.length+1+1=z.left.length+2 by omega,←ht,get_from_focus]
  rw [h0,h1,←hm]
  cases z with
  | mk l x r =>
    cases r with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil =>
        simp [contents] at hlen
        have he : l.length+1+1=a.length := by omega
        simp [chooseTrace,he]
      | cons w ws =>
        simp [contents] at hlen
        have he : ¬l.length+1+1=a.length := by omega
        simp [chooseTrace,he]

-- Direct local-stage derivation of every ordinary block.
theorem ordinary_stages (x : Nat) (xs : List Nat)
    (h : 2≤(x::xs).length) (hne : descending (x::xs)<(x::xs).length)
    : ∃ z, z.left=[] ∧ contents z=cursorBlock (x::xs) ∧
      Stages (.scan ⟨[],x,xs⟩) (ordinaryTrace (x::xs)) (.scan z) := by
  let s:=scanAux [] x xs
  have hright : s.right≠[] := fun he => by
    have he':= (scan_halt_iff x xs).mp he
    omega
  obtain ⟨hc,hm⟩:=scan_at_prefix x xs
  change contents s=x::xs at hc
  change s.left.length+1=descending (x::xs) at hm
  obtain ⟨u,he⟩ := advance_exists hright
  obtain ⟨t,ht⟩ := choose_exists hright
  have hscan:=scan_stages [] x xs
  change Stages (.scan ⟨[],x,xs⟩) (scanTrace x xs)
    (match advanceCursor s with | none => .done | some t => .endTest t) at hscan
  have hst:=choose_stages ht
  rw [he] at hscan hst
  simp only [Option.getD_some] at hst
  refine ⟨carryAux t.left t.focus t.right,carry_left_empty _ _ _,?_,?_⟩
  · have h' := cursor_block_correct x xs h ht
    rw [cursorBlock_eq _ h,cycle_eq _ h]
    exact h'
  · rw [choose_trace_formula s _ hc hm hright,hm] at hst
    have hs' := hscan.append hst
    simpa only [ordinaryTrace,List.append_assoc] using hs'

theorem Stages.unique_done_aux (h : Stages s w q) (hq : q=.done) (k : Stages s v q) : w=v := by
  induction h generalizing v with
  | nil =>
    rw [hq] at k
    cases k with
    | nil => rfl
    | cons h => simp [stageStep] at h
  | @cons s w t ws q hs ht ih =>
    cases k with
    | nil => rw [hq] at hs; simp [stageStep] at hs
    | @cons s' v u vs q' hv hu =>
      rw [hs] at hv
      simp only [Option.some.injEq,Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩:=hv
      exact congrArg (List.append w) (ih hq hu)

theorem Stages.unique_done (h : Stages s w .done) (k : Stages s v .done) : w=v :=
  h.unique_done_aux rfl k

-- Scan states are canonically represented by a focus at the first record.
theorem cursor_from_contents (z : Cursor) (h : z.left=[]) :
    contents z = z.focus::z.right := by simp [contents,h]

theorem cursor_eq_emptyLeft (z : Cursor) (h : z.left=[]) : z=⟨[],z.focus,z.right⟩ := by
  cases z; simp_all

theorem terminal_stages (x : Nat) (xs : List Nat)
    (h : descending (x::xs)=(x::xs).length) :
    Stages (.scan ⟨[],x,xs⟩) (terminalTrace (x::xs).length) .done := by
  have hs:=scan_stages [] x xs
  have he: (scanAux [] x xs).right=[] := (scan_halt_iff x xs).mpr h
  have ha : advanceCursor (scanAux [] x xs) = none := by
    unfold advanceCursor
    rw [he]
  dsimp only at hs
  rw [ha] at hs
  rw [scanTrace_form,h,if_pos rfl] at hs
  exact hs

theorem route_stages (n : Nat) (x : Nat) (xs : List Nat) (k : Nat)
    (hl : (x::xs).length=n) (hn : 2≤n)
    (he : descending (orbit k (x::xs)) = (orbit k (x::xs)).length)
    (hb : ∀ j, j<k → descending (orbit j (x::xs)) < (orbit j (x::xs)).length) :
    Stages (.scan ⟨[],x,xs⟩) (routeTail n k (x::xs)) .done := by
  induction k generalizing x xs with
  | zero => rw [routeTail,←hl]; exact terminal_stages _ _ he
  | succ k ih =>
    have hne : descending (x::xs)<(x::xs).length := hb 0 (by omega)
    have hsize : 2≤(x::xs).length := by omega
    obtain ⟨z,hleft,hcontents,hst⟩:=ordinary_stages x xs hsize hne
    have hcool := (cursorBlock_eq (x::xs) hsize).trans (cycle_eq _ hsize)
    have hnew : z.focus::z.right=cursorBlock (x::xs) := (cursor_from_contents z hleft).symm.trans hcontents
    have hlen : (z.focus::z.right).length=n := by rw [hnew,cursorBlock_eq _ hsize,cycle_length,hl]
    have hterm : descending (orbit k (z.focus::z.right))=(orbit k (z.focus::z.right)).length := by
      rw [hnew,hcool]; exact he
    have hbefore (j : Nat) (hj : j<k) :
      descending (orbit j (z.focus::z.right))<(orbit j (z.focus::z.right)).length := by
      rw [hnew,hcool]; exact hb (j+1) (by omega)
    have hz : z = ⟨[],z.focus,z.right⟩ := by cases z; simp_all
    have hh:=ih z.focus z.right hlen hterm hbefore
    rw [←hz] at hh
    rw [routeTail,←hnew]
    exact hst.append hh

def initialCursor (a : List Nat) : Cursor :=
  match a.reverse with
  | [] => ⟨[],0,[]⟩
  | x::xs => ⟨xs,x,[]⟩

theorem initial_properties (a : List Nat) (h : a≠[]) :
    contents (initialCursor a) = a ∧ (initialCursor a).left.length=a.length-1 := by
  cases he : a.reverse with
  | nil =>
    have hh:=congrArg List.reverse he
    simp at hh
    exact False.elim (h hh)
  | cons x xs =>
    have hh:=congrArg List.reverse he
    have hl:=congrArg List.length he
    simp [List.reverse_cons] at hh hl
    simp [initialCursor,he,contents,hh,hl]

def initialStage (n : Nat) := Stage.init (initialCursor (startPerm n))

theorem complete_stage_route (n : Nat) (hn : 3≤n) :
    Stages (initialStage n) (rawRoute n) .done := by
  have hs : (startPerm n).length=n := by simp [startPerm]
  have h2 : 2≤(startPerm n).length := by omega
  have hc := cursorBlock_eq (startPerm n) h2
  have hcool := hc.trans (cycle_eq _ h2)
  have hd := pairwise_descending _ (start_sorted n)
  let t:=initialCursor (startPerm n)
  obtain ⟨htape,htlen⟩:=initial_properties (startPerm n) (by
    intro h; rw [h] at hs; simp at hs; omega)
  change contents t=startPerm n at htape
  change t.left.length=(startPerm n).length-1 at htlen
  let z:=carryAux t.left t.focus t.right
  have hzleft : z.left=[] := carry_left_empty _ _ _
  have hz := cursor_eq_emptyLeft z hzleft
  have hcontents : contents z=cursorBlock (startPerm n) := by
    change contents (carryAux t.left t.focus t.right)=_
    rw [carry_cursor_exact,htape,htlen,hc]
    have hsel : select (startPerm n)=(startPerm n).length-1 := by
      simp [select_eq,hd]
    simp [controllerCycle,hsel]
  have hnew : z.focus::z.right=cursorBlock (startPerm n) :=
    (cursor_from_contents z hzleft).symm.trans hcontents
  have hlen : (z.focus::z.right).length=n := by rw [hnew,hc,cycle_length,hs]
  have hcycle:=external_coollex_cycle n (by omega)
  have hf:=fac_pos n
  let k:=fac n-1
  have hk : fac n=k+1 := by dsimp [k]; omega
  have heq : orbit k (z.focus::z.right)=startPerm n := by
    rw [hnew,hcool]
    rw [hk] at hcycle
    exact hcycle.1
  have he : descending (orbit k (z.focus::z.right))=(orbit k (z.focus::z.right)).length := by
    rw [heq]; exact hd
  have hb (j : Nat) (hj : j<k) :
      descending (orbit j (z.focus::z.right))<(orbit j (z.focus::z.right)).length := by
    rw [hnew,hcool]
    have hp := orbit_perm (startPerm n) h2 (j+1)
    have hne := hcycle.2 (j+1) (by omega) (by omega)
    have hd' := descending_le (orbit (j+1) (startPerm n))
    have hneq : descending (orbit (j+1) (startPerm n)) ≠ (orbit (j+1) (startPerm n)).length :=
      fun h => hne ((sorted_return_iff hp).mp h)
    change descending (orbit (j+1) (startPerm n)) < (orbit (j+1) (startPerm n)).length
    omega
  have htail:=route_stages n z.focus z.right k hlen (by omega) he hb
  rw [←hz,hnew] at htail
  have hfirst:=carry_stages t.left t.focus t.right
  change Stages (.carry t) (times carryR t.left.length ++ carryD) (.scan z) at hfirst
  rw [htlen,hs] at hfirst
  have hh:=stage_one (show stageStep (.init t)=some (initWord,.carry t) from rfl)
  have hi:=hh.append hfirst
  change Stages (.init t) (initWord ++ (times carryR (n-1) ++ carryD)) (.scan z) at hi
  rw [←List.append_assoc] at hi
  exact hi.append htail

-- Stronger than RawWin: the direction word is accepted by the independent
-- one-local-decision state machine, with arbitrary rollback inputs omitted.
def StageWin (n : Nat) (w : List Dir) : Prop :=
  ∃ u, u.Sublist w ∧ Stages (initialStage n) u .done

theorem stage_minimum (n : Nat) (hn : 3≤n) :
    (∃ w, StageWin n w ∧ w.length=optimum n) ∧
    ∀ w, StageWin n w → optimum n≤w.length := by
  have hr:=complete_stage_route n hn
  constructor
  · exact ⟨rawRoute n,⟨rawRoute n,List.Sublist.refl _,hr⟩,(rawRoute_exact n hn).2⟩
  · intro w hw
    obtain ⟨u,hu,hs⟩:=hw
    have he:=hr.unique_done hs
    have hh:=hu.length_le
    rw [←he,(rawRoute_exact n hn).2] at hh
    exact hh

theorem GraphPath.append (h : GraphPath c s w t) (k : GraphPath c t v q) :
    GraphPath c s (w++v) q := by
  induction h with
  | nil => exact k
  | moved hs he _ ih => exact .moved hs he (ih k)

theorem Until.graph (h : Until s w q) : GraphPath controller5 s w q := by
  induction h with
  | stop => exact .nil
  | step _ hs he _ ih => exact .moved hs he ih

theorem graph_from_first {p w q} (hstop : atStop p∈stopNodes controller5)
    (h : firstCheck p w q=true) :
    GraphPath controller5 (atStop p) w (atStop q) := by
  cases w with
  | nil => simp [firstCheck] at h
  | cons d ds =>
    simp only [firstCheck,Bool.and_eq_true] at h
    cases he : gateNext controller5 (atStop p) d with
    | none => simp [he] at h
    | some t =>
      exact .moved hstop he (Until.graph (until_check_sound (by simpa [he] using h.2)))

theorem stage_pairing {s w t} (h : stageStep s=some (w,t)) :
    GraphPath controller5 (atStop (stagePos s)) w (atStop (stagePos t)) := by
  have hs : atStop (stagePos s)∈stopNodes controller5 := by
    cases s <;> simp only [stagePos]
    all_goals first | exact List.contains_iff_mem.mp (by native_decide) | simp [stageStep] at h
  exact graph_from_first hs (stage_corridor h)

theorem Stages.graph (h : Stages s w q) :
    GraphPath controller5 (atStop (stagePos s)) w (atStop (stagePos q)) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact (stage_pairing he).append ih

theorem graph_pair_realizable (h : GraphPath controller5 s w q) :
    PairPath controller5 s w q := by
  induction h with
  | nil => exact .nil
  | @moved s d t ds q hs he _ ih =>
    have hr := pair_audit_step pair_audited.2.2.2.2.2.1 hs d
    simp only [he] at hr
    exact .moved hs hr.1 ih

theorem raw_route_pair_realizable (n : Nat) (hn : 3≤n) :
    PairPath controller5 (atStop 1316) (rawRoute n) (atStop 1148) :=
  graph_pair_realizable (complete_stage_route n hn).graph


end Bobbies
