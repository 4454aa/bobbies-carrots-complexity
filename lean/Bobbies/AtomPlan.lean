import Bobbies.ActualRight

namespace Bobbies

-- Only these three active-window words occur in the eleven physical
-- transitions. Plain groups consist of horizontal tape shifts and down
-- probes at even stops; their signed displacement is counted in slots.
inductive Atom where
  | plain (word : String) (shift : Int)
  | swap | compare | sentinel
  deriving Repr, DecidableEq

def atomWord : Atom→List Dir
  | .plain w _ => letters w
  | .swap => letters "RULURLDD"
  | .compare => letters "UD"
  | .sentinel => letters "LDRRL"

def planWord (p : List Atom) : List Dir := p.flatMap atomWord

def atomPlan : Stage→List Atom
  | .init _ => [.plain "LRRRRR" 2,.sentinel]
  | .carry z => if z.left=[] then [.plain "DDLRLLLL" (-2),.sentinel]
      else [.plain "RRLRLL" 0,.swap,.plain "RR" 1,.sentinel]
  | .scan z => if z.right=[] then [.plain "DDLR" 0] else [.plain "RRLR" 1,.compare]
  | .cmp z => if z.focus>z.right.headD 0 then [.plain "DDLLLLLR" (-2),.sentinel]
      else [.plain "RRLLLLLL" (-2),.sentinel]
  | .endTest z => if z.right=[] then [.plain "DDLRRRRR" 2,.sentinel]
      else [.plain "RRLR" 1,.swap,.plain "RR" 1,.compare]
  | .choose z => if z.right.headD 0>z.left.headD 0 then [.plain "RRLLLL" (-1),.swap,.plain "RR" 1,.sentinel]
      else [.plain "DDLR" 0,.sentinel]
  | .done => []

theorem atom_plan_word (z t : Stage) (w : List Dir) (h : stageStep z=some (w,t)) :
    planWord (atomPlan z)=w := by
  cases z with
  | done => simp [stageStep] at h
  | init c => simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h; rfl
  | carry c =>
    cases he : c.left <;> simp [stageStep,he] at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [atomPlan,he] <;> rfl
  | scan c =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan] <;> first | rfl | (split <;> first | rfl | omega)
  | cmp c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil => simp [stageStep,advanceCursor] at h
      | cons y ys =>
        simp only [stageStep,advanceCursor,Option.bind_eq_bind,Option.some_bind] at h
        split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan] <;> first | rfl | (split <;> first | rfl | omega)
  | endTest c =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan] <;> first | rfl | (split <;> first | rfl | omega)
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => simp [stageStep] at h
      | cons y ys =>
        cases r with
        | nil => simp [stageStep] at h
        | cons v vs =>
          simp only [stageStep] at h
          split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan] <;> first | rfl | (split <;> first | rfl | omega)

-- The abstract ring effects of the independent atoms. No global
-- permutation is assigned by fiat: each operation is a one-slot circular
-- shift or the single front adjacent exchange from the physical chart.
def slotLeft (xs : List Nat) : List Nat := match xs with
  | []=>[] | x::ys=>ys++[x]
def slotRight (xs : List Nat) := (slotLeft xs.reverse).reverse

theorem slot_right_append (xs : List Nat) (x : Nat) : slotRight (xs++[x])=x::xs := by
  simp [slotRight,slotLeft,List.reverse_append]

def frontSwap (xs : List Nat) : List Nat := match xs with
  | x::y::ys=>y::x::ys | _=>xs

def iterateSlot (f : List Nat→List Nat) : Nat→List Nat→List Nat
  | 0,xs=>xs | n+1,xs=>iterateSlot f n (f xs)

def slotShift (k : Int) (xs : List Nat) : List Nat :=
  if k≥0 then iterateSlot slotRight k.toNat xs else iterateSlot slotLeft (-k).toNat xs

def atomRing (a : Atom) (xs : List Nat) : List Nat := match a with
  | .plain _ k=>slotShift k xs
  | .swap=>frontSwap xs
  | .compare | .sentinel=>xs

def planRing (p : List Atom) (xs : List Nat) := p.foldl (fun a op=>atomRing op a) xs

-- Ground word verification confirms every listed signed displacement. A
-- plain D is allowed only at an even phase; all groups end even.
def plainOK (w : String) (k : Int) : Bool :=
  let t := (w.toList.foldl (fun (a : Bool×Int) c=>
    if c='R' then (a.1,a.2+1) else if c='L' then (a.1,a.2-1)
    else if c='D' then (a.1&&(a.2%2==0),a.2) else (false,a.2)) (true,0))
  t.1&&(t.2==2*k)

theorem plain_displacements : ([("LRRRRR",2),("DDLRLLLL",-2),("RRLRLL",0),("RR",1),
    ("DDLR",0),("RRLR",1),("DDLLLLLR",-2),("RRLLLLLL",-2),("DDLRRRRR",2),("RRLLLL",-1)] : List (String×Int)).all
    (fun (w,k)=>plainOK w k)=true := by native_decide


-- These identities are the list-level, width-independent composition of
-- the three physical atoms. They exactly recover stageRing, not a separately
-- reinvented permutation algorithm.
theorem atom_plan_ring (n : Nat) (z t : Stage) (w : List Dir) (hC : StageConsistent n z)
    (hn : 3≤n) (ht : t≠.done) (h : stageStep z=some (w,t)) :
    planRing (atomPlan z) (stageRing z)=stageRing t := by
  cases z with
  | done => simp [stageStep] at h
  | init c =>
    simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
    cases c with
    | mk l x r =>
      have hr := hC.2
      dsimp at hr; subst r
      cases l with
      | nil =>
        have hh := hC.1.length_eq
        simp [contents,startPerm] at hh; omega
      | cons y ys => simp [atomPlan,planRing,atomRing,stageRing,aroundPrev,contents,slotShift,iterateSlot,slotRight,slotLeft,List.reverse_append,List.append_assoc]
  | carry c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil =>
        simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
        simp [atomPlan,planRing,atomRing,stageRing,aroundPrev,aroundNext,slotShift,iterateSlot,slotLeft,List.append_assoc]
      | cons y ys =>
        simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
        cases ys <;> simp [atomPlan,planRing,atomRing,stageRing,aroundPrev,frontSwap,slotShift,iterateSlot,slotLeft,slotRight,List.reverse_append,List.append_assoc]
  | scan c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil => simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h; contradiction
      | cons y ys =>
        simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
        simp [atomPlan,planRing,atomRing,stageRing,aroundNext,aroundFocus,slotShift,iterateSlot,slotRight,slotLeft,List.reverse_append,List.append_assoc]
  | cmp c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil => simp [stageStep,advanceCursor] at h
      | cons y ys =>
        simp only [stageStep,advanceCursor,Option.bind_eq_bind,Option.some_bind] at h
        split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [atomPlan,planRing,atomRing,stageRing,aroundFocus,aroundNext,slotShift,iterateSlot,slotLeft,List.append_assoc]
        all_goals split <;> simp_all [iterateSlot,slotLeft,slotRight,List.reverse_append,List.append_assoc]
  | endTest c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => exact False.elim (hC.2 rfl)
      | cons y ys =>
        cases r with
        | nil =>
          simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
          simp [atomPlan,planRing,atomRing,stageRing,aroundPrev,aroundNext,slotShift,iterateSlot,slotRight,slotLeft,List.reverse_append,List.append_assoc]
        | cons v vs =>
          simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
          simp [atomPlan,planRing,atomRing,stageRing,aroundNext,aroundPrepared,frontSwap,slotShift,iterateSlot,slotRight,slotLeft,List.reverse_append,List.append_assoc]
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => exact False.elim (hC.2.1 rfl)
      | cons y ys =>
        cases r with
        | nil => exact False.elim (hC.2.2 rfl)
        | cons v vs =>
          simp only [stageStep] at h
          split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [atomPlan,planRing,atomRing,stageRing,aroundPrev,aroundPrepared,frontSwap,slotShift,iterateSlot,slotLeft,slotRight,List.reverse_append,List.append_assoc]
          all_goals split <;> simp_all [iterateSlot,slotLeft,slotRight,List.reverse_append,List.append_assoc]


-- The active atoms also have a simple logical red output. Swap leaves the
-- reference guard's normalized true phase; comparison and sentinel tests
-- read only the current two first slots and the first slot respectively.
def atomRed (a : Atom) (xs : List Nat) (red : Bool) : Bool :=
  match a with
  | .plain _ _=>red
  | .swap=>true
  | .compare=>decide (xs.headD 0<xs.getD 1 0)
  | .sentinel=>xs.headD 0 != 0

def atomData (a : Atom) (v : List Nat×Bool) : List Nat×Bool :=
  (atomRing a v.1,atomRed a v.1 v.2)
def planData (p : List Atom) (v : List Nat×Bool) : List Nat×Bool :=
  p.foldl (fun a op=>atomData op a) v

theorem plan_data_ring (p : List Atom) (xs : List Nat) (r : Bool) :
    (planData p (xs,r)).1=planRing p xs := by
  induction p generalizing xs r with
  | nil => rfl
  | cons a p ih => exact ih (atomRing a xs) (atomRed a xs r)

def stageTest : Stage→Atom
  | .cmp _ | .choose _ => .compare
  | _ => .sentinel

theorem atom_plan_last_test (z t : Stage) (w : List Dir) (ht : t≠.done)
    (h : stageStep z=some (w,t)) :
    ∃ p, atomPlan z=p++[stageTest t] := by
  refine ⟨(atomPlan z).dropLast,?_⟩
  cases z with
  | done => simp [stageStep] at h
  | init c => simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h; rfl
  | carry c =>
    cases he : c.left <;> simp [stageStep,he] at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [atomPlan,he,stageTest] <;> rfl
  | scan c =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h
    · contradiction
    · simp_all [atomPlan,stageTest] <;> rfl
  | cmp c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil => simp [stageStep,advanceCursor] at h
      | cons y ys =>
        simp only [stageStep,advanceCursor,Option.bind_eq_bind,Option.some_bind] at h
        split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan,stageTest]
        all_goals first | rfl | (split <;> rfl)
  | endTest c =>
    simp only [stageStep] at h
    split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan,stageTest] <;> rfl
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => simp [stageStep] at h
      | cons y ys =>
        cases r with
        | nil => simp [stageStep] at h
        | cons v vs =>
          simp only [stageStep] at h
          split at h <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;> simp_all [atomPlan,stageTest]
          all_goals first | rfl | (split <;> rfl)

theorem positive_cursor_label (n : Nat) (c : Cursor) (h : (contents c).Perm (startPerm n)) (v : Nat)
    (hv : v∈contents c) : 0<v := by
  have hm:=h.mem_iff.mp hv
  simp [startPerm] at hm
  obtain ⟨a,ha,rfl⟩:=hm
  omega

theorem startPerm_nodup (n : Nat) : (startPerm n).Nodup := by
  unfold startPerm
  apply nodup_of_inj_map (by intro x y h; omega)
  exact (List.reverse_perm _).nodup_iff.mpr List.nodup_range

theorem ring_nodup (n : Nat) (z : Stage) (h : StageConsistent n z) (hn : z≠.done) : (stageRing z).Nodup := by
  have hp:=stage_ring_perm n z h hn
  rw [hp.nodup_iff,List.nodup_cons]
  constructor
  · simp [startPerm]
  · exact startPerm_nodup n

theorem stage_test_red (n : Nat) (z : Stage) (hC : StageConsistent n z)
    (hn : z≠.done) (hi : stagePos z≠1316) (r : Bool) :
    atomRed (stageTest z) (stageRing z) r=stageRed z := by
  cases z with
  | done => exact False.elim (hn rfl)
  | init _ => exact False.elim (hi rfl)
  | carry c =>
    cases c with
    | mk l x rt =>
      cases l with
      | nil => simp [atomRed,stageTest,stageRing,aroundPrev,stageRed]
      | cons y ys =>
        have hy:=positive_cursor_label n _ hC y (by simp [contents])
        simp [atomRed,stageTest,stageRing,aroundPrev,stageRed,show y≠0 by omega]
  | scan c | endTest c =>
    have hp : (contents c).Perm (startPerm n) := by first | exact hC | exact hC.1
    cases c with
    | mk l x rt =>
      cases rt with
      | nil => simp [atomRed,stageTest,stageRing,aroundNext,stageRed]
      | cons y ys =>
        have hy:=positive_cursor_label n _ hp y (by simp [contents])
        simp [atomRed,stageTest,stageRing,aroundNext,stageRed,show y≠0 by omega]
  | cmp c =>
    cases c with
    | mk l x rt =>
      cases rt with
      | nil => exact False.elim (hC.2 rfl)
      | cons y ys =>
        have hN:=ring_nodup n _ hC hn
        have hne : x≠y := by
          intro h; subst y
          simp [stageRing,aroundFocus] at hN
        simp [atomRed,stageTest,stageRing,aroundFocus,stageRed]
        omega
  | choose c =>
    cases c with
    | mk l x rt =>
      cases l with
      | nil => exact False.elim (hC.2.1 rfl)
      | cons y ys =>
        cases rt with
        | nil => exact False.elim (hC.2.2 rfl)
        | cons v vs => rfl

theorem atom_plan_data (n : Nat) (z t : Stage) (w : List Dir) (hC : StageConsistent n z)
    (hn : 3≤n) (ht : t≠.done) (h : stageStep z=some (w,t)) :
    planData (atomPlan z) (stageRing z,stageRed z)=(stageRing t,stageRed t) := by
  obtain ⟨p,hp⟩:=atom_plan_last_test z t w ht h
  have hr:=atom_plan_ring n z t w hC hn ht h
  have hC':=stage_consistent_step n z t w hC h
  have hit : stagePos t≠1316 := by
    cases t <;> simp [stagePos]
    case init c =>
      cases z <;> simp [stageStep,advanceCursor] at h
      repeat' first | split at h | simp_all [advanceCursor]
  have hId : ∀ xs, atomRing (stageTest t) xs=xs := by intro xs; cases t <;> rfl
  have hring : (planData p (stageRing z,stageRed z)).1=stageRing t := by
    rw [plan_data_ring]
    rw [hp] at hr
    simpa [planRing,List.foldl_append,hId] using hr
  rw [hp]
  simp only [planData,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change atomData (stageTest t) (planData p (stageRing z,stageRed z))=_
  simp [atomData,hId,hring,stage_test_red n t hC' ht hit]


-- Reuse the physical fixed-room phase model. On the three active-window
-- atoms the controller and checker have no red read or write; the two
-- guard outputs below are the reference/comparison effects. Their actual
-- interleaved implementation is precisely the remaining atom locality
-- proof (not a hidden assertion of the eleven whole transition words).
def fixedWord : State→List Dir→Option State
  | v,[]=>some v
  | v,d::ds=>(fixedRound v d).bind (fun u=>fixedWord u ds)

def pairWord : State→List Dir→Option State
  | v,[]=>some v
  | v,d::ds=>(fixedTick v 0 d).bind (fun u=>(fixedTick u 3 d).bind (fun t=>pairWord t ds))

def atomicFixed (a : Atom) (redOut : Bool) (v : State) : Option State :=
  match a with
  | .plain w _=>fixedWord v (letters w)
  | _=>(pairWord v (atomWord a)).map (fun u=>
    let ord:=match a with | .compare=>packIndex (3,16) | _=>packIndex (1,16)
    let sen:=match a with | .sentinel=>packIndex (5,10) | _=>packIndex (3,11)
    ⟨(u.pos.set! 1 (some ord)).set! 2 (some sen),redOut,if redOut then 15 else 0⟩)

def atomFixedRed (a : Atom) (lastRed : Bool) (v : State) : Bool := match a with
  | .plain _ _=>v.red
  | .swap=>true
  | _=>lastRed

def planFixed (p : List Atom) (lastRed : Bool) : State→Option State
  | v=>match p with
    | []=>some v
    | a::as=>(atomicFixed a (atomFixedRed a lastRed v) v).bind (planFixed as lastRed)

theorem fixed_plan_init (r : Bool) :
    planFixed [.plain "LRRRRR" 2,.sentinel] r (fixedAt 1316 (5,10) (3,16) false)=
      some (fixedAt 981 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_carryR (r : Bool) :
    planFixed [.plain "RRLRLL" 0,.swap,.plain "RR" 1,.sentinel] r (fixedAt 981 (5,10) (1,16) true)=
      some (fixedAt 981 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_carryD (r : Bool) :
    planFixed [.plain "DDLRLLLL" (-2),.sentinel] r (fixedAt 981 (5,10) (1,16) false)=
      some (fixedAt 996 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_scanR (r : Bool) :
    planFixed [.plain "RRLR" 1,.compare] r (fixedAt 996 (5,10) (1,16) true)=
      some (fixedAt 1006 (3,11) (3,16) r) := by cases r <;> native_decide

theorem fixed_plan_scanD (r : Bool) :
    planFixed [.plain "DDLR" 0] r (fixedAt 996 (5,10) (1,16) false)=
      some (fixedAt 1148 (3,11) (1,16) false) := by cases r <;> native_decide

theorem fixed_plan_cmpD (r : Bool) :
    planFixed [.plain "DDLLLLLR" (-2),.sentinel] r (fixedAt 1006 (3,11) (3,16) false)=
      some (fixedAt 996 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_cmpR (r : Bool) :
    planFixed [.plain "RRLLLLLL" (-2),.sentinel] r (fixedAt 1006 (3,11) (3,16) true)=
      some (fixedAt 799 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_chooseD (r : Bool) :
    planFixed [.plain "DDLRRRRR" 2,.sentinel] r (fixedAt 799 (5,10) (1,16) false)=
      some (fixedAt 981 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_chooseR (r : Bool) :
    planFixed [.plain "RRLR" 1,.swap,.plain "RR" 1,.compare] r (fixedAt 799 (5,10) (1,16) true)=
      some (fixedAt 812 (3,11) (3,16) r) := by cases r <;> native_decide

theorem fixed_plan_skipD (r : Bool) :
    planFixed [.plain "DDLR" 0,.sentinel] r (fixedAt 812 (3,11) (3,16) false)=
      some (fixedAt 981 (5,10) (1,16) r) := by cases r <;> native_decide

theorem fixed_plan_skipR (r : Bool) :
    planFixed [.plain "RRLLLL" (-1),.swap,.plain "RR" 1,.sentinel] r (fixedAt 812 (3,11) (3,16) true)=
      some (fixedAt 981 (5,10) (1,16) r) := by cases r <;> native_decide


theorem stage_fixed_at (z : Stage) :
    stageFixed z=fixedAt (stagePos z) (guardPoints z).1 (guardPoints z).2 (stageRed z) := rfl

theorem plan_fixed_correct (z t : Stage) (w : List Dir) (h : stageStep z=some (w,t)) :
    planFixed (atomPlan z) (stageRed t) (stageFixed z)=some (stageFixed t) := by
  rw [stage_fixed_at z,stage_fixed_at t]
  cases z with
  | done => simp [stageStep] at h
  | init c =>
    simp [stageStep] at h; obtain ⟨rfl,rfl⟩:=h
    exact fixed_plan_init (stageRed (.carry c))
  | carry c =>
    cases hc : c.left with
    | nil =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_carryD (stageRed (.scan c))
    | cons y ys =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_carryR (stageRed (.carry ⟨ys,c.focus,y::c.right⟩))
  | scan c =>
    cases hc : c.right with
    | nil =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_scanD false
    | cons y ys =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_scanR (stageRed (.cmp c))
  | cmp c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil => simp [stageStep,advanceCursor] at h
      | cons y ys =>
        simp only [stageStep,advanceCursor,Option.bind_eq_bind,Option.some_bind] at h
        split at h
        · rename_i hx
          simp at h; obtain ⟨rfl,rfl⟩:=h
          have hxy : ¬x≤y := by omega
          simpa [atomPlan,stagePos,guardPoints,stageRed,hx,hxy] using fixed_plan_cmpD (stageRed (.scan ⟨x::l,y,ys⟩))
        · rename_i hx
          simp at h; obtain ⟨rfl,rfl⟩:=h
          have hxy : x≤y := by omega
          simpa [atomPlan,stagePos,guardPoints,stageRed,hx,hxy] using fixed_plan_cmpR (stageRed (.endTest ⟨x::l,y,ys⟩))
  | endTest c =>
    cases hc : c.right with
    | nil =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_chooseD (stageRed (.carry c))
    | cons y ys =>
      simp [stageStep,hc] at h; obtain ⟨rfl,rfl⟩:=h
      simpa [atomPlan,stagePos,guardPoints,stageRed,hc] using fixed_plan_chooseR (stageRed (.choose c))
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => simp [stageStep] at h
      | cons y ys =>
        cases r with
        | nil => simp [stageStep] at h
        | cons v vs =>
          simp only [stageStep] at h
          split at h
          · rename_i hv
            simp at h; obtain ⟨rfl,rfl⟩:=h
            simpa [atomPlan,stagePos,guardPoints,stageRed,hv] using fixed_plan_skipR (stageRed (.carry ⟨y::ys,x,v::vs⟩))
          · rename_i hv
            simp at h; obtain ⟨rfl,rfl⟩:=h
            simpa [atomPlan,stagePos,guardPoints,stageRed,hv] using fixed_plan_skipD (stageRed (.carry ⟨y::ys,v,x::vs⟩))


abbrev BoundaryState := List Nat × State

-- The abstract atom boundary is encoded into the original physical board
-- without modifying its rules, retaining the four fixed registers and
-- the original serial priority of labels including the sentinel.
def encodeBoundary (s : Nat) (a : BoundaryState) : State :=
  let xs:=a.1; let v:=a.2
  let data := (List.range (s-1)).map (fun j=>some (packIndex (dataSlotPoint s xs (s-1-j))))
  ⟨(data++[v.pos.getD 2 none,some (packIndex (dataSlotPoint s xs 0)),v.pos.getD 1 none,v.pos.getD 0 none,v.pos.getD 3 none]).toArray,
    v.red,v.turn⟩

theorem encode_stage_boundary (s : Nat) (z : Stage) :
    encodeBoundary s (stageRing z,stageFixed z)=encodedStage s z := by
  simp [encodeBoundary,stageFixed,encodedStage,List.map_append,List.map_map,Function.comp_def,pack_index_point,Array.getD]

def modelAtom (r : Bool) (a : Atom) (v : BoundaryState) : Option BoundaryState :=
  (atomicFixed a (atomFixedRed a r v.2) v.2).map (fun u=>(atomRing a v.1,u))

def modelAtoms (r : Bool) : List Atom→BoundaryState→Option BoundaryState
  | [],v=>some v
  | a::as,v=>(modelAtom r a v).bind (modelAtoms r as)

theorem model_atoms_output (r : Bool) (p : List Atom) (xs : List Nat) (v : State) :
    modelAtoms r p (xs,v)=(planFixed p r v).map (fun u=>(planRing p xs,u)) := by
  induction p generalizing xs v with
  | nil => rfl
  | cons a p ih =>
    unfold modelAtoms planFixed modelAtom
    cases h : atomicFixed a (atomFixedRed a r v) v with
    | none => simp [h]
    | some u => simp [h,ih,planRing]

theorem model_atoms_append (r : Bool) (a b : List Atom) (v : BoundaryState) :
    modelAtoms r (a++b) v=(modelAtoms r a v).bind (modelAtoms r b) := by
  induction a generalizing v with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,modelAtoms]
    cases he : modelAtom r a v with
    | none => simp [he]
    | some u => simp [he,ih]

theorem model_atoms_stage (n : Nat) (z t : Stage) (w : List Dir) (hC : StageConsistent n z)
    (hn : 3≤n) (ht : t≠.done) (h : stageStep z=some (w,t)) :
    modelAtoms (stageRed t) (atomPlan z) (stageRing z,stageFixed z)=some (stageRing t,stageFixed t) := by
  rw [model_atoms_output,plan_fixed_correct z t w h,atom_plan_ring n z t w hC hn ht h]
  rfl

theorem encode_done_won (s : Nat) (xs : List Nat) (hs : 4≤s) :
    won (actualPackA s) (encodeBoundary s (xs,stageFixed .done))=true := by
  have hg : (actualPackA s).goals=#[890,1936,1991,1998] := rfl
  have hv : stageFixed .done = ⟨#[some 890,some 1991,some 1936,some 1998],false,0⟩ := by native_decide
  unfold won lost
  rw [hg,hv]
  simp [living,encodeBoundary,Array.contains_iff_mem,←List.countP_eq_length_filter,List.countP_map,Function.comp_def]

-- Only individual canonical boundary moves remain to be connected to
-- the physical implementation. Inputs and outputs are now exact, explicit
-- ring and four-register states; this is not an assumption of a whole
-- prescribed correct word. The common cases are ordinary displacements,
-- one local adjacent swap, one adjacent numeric comparison and one
-- sentinel test. The premise restricts an atom to a real valid stage plan.
def AtomBoundaryBridge (s : Nat) : Prop :=
  ∀ z t w, StageConsistent (s-1) z → stageStep z=some (w,t) →
  ∀ pre a rest x y, atomPlan z=pre++a::rest →
    modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x →
    modelAtom (stageRed t) a x=some y →
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord a).map rotateDir)=some (encodeBoundary s y)

theorem committed_atom_plan (s : Nat) (z t : Stage) (w : List Dir)
    (hC : StageConsistent (s-1) z) (hstep : stageStep z=some (w,t)) (hA : AtomBoundaryBridge s)
    (v : BoundaryState)
    (hM : modelAtoms (stageRed t) (atomPlan z) (stageRing z,stageFixed z)=some v) :
    committedRun (actualPackA s) (encodedStage s z) (w.map rotateDir)=some (encodeBoundary s v) := by
  have hgen : ∀ pre rest x, atomPlan z=pre++rest →
      modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x →
      modelAtoms (stageRed t) rest x=some v →
      committedRun (actualPackA s) (encodeBoundary s x) ((planWord rest).map rotateDir)=some (encodeBoundary s v) := by
    intro pre rest
    induction rest generalizing pre with
    | nil =>
      intro x he hpre hrest
      simp [modelAtoms] at hrest; subst x; rfl
    | cons a rest ih =>
      intro x hplan hpre hrest
      simp only [modelAtoms] at hrest
      cases hh : modelAtom (stageRed t) a x with
      | none => simp [hh] at hrest
      | some y =>
        have hactual:=hA z t w hC hstep pre a rest x y hplan hpre hh
        have hp : modelAtoms (stageRed t) (pre++[a]) (stageRing z,stageFixed z)=some y := by
          rw [model_atoms_append,hpre]; simpa [modelAtoms] using hh
        have hplan' : atomPlan z=(pre++[a])++rest := by simpa [List.append_assoc] using hplan
        have hrest' : modelAtoms (stageRed t) rest y=some v := by simpa [hh] using hrest
        have htape:=ih (pre++[a]) y hplan' hp hrest'
        simp only [planWord,List.flatMap_cons,List.map_append,committed_append,hactual,Option.bind_eq_bind,Option.some_bind]
        exact htape
  rw [←encode_stage_boundary,←atom_plan_word z t w hstep]
  exact hgen [] (atomPlan z) _ rfl rfl hM


theorem correct_words_from_atoms (s : Nat) (hs : 4≤s) (hA : AtomBoundaryBridge s) : CorrectWordBridge s := by
  intro z hC
  cases he : stageStep z with
  | none => trivial
  | some p =>
    obtain ⟨w,t⟩:=p
    by_cases ht : t=.done
    · subst t
      let v : BoundaryState := (planRing (atomPlan z) (stageRing z),stageFixed .done)
      have hM : modelAtoms (stageRed .done) (atomPlan z) (stageRing z,stageFixed z)=some v := by
        rw [model_atoms_output,plan_fixed_correct z .done w he]; rfl
      exact ⟨encodeBoundary s v,committed_atom_plan s z .done w hC he hA v hM,encode_done_won s v.1 hs⟩
    · have hM:=model_atoms_stage (s-1) z t w hC (by omega) ht he
      have hRun:=committed_atom_plan s z t w hC he hA _ hM
      rw [encode_stage_boundary] at hRun
      refine ⟨encodedStage s t,hRun,?_⟩
      cases t <;> first | exact False.elim (ht rfl) | rfl

theorem exact_actual_under_atomic_boundary (s : Nat) (hs : 4≤s) (hA : AtomBoundaryBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_correct_words s hs (correct_words_from_atoms s hs hA)

end Bobbies
