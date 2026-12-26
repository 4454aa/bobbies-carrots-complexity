import Bobbies.GlobalControl

namespace Bobbies

local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

-- The last bridge is no longer a general graph or room assumption. This
-- is the exact actual state at each of the six program decisions: cyclic
-- slot order, ordinary and sentinel guard locations, the physical
-- controller pair and the normalized zero relative door vector.
def aroundPrev (z : Cursor) : List Nat :=
  match z.left with
  | [] => 0::z.focus::z.right
  | x::xs => x::z.focus::(z.right++0::xs.reverse)

def aroundNext (z : Cursor) : List Nat :=
  z.right++0::(z.left.reverse++[z.focus])

def aroundFocus (z : Cursor) : List Nat :=
  z.focus::(z.right++0::z.left.reverse)

def aroundPrepared (z : Cursor) : List Nat :=
  match z.left,z.right with
  | x::xs,y::ys => x::y::z.focus::(ys++0::xs.reverse)
  | _,_ => aroundFocus z

def stageRing : Stage → List Nat
  | .init z => 0::contents z
  | .carry z => aroundPrev z
  | .scan z | .endTest z => aroundNext z
  | .cmp z => aroundFocus z
  | .choose z => aroundPrepared z
  | .done => []

def stageRed : Stage → Bool
  | .init _ | .done => false
  | .carry z => !z.left.isEmpty
  | .scan z | .endTest z => !z.right.isEmpty
  | .cmp z => decide (z.focus≤z.right.headD 0)
  | .choose z => decide (z.right.headD 0>z.left.headD 0)

def guardPoints : Stage → Point×Point
  | .init _ => ((5,10),(3,16))
  | .carry _ | .scan _ | .endTest _ => ((5,10),(1,16))
  | .cmp _ | .choose _ => ((3,11),(3,16))
  | .done => ((3,11),(1,16))

def dataSlotPoint (s : Nat) (xs : List Nat) (v : Nat) : Point :=
  (tapeOffset s+2*((xs.idxOf v+1:Nat):Int),3)

def encodedStage (s : Nat) (z : Stage) : State :=
  let xs:=stageRing z
  let g:=guardPoints z
  let data := (List.range (s-1)).map (fun j=>dataSlotPoint s xs (s-1-j))
  let ps := data++[g.1,dataSlotPoint s xs 0,g.2,
    packPoint (ctrlIndex (stagePos z)),packPoint (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))]
  ⟨(ps.map (fun p=>some (packIndex p))).toArray,stageRed z,if stageRed z then 15 else 0⟩

def StageConsistent (n : Nat) : Stage → Prop
  | .init z => (contents z).Perm (startPerm n) ∧ z.right=[] 
  | .carry z | .scan z => (contents z).Perm (startPerm n)
  | .endTest z => (contents z).Perm (startPerm n) ∧ z.left≠[]
  | .cmp z => (contents z).Perm (startPerm n) ∧ z.right≠[]
  | .choose z => (contents z).Perm (startPerm n) ∧ z.left≠[] ∧ z.right≠[]
  | .done => True

def committedRun (b : Board) : State→List Dir→Option State
  | st,[] => some st
  | st,d::ds =>
    let t:=step b st d
    if t.2 then none else committedRun b t.1 ds

def wrongBranchDir (z : Stage) : Dir := if stageRed z then .down else .right

def guardIndexFor (s : Nat) (z : Stage) : Nat :=
  match z with
  | .cmp _ | .choose _ => requiredIndex s 1
  | _ => requiredIndex s 2

def wrongBranchAudit (b : Board) (s : Nat) (z : Stage) : Bool :=
  match z with
  | .init _ | .done => true
  | _ =>
    (committedRun b (encodedStage s z) ([wrongBranchDir z,wrongBranchDir z].map rotateDir)).any
      (fun a=>(a.pos.getD (guardIndexFor s z) none).isNone)

def checkStageOn (b : Board) (s : Nat) (z : Stage) : Bool :=
  match stageStep z with
  | none => true
  | some (w,t) =>
    match committedRun b (encodedStage s z) (w.map rotateDir) with
    | none => false
    | some a => wrongBranchAudit b s z &&
      match t with
      | .done => won b a
      | _ => decide (a=encodedStage s t)

def cursorAt (xs : List Nat) (i : Nat) : Cursor :=
  ⟨(xs.take i).reverse,xs.getD i 0,xs.drop (i+1)⟩

def candidateStages (xs : List Nat) : List Stage :=
  (List.range xs.length).flatMap (fun i=>
    let z:=cursorAt xs i
    [Stage.carry z,Stage.scan z]++
      (if i+1=xs.length then [Stage.init z] else [])++
      (if 0<i then [Stage.endTest z] else [])++
      (if i+1<xs.length then [Stage.cmp z] else [])++
      (if 0<i∧i+1<xs.length then [Stage.choose z] else []))

def stageAudit (s : Nat) : Bool :=
  let b:=actualPackA s
  ((List.range (fac (s-1))).map (fun k=>orbit k (startPerm (s-1)))).all (fun xs=>(candidateStages xs).all (checkStageOn b s))



theorem stage_consistent_step (n : Nat) (z t : Stage) (w : List Dir)
    (hC : StageConsistent n z) (h : stageStep z=some (w,t)) :
    StageConsistent n t := by
  cases z with
  | done => simp [stageStep] at h
  | init z =>
    simp only [stageStep,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩:=h
    exact hC.1
  | carry z =>
    cases z with
    | mk l x r =>
      cases l with
      | nil =>
        simp [stageStep] at h
        obtain ⟨rfl,rfl⟩:=h
        exact hC
      | cons y ys =>
        simp [stageStep] at h
        obtain ⟨rfl,rfl⟩:=h
        have hp : (contents ⟨ys,x,y::r⟩).Perm (contents ⟨y::ys,x,r⟩) := by
          simp only [contents,List.reverse_cons,List.append_assoc,List.singleton_append]
          exact List.Perm.append_left _ (.swap y x r)
        exact hp.trans hC
  | scan z =>
    simp only [stageStep] at h
    split at h
    · simp at h; obtain ⟨rfl,rfl⟩:=h; trivial
    · rename_i hr
      simp at h
      obtain ⟨rfl,rfl⟩:=h
      exact ⟨hC,by intro he; simp [he] at hr⟩
  | cmp z =>
    cases z with
    | mk l x r =>
      cases r with
      | nil => exact False.elim (hC.2 rfl)
      | cons y ys =>
        simp only [stageStep,advanceCursor,Option.bind_eq_bind,Option.some_bind] at h
        split at h
        · simp at h; obtain ⟨rfl,rfl⟩:=h
          simpa [StageConsistent,contents,List.append_assoc] using hC.1
        · simp at h; obtain ⟨rfl,rfl⟩:=h
          exact ⟨by simpa [StageConsistent,contents,List.append_assoc] using hC.1,by simp⟩
  | endTest z =>
    simp only [stageStep] at h
    split at h
    · simp at h; obtain ⟨rfl,rfl⟩:=h; exact hC.1
    · rename_i hr
      simp at h
      obtain ⟨rfl,rfl⟩:=h
      exact ⟨hC.1,hC.2,by intro he; simp [he] at hr⟩
  | choose z =>
    cases z with
    | mk l x r =>
      cases l with
      | nil => exact False.elim (hC.2.1 rfl)
      | cons y ys =>
        cases r with
        | nil => exact False.elim (hC.2.2 rfl)
        | cons v vs =>
          simp only [stageStep] at h
          split at h
          · simp at h; obtain ⟨rfl,rfl⟩:=h; exact hC.1
          · simp at h; obtain ⟨rfl,rfl⟩:=h
            have hp : (contents ⟨y::ys,v,x::vs⟩).Perm (contents ⟨y::ys,x,v::vs⟩) := by
              simp only [contents]
              exact List.Perm.append_left _ (.swap x v vs)
            exact hp.trans hC.1

theorem initial_stage_consistent (n : Nat) (hn : 3≤n) : StageConsistent n (initialStage n) := by
  have hne : startPerm n≠[] := by
    intro h
    have hh := congrArg List.length h
    simp [startPerm] at hh
    omega
  have hp:=initial_properties (startPerm n) hne
  refine ⟨?_,?_⟩
  · change (contents (initialCursor (startPerm n))).Perm (startPerm n)
    rw [hp.1]
  · unfold initialCursor
    split <;> rfl

theorem startPerm_succ (n : Nat) : startPerm (n+1)=(n+1)::startPerm n := by
  simp [startPerm,List.range_succ]

theorem startPerm_idx (n v : Nat) (hv : 0<v) (hn : v≤n) : (startPerm n).idxOf v=n-v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [startPerm_succ,List.idxOf_cons]
    by_cases h : v=n+1
    · subst v; simp
    · have hb : (n+1 == v)=false := by simp [show n+1≠v by omega]
      rw [hb]; simp [ih (by omega)]; omega

theorem encoded_initial (s : Nat) (hs : 4≤s) :
    encodedStage s (initialStage (s-1))=actualPackStart s := by
  have hne : startPerm (s-1)≠[] := by
    intro h
    have hh:=congrArg List.length h
    simp [startPerm] at hh
    omega
  have hp:=(initial_properties (startPerm (s-1)) hne).1
  simp only [encodedStage,initialStage,stageRing,hp,guardPoints,stagePos,stageRed,actualPackStart]
  have hdata : (List.range (s-1)).map (fun j=>dataSlotPoint s (0::startPerm (s-1)) (s-1-j)) =
      (List.range (s-1)).map (fun j => (tapeOffset s+2*((j:Nat):Int)+4,3)) := by
    apply List.map_congr_left
    intro j hj
    have hj':=List.mem_range.mp hj
    unfold dataSlotPoint
    have hidx : (0::startPerm (s-1)).idxOf (s-1-j)=j+1 := by
      rw [List.idxOf_cons]
      have hb : (0 == s-1-j)=false := by simp [show 0≠s-1-j by omega]
      rw [hb]; simp only [Bool.false_eq_true,if_false, Bool.cond_false]
      rw [startPerm_idx (s-1) (s-1-j) (by omega) (by omega)]
      omega
    rw [hidx]
    apply Prod.ext <;> simp <;> omega
  rw [hdata]
  have hz : dataSlotPoint s (0::startPerm (s-1)) 0=(tapeOffset s+2,3) := by simp [dataSlotPoint]
  rw [hz]
  have hc : packPoint (ctrlIndex 1316)=(65,17) := by native_decide
  have hk : packPoint (checkIndex (if phaseOf controller5 1316 then 13 else 7))=(1,21) := by native_decide
  rw [hc,hk]
  rfl

-- The precise universal remaining condition, expressed entirely in terms
-- of the original rules and the six explicit local stage encodings.
def StageBridge (s : Nat) : Prop :=
  encodedStage s (initialStage (s-1)) = actualPackStart s ∧
  ∀ z, StageConsistent (s-1) z → checkStageOn (actualPackA s) s z=true

theorem committedRun_to_run (b : Board) (st t : State) (word : List Dir)
    (h : committedRun b st word=some t) : run b st word=t := by
  induction word generalizing st t with
  | nil => simp [committedRun,run] at h ⊢; exact h
  | cons d ds ih =>
    simp only [committedRun] at h
    split at h
    · simp at h
    · exact ih _ _ h

theorem correct_stage_result (s : Nat) (z t : Stage) (w : List Dir)
    (h : stageStep z=some (w,t))
    (hcheck : checkStageOn (actualPackA s) s z=true) :
    match t with
    | .done => won (actualPackA s) (run (actualPackA s) (encodedStage s z) (w.map rotateDir))=true
    | _ => run (actualPackA s) (encodedStage s z) (w.map rotateDir)=encodedStage s t := by
  unfold checkStageOn at hcheck
  rw [h] at hcheck
  dsimp only at hcheck
  cases he : committedRun (actualPackA s) (encodedStage s z) (w.map rotateDir) with
  | none => simp [he] at hcheck
  | some u =>
    have hr:=committedRun_to_run _ _ _ _ he
    rw [hr]
    rw [he] at hcheck
    cases t <;> simp_all

theorem bridge_upper (s : Nat) (hs : 4≤s) (hb : StageBridge s) :
    won (actualPackA s) (run (actualPackA s) (actualPackStart s) ((rawRoute (s-1)).map rotateDir))=true := by
  have hroute:=complete_stage_route (s-1) (by omega)
  have hinit:=initial_stage_consistent (s-1) (by omega)
  rw [←hb.1]
  have hgen : ∀ z w, Stages z w .done → z≠.done →
      StageConsistent (s-1) z →
      won (actualPackA s) (run (actualPackA s) (encodedStage s z) (w.map rotateDir))=true := by
    intro z w h
    generalize he : Stage.done = final at h
    induction h with
    | nil =>
      intro hne _
      exact False.elim (hne rfl)
    | @cons z w t ws q hstep htail ih =>
      intro hnz hC
      have hC':=stage_consistent_step (s-1) z t w hC hstep
      have hr:=correct_stage_result s z t w hstep (hb.2 z hC)
      rw [List.map_append,run_append]
      cases t with
      | done =>
        have hnil : ws=[] := by cases htail with
          | nil => rfl
          | cons h _ => simp [stageStep] at h
        subst ws
        exact hr
      | init z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
      | carry z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
      | scan z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
      | cmp z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
      | endTest z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
      | choose z' => rw [hr]; exact ih he (by intro h; exact Stage.noConfusion (h.trans he.symm)) hC'
  exact hgen _ _ hroute (by simp [initialStage]) hinit

theorem remove_rollbacks (b : Board) (st : State) (w : List Dir) :
    ∃ u, u.Sublist w ∧ committedRun b st u=some (run b st w) := by
  induction w generalizing st with
  | nil => exact ⟨[],List.Sublist.refl [],rfl⟩
  | cons d ds ih =>
    by_cases h : (step b st d).2=true
    · have he:=rollback_identity h
      obtain ⟨u,hu,hc⟩:=ih st
      exact ⟨u,.cons d hu,by simpa [run,he] using hc⟩
    · obtain ⟨u,hu,hc⟩:=ih (step b st d).1
      exact ⟨d::u,.cons₂ d hu,by simpa only [committedRun,h,if_false,run] using hc⟩

theorem committed_append (b : Board) (st : State) (u v : List Dir) :
    committedRun b st (u++v)=(committedRun b st u).bind (fun t=>committedRun b t v) := by
  induction u generalizing st with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append,committedRun]
    split
    · rfl
    · exact ih _

theorem board_turn_bound_step (b : Board) (st : State) (d : Dir)
    (h : st.turn<2^b.gates.length) : (step b st d).1.turn<2^b.gates.length := by
  unfold step
  split
  · exact h
  · split
    · rename_i t ht
      exact serial_turn_bound b st t _ _ _ h ht
    · exact h

-- For a committed winning word the original global control projection is
-- an actual prefix; no deleted geometric moves can hide inside a corridor.
theorem committed_graph_prefix (s : Nat) (hs : 4≤s) (st : State) (z : GateNode)
    (hsize : st.pos.size=s+4) (hO : Owner s st) (hturn : st.turn<16)
    (hz : z∈stopNodes controller5) (hpos : PairAt s st z) (word : List Dir) (final : State)
    (hc : committedRun (actualPackA s) st (word.map rotateDir)=some final)
    (hw : won (actualPackA s) final=true) :
    ∃ u v, word=u++v ∧ GraphPath controller5 z u FinalGate := by
  induction word generalizing st z with
  | nil =>
    have hr:=committedRun_to_run _ _ _ _ hc
    change st=final at hr
    subst final
    exact False.elim (Bool.noConfusion ((stopped_not_won s hs st hO z hz hpos).symm.trans hw))
  | cons d ds ih =>
    let b:=actualPackA s
    have hrun := committedRun_to_run _ _ _ _ hc
    have hwin : won b (run b st ((d::ds).map rotateDir))=true := hrun ▸ hw
    have hl : lost b st=false := by
      by_cases h : lost b st=true
      · exact False.elim (Bool.noConfusion ((lost_cannot_win b st _ h).symm.trans hwin))
      · exact Bool.eq_false_iff.mpr h
    have hn : won b st=false := stopped_not_won s hs st hO z hz hpos
    change committedRun b st ((d::ds).map rotateDir)=some final at hc
    have hfalse : (step b st (rotateDir d)).2=false := by
      by_cases h : (step b st (rotateDir d)).2=true
      · simp only [List.map_cons,committedRun,h,if_true] at hc
        exact Option.noConfusion hc
      · exact Bool.eq_false_iff.mpr h
    have hct : committedRun b (step b st (rotateDir d)).1 (ds.map rotateDir)=some final := by
      simpa only [List.map_cons,committedRun,hfalse,Bool.false_eq_true,if_false] using hc
    cases he : serial b (rotateDir d) (actualFuel s) (List.range st.pos.size) st with
    | none =>
      have bad : (step b st (rotateDir d)).2=true := by
        unfold step
        rw [hl,hn]
        change (match serial b (rotateDir d) (actualFuel s) (List.range st.pos.size) st with
          | some t=>(t,false) | none=>(st,true)).2=true
        rw [he]
      exact False.elim (Bool.noConfusion (hfalse.symm.trans bad))
    | some t =>
      have hstep : (step b st (rotateDir d)).1=t := by
        unfold step
        rw [hl,hn]
        change (match serial b (rotateDir d) (actualFuel s) (List.range st.pos.size) st with
          | some t=>(t,false) | none=>(st,true)).1=t
        rw [he]
      rw [hstep] at hct
      have hwt := (committedRun_to_run _ _ _ _ hct).symm ▸ hw
      have hO':=owner_serial s hs st t _ _ _ hO he
      have hsize':= (serial_size he).trans hsize
      have ht' : t.turn<16 := serial_turn_bound b st t _ _ _ hturn he
      have hl' : lost b t=false := by
        by_cases h : lost b t=true
        · exact False.elim (Bool.noConfusion ((lost_cannot_win b t _ h).symm.trans hwt))
        · exact Bool.eq_false_iff.mpr h
      obtain ⟨z',hn',hp'⟩:=actual_pair_round s hs st t z d hsize hO hturn hz hpos he hl'
        (required_alive_for_win s hs t hO' (ds.map rotateDir) 0 (by decide) hwt)
        (required_alive_for_win s hs t hO' (ds.map rotateDir) 3 (by decide) hwt)
      rcases next_stop_or_goal z z' hz d hn' with hs'|he'
      · obtain ⟨u,v,he,hg⟩:=ih t z' hsize' hO' ht' hs' hp' hct
        exact ⟨d::u,v,congrArg (List.cons d) he,.moved hz hn' hg⟩
      · subst z'
        exact ⟨[d],ds,rfl,.moved hz hn' .nil⟩

def stageNode (z : Stage) := atStop (stagePos z)
def branchDir (z : Stage) : Dir :=
  match z with | .init _=>.left | _=>if stageRed z then .right else .down

theorem stage_correct_head {z t : Stage} {w : List Dir} (h : stageStep z=some (w,t)) :
    ∃ tail, w=branchDir z::tail := by
  cases z with
  | done => simp [stageStep] at h
  | init z =>
    simp [stageStep] at h
    obtain ⟨rfl,rfl⟩:=h
    exact ⟨_,rfl⟩
  | carry z =>
    cases hL : z.left <;> simp [stageStep,hL] at h <;> obtain ⟨rfl,rfl⟩:=h <;>
      exact ⟨_,by simp [branchDir,stageRed,hL,carryR,carryD,letters,Dir.read] <;> rfl⟩
  | scan z =>
    simp only [stageStep] at h
    split at h <;> rename_i he <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;>
      exact ⟨_,by simp [branchDir,stageRed,he,scanR,scanD,letters,Dir.read] <;> rfl⟩
  | cmp z =>
    cases hR : z.right with
    | nil => simp [stageStep,advanceCursor,hR] at h
    | cons y ys =>
      simp [stageStep,advanceCursor,hR] at h
      split at h <;> rename_i he <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h
      · have hh : ¬z.focus≤y := by omega
        exact ⟨_,by simp [branchDir,stageRed,hR,hh,cmpD,letters,Dir.read] <;> rfl⟩
      · have hh : z.focus≤y := by omega
        exact ⟨_,by simp [branchDir,stageRed,hR,hh,cmpR,letters,Dir.read] <;> rfl⟩
  | endTest z =>
    simp only [stageStep] at h
    split at h <;> rename_i he <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;>
      exact ⟨_,by simp [branchDir,stageRed,he,chooseD,chooseR,letters,Dir.read] <;> rfl⟩
  | choose z =>
    cases hL : z.left <;> cases hR : z.right <;> simp [stageStep,hL,hR] at h
    rename_i x xs y ys
    split at h <;> rename_i he <;> simp at h <;> obtain ⟨rfl,rfl⟩:=h <;>
      exact ⟨_,by simp [branchDir,stageRed,hL,hR,he,skipD,skipR,letters,Dir.read] <;> rfl⟩

def entryAllowed (p : Nat) : List Dir :=
  if p=1316 then [.left] else [.down,.right]

def entryTableCheck : Bool :=
  [1316,981,996,1006,799,812].all (fun p => dirs.all (fun d=>
    (gateNext controller5 (atStop p) d).isSome == (entryAllowed p).contains d))
theorem entry_table_checked : entryTableCheck=true := by native_decide

theorem stage_entry_allowed (z : Stage) (h : z≠.done) (d : Dir) (q : GateNode)
    (hn : gateNext controller5 (stageNode z) d=some q) :
    d=branchDir z ∨ (stagePos z≠1316 ∧ d=wrongBranchDir z) := by
  have hp : stagePos z∈[1316,981,996,1006,799,812] := by
    cases z <;> simp_all [stagePos]
  have hx := List.all_eq_true.mp (List.all_eq_true.mp entry_table_checked _ hp) d (dir_mem d)
  change (((gateNext controller5 (stageNode z) d).isSome == (entryAllowed (stagePos z)).contains d)=true) at hx
  rw [hn] at hx
  have hm : d∈entryAllowed (stagePos z) := by simpa [Bool.true_beq,List.contains_iff_mem] using hx
  cases z with
  | done => exact False.elim (h rfl)
  | init z => simp [entryAllowed,stagePos] at hm; exact Or.inl hm
  | carry z =>
    simp [entryAllowed,stagePos] at hm
    rcases hm with rfl|rfl <;> cases hb : stageRed (.carry z) <;> simp [branchDir,wrongBranchDir,stagePos,hb]
  | scan z =>
    simp [entryAllowed,stagePos] at hm
    rcases hm with rfl|rfl <;> cases hb : stageRed (.scan z) <;> simp [branchDir,wrongBranchDir,stagePos,hb]
  | cmp z =>
    simp [entryAllowed,stagePos] at hm
    rcases hm with rfl|rfl <;> cases hb : stageRed (.cmp z) <;> simp [branchDir,wrongBranchDir,stagePos,hb]
  | endTest z =>
    simp [entryAllowed,stagePos] at hm
    rcases hm with rfl|rfl <;> cases hb : stageRed (.endTest z) <;> simp [branchDir,wrongBranchDir,stagePos,hb]
  | choose z =>
    simp [entryAllowed,stagePos] at hm
    rcases hm with rfl|rfl <;> cases hb : stageRed (.choose z) <;> simp [branchDir,wrongBranchDir,stagePos,hb]

def otherWord : Stage → List Dir×Nat
  | .carry z => if stageRed (.carry z) then (carryD,996) else (carryR,981)
  | .scan z => if stageRed (.scan z) then (scanD,1148) else (scanR,1006)
  | .cmp z => if stageRed (.cmp z) then (cmpD,996) else (cmpR,799)
  | .endTest z => if stageRed (.endTest z) then (chooseD,981) else (chooseR,812)
  | .choose z => if stageRed (.choose z) then (skipD,981) else (skipR,981)
  | _ => ([],0)

theorem wrong_corridor (z : Stage) (h : z≠.done) (hi : stagePos z≠1316) :
    firstCheck (stagePos z) (otherWord z).1 (otherWord z).2=true ∧
      ∃ tail, (otherWord z).1=wrongBranchDir z::wrongBranchDir z::tail := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi',hj,hk⟩:=first_checked
  cases z with
  | done => exact False.elim (h rfl)
  | init z => exact False.elim (hi rfl)
  | carry z =>
    cases hred : stageRed (.carry z)
    · exact ⟨by simpa [otherWord,hred] using hb,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,carryR,letters,Dir.read] <;> rfl⟩⟩
    · exact ⟨by simpa [otherWord,hred] using hc,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,carryD,letters,Dir.read] <;> rfl⟩⟩
  | scan z =>
    cases hred : stageRed (.scan z)
    · exact ⟨by simpa [otherWord,hred] using hd,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,scanR,letters,Dir.read] <;> rfl⟩⟩
    · exact ⟨by simpa [otherWord,hred] using he,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,scanD,letters,Dir.read] <;> rfl⟩⟩
  | cmp z =>
    cases hred : stageRed (.cmp z)
    · exact ⟨by simpa [otherWord,hred] using hg,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,cmpR,letters,Dir.read] <;> rfl⟩⟩
    · exact ⟨by simpa [otherWord,hred] using hf,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,cmpD,letters,Dir.read] <;> rfl⟩⟩
  | endTest z =>
    cases hred : stageRed (.endTest z)
    · exact ⟨by simpa [otherWord,hred] using hi',
        ⟨_,by simp [otherWord,hred,wrongBranchDir,chooseR,letters,Dir.read] <;> rfl⟩⟩
    · exact ⟨by simpa [otherWord,hred] using hh,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,chooseD,letters,Dir.read] <;> rfl⟩⟩
  | choose z =>
    cases hred : stageRed (.choose z)
    · exact ⟨by simpa [otherWord,hred] using hk,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,skipR,letters,Dir.read] <;> rfl⟩⟩
    · exact ⟨by simpa [otherWord,hred] using hj,
        ⟨_,by simp [otherWord,hred,wrongBranchDir,skipD,letters,Dir.read] <;> rfl⟩⟩

theorem graph_nil_eq {c : ControlCase} {s q : GateNode} (h : GraphPath c s [] q) : s=q := by
  cases h; rfl

theorem graph_correct_or_wrong_prefix (z t : Stage) (w v : List Dir) (hstep : stageStep z=some (w,t))
    (hg : GraphPath controller5 (stageNode z) v FinalGate) :
    (∃ tail, v=w++tail) ∨
      (stagePos z≠1316 ∧ ∃ tail, v=wrongBranchDir z::wrongBranchDir z::tail) := by
  have hn : z≠.done := by intro he; subst z; simp [stageStep] at hstep
  cases v with
  | nil =>
    have he:=congrArg Prod.fst (graph_nil_eq hg)
    cases z <;> simp_all [stageNode,FinalGate,atStop,stagePos]
  | cons d ds =>
    have hgate : ∃ q, gateNext controller5 (stageNode z) d=some q := by
      cases hg with | moved h1 h2 _ => exact ⟨_,h2⟩
    obtain ⟨q,hq⟩:=hgate
    have hd := stage_entry_allowed z hn d q hq
    have hf:=stage_corridor hstep
    have hcut : cut FinalGate=true := by native_decide
    rcases hd with hd|⟨hinit,hd⟩
    · left
      subst d
      obtain ⟨tail,he⟩:=stage_correct_head hstep
      rw [he] at hf
      obtain ⟨rest,hr,_⟩:=graph_first_return hf hg hcut
      exact ⟨rest,by rw [hr,he]; rfl⟩
    · right
      subst d
      obtain ⟨hw,tail,he⟩:=wrong_corridor z hn hinit
      rw [he] at hw
      obtain ⟨rest,hr,_⟩:=graph_first_return hw hg hcut
      exact ⟨hinit,tail++rest,by rw [hr]; rfl⟩

theorem encoded_size (s : Nat) (hs : 4≤s) (z : Stage) :
    (encodedStage s z).pos.size=s+4 := by simp [encodedStage]; omega

theorem encoded_turn (s : Nat) (z : Stage) : (encodedStage s z).turn<16 := by
  unfold encodedStage
  simp only
  split <;> decide

theorem encoded_pair (s : Nat) (hs : 4≤s) (z : Stage) :
    PairAt s (encodedStage s z) (stageNode z) := by
  constructor
  · have h : (requiredIndex s 0)-(s-1)=3 := by simp [requiredIndex]; omega
    simp only [encodedStage,arrayD_as_q,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_append_right (by simp [requiredIndex]; omega)]
    simp only [List.length_map,List.length_range,h]
    change some (packIndex (packPoint (ctrlIndex (stagePos z))))=some (ctrlIndex (stagePos z))
    rw [pack_index_point]
  · have h : (requiredIndex s 3)-(s-1)=4 := by simp [requiredIndex]; omega
    simp only [encodedStage,arrayD_as_q,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_append_right (by simp [requiredIndex]; omega)]
    simp only [List.length_map,List.length_range,h]
    change some (packIndex (packPoint (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))))=
      some (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))
    rw [pack_index_point]

theorem correct_stage_wrong_audit (s : Nat) (z t : Stage) (w : List Dir)
    (h : stageStep z=some (w,t)) (he : checkStageOn (actualPackA s) s z=true) :
    wrongBranchAudit (actualPackA s) s z=true := by
  unfold checkStageOn at he
  rw [h] at he
  dsimp only at he
  cases hx : committedRun (actualPackA s) (encodedStage s z) (w.map rotateDir) with
  | none => simp [hx] at he
  | some u =>
    rw [hx] at he
    exact (Bool.and_eq_true_iff.mp he).1

theorem wrong_audit_death (s : Nat) (z : Stage) (hn : z≠.done) (hi : stagePos z≠1316)
    (h : wrongBranchAudit (actualPackA s) s z=true) :
    ∃ a, committedRun (actualPackA s) (encodedStage s z)
      (([wrongBranchDir z,wrongBranchDir z] : List Dir).map rotateDir)=some a ∧
      (a.pos.getD (guardIndexFor s z) none).isNone=true := by
  have hh : wrongBranchAudit (actualPackA s) s z =
    ((committedRun (actualPackA s) (encodedStage s z)
      (([wrongBranchDir z,wrongBranchDir z] : List Dir).map rotateDir)).any
        (fun a=>(a.pos.getD (guardIndexFor s z) none).isNone)) := by
    cases z <;> first | exact False.elim (hi rfl) | exact False.elim (hn rfl) | rfl
  rw [hh] at h
  cases he : committedRun (actualPackA s) (encodedStage s z)
      (([wrongBranchDir z,wrongBranchDir z] : List Dir).map rotateDir) with
  | none => rw [he] at h; contradiction
  | some a => rw [he] at h; exact ⟨a,rfl,h⟩

theorem guard_is_required (s : Nat) (z : Stage) :
    ∃ j, j<fixedNumber ∧ guardIndexFor s z=requiredIndex s j := by
  cases z <;> first | exact ⟨1,by decide,rfl⟩ | exact ⟨2,by decide,rfl⟩

theorem winning_stage_prefix (s : Nat) (hs : 4≤s) (z t : Stage) (w input : List Dir)
    (a : State) (hstep : stageStep z=some (w,t))
    (hcheck : checkStageOn (actualPackA s) s z=true)
    (hO : Owner s (encodedStage s z))
    (h : committedRun (actualPackA s) (encodedStage s z) (input.map rotateDir)=some a)
    (hw : won (actualPackA s) a=true) :
    ∃ rest, input=w++rest := by
  have hn : z≠.done := by intro he; subst z; simp [stageStep] at hstep
  have hz : stageNode z∈stopNodes controller5 := by
    cases z with
    | done => exact False.elim (hn rfl)
    | init _ => change atStop 1316 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
    | carry _ => change atStop 981 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
    | scan _ => change atStop 996 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
    | cmp _ => change atStop 1006 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
    | endTest _ => change atStop 799 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
    | choose _ => change atStop 812 ∈ stopNodes controller5; exact List.contains_iff_mem.mp (by native_decide)
  obtain ⟨u,v,hu,hg⟩:=committed_graph_prefix s hs (encodedStage s z) (stageNode z)
    (encoded_size s hs z) hO (encoded_turn s z) hz (encoded_pair s hs z) input a h hw
  rcases graph_correct_or_wrong_prefix z t w u hstep hg with ⟨rest,he⟩|⟨hi,rest,he⟩
  · exact ⟨rest++v,by rw [hu,he,List.append_assoc]⟩
  · have hbad:=correct_stage_wrong_audit s z t w hstep hcheck
    obtain ⟨b,hb,hd⟩:=wrong_audit_death s z hn hi hbad
    have hinput : input=[wrongBranchDir z,wrongBranchDir z]++(rest++v) := by rw [hu,he]; rfl
    rw [hinput,List.map_append,committed_append,hb] at h
    change committedRun (actualPackA s) b ((rest++v).map rotateDir)=some a at h
    have hrun:=committedRun_to_run _ _ _ _ hb
    have hOb : Owner s b := owner_transport s _ _ hO
      (hrun ▸ run_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) _ _)
    have hwin : won (actualPackA s) (run (actualPackA s) b ((rest++v).map rotateDir))=true := by
      rw [committedRun_to_run _ _ _ _ h]; exact hw
    obtain ⟨j,hj,hEq⟩:=guard_is_required s z
    rw [hEq] at hd
    have he':=(required_alive_for_win s hs b hOb ((rest++v).map rotateDir) j hj hwin)
    cases hguard : b.pos.getD (requiredIndex s j) none <;> simp [hguard] at hd he'

set_option maxHeartbeats 1000000 in
theorem bridge_lower (s : Nat) (hs : 4≤s) (hb : StageBridge s) (w : List Dir)
    (hw : won (actualPackA s) (run (actualPackA s) (actualPackStart s) (w.map rotateDir))=true) :
    optimum (s-1)≤w.length := by
  obtain ⟨physical,hsubl,hc⟩:=remove_rollbacks (actualPackA s) (actualPackStart s) (w.map rotateDir)
  obtain ⟨input,hsub,rfl⟩:=List.sublist_map_iff.mp hsubl
  have hroute:=complete_stage_route (s-1) (by omega)
  have hinit:=initial_stage_consistent (s-1) (by omega)
  let a:=run (actualPackA s) (actualPackStart s) (w.map rotateDir)
  have hgen : ∀ z word, Stages z word .done → StageConsistent (s-1) z →
      Owner s (encodedStage s z) → ∀ (input : List Dir),
      committedRun (actualPackA s) (encodedStage s z) (input.map rotateDir)=some a →
      word.length≤input.length := by
    intro z word hh
    generalize he : Stage.done=final at hh
    induction hh with
    | nil => simp
    | @cons z u t us q hstep htail ih =>
      intro hC hO input hrun
      have hcheck:=hb.2 z hC
      obtain ⟨rest,hr⟩:=winning_stage_prefix s hs z t u input a hstep hcheck hO hrun hw
      have hC':=stage_consistent_step (s-1) z t u hC hstep
      rw [hr,List.length_append,List.length_append]
      by_cases ht : t=.done
      · subst t
        have hnil : us=[] := by cases htail with
          | nil => rfl
          | cons h _ => simp [stageStep] at h
        simp [hnil]
      · have hEq : run (actualPackA s) (encodedStage s z) (u.map rotateDir)=encodedStage s t := by
          cases t <;> first | exact False.elim (ht rfl) | exact correct_stage_result s z _ u hstep hcheck
        have hO' : Owner s (encodedStage s t) :=
          owner_transport s _ _ hO (hEq ▸ run_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) _ _)
        rw [hr,List.map_append,committed_append] at hrun
        cases hcu : committedRun (actualPackA s) (encodedStage s z) (u.map rotateDir) with
        | none => simp [hcu] at hrun
        | some v =>
          have hv : v=encodedStage s t := (committedRun_to_run _ _ _ _ hcu).symm.trans hEq
          subst v
          rw [hcu] at hrun
          have htail' : committedRun (actualPackA s) (encodedStage s t) (rest.map rotateDir)=some a := hrun
          have hh:=ih he hC' hO' rest htail'
          omega
  have hc' : committedRun (actualPackA s) (encodedStage s (initialStage (s-1))) (input.map rotateDir)=some a := by
    rw [hb.1]; exact hc
  have hO : Owner s (encodedStage s (initialStage (s-1))) := hb.1.symm ▸ owner_start s hs
  have hlen:=hgen _ _ hroute hinit hO input hc'
  rw [(rawRoute_exact (s-1) (by omega)).2] at hlen
  exact Nat.le_trans hlen hsub.length_le

set_option maxHeartbeats 1000000 in
theorem exact_actual_under_local_bridge (s : Nat) (hs : 4≤s) (hb : StageBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length := by
  exact ⟨⟨rawRoute (s-1),bridge_upper s hs hb,(rawRoute_exact (s-1) (by omega)).2⟩,
    bridge_lower s hs hb⟩

end Bobbies

