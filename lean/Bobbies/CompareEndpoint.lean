import Bobbies.CompareProduct
namespace Bobbies

def twoFlag (l r : Nat) (b : Bool) (i : Nat) := if i=l then true else if i=r then false else b

theorem twoFlag_range (l r n : Nat) (hne:l≠r) (b : Bool) :
    (List.range' 0 n).foldl (twoFlag l r) b=
      if l<n ∧ (n≤r∨r<l) then true else if r<n then false else b := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range'_1_concat,List.foldl_append,ih]
    simp only [Nat.zero_add,List.foldl_cons,List.foldl_nil,twoFlag]
    by_cases hl:n=l <;> by_cases hr:n=r <;> simp only [hl,hr,if_true,if_false]
    all_goals repeat first | split | rfl | omega

theorem compareColors_down (f : Nat→Option Nat) (is : List Nat) (r : Bool) :
    compareColors f .down is r=r := by
  induction is generalizing r with
  | nil=>rfl
  | cons i is ih=>
    change compareColors f .down is (match f i with | none=>r | some x=>compareColor .down x r)=r
    rw [ih]
    cases h:f i <;> simp [h,compareColor]

theorem compareColors_up_two (f : Nat→Option Nat) (l r n : Nat) (hne:l≠r) (hl:l<n) (hr:r<n) (b : Bool)
    (hL:f l=some 2) (hR:f r=some 4)
    (hOther:∀ i x,i≠l→i≠r→f i=some x→4<x) :
    compareColors f .up (List.range' 0 n) b=decide (r<l) := by
  have hfun : (fun b i=>match f i with | none=>b | some x=>compareColor .up x b)=twoFlag l r := by
    funext bit i
    by_cases he:i=l
    · subst i; simp [hL,twoFlag,compareColor,buttonValue]
    · by_cases he':i=r
      · subst i; simp [hR,twoFlag,compareColor,buttonValue,he]
      · cases h:f i
        · simp [twoFlag,he,he',h]
        · have hh:=hOther i _ he he' h
          simp [twoFlag,he,he',h,compareColor,show ¬(‹Nat›≤4) by omega]
  have hfold := congrArg (fun g : Bool→Nat→Bool=>(List.range' 0 n).foldl g b) hfun
  change compareColors f .up (List.range' 0 n) b=(List.range' 0 n).foldl (twoFlag l r) b at hfold
  rw [hfold,twoFlag_range l r n hne b]
  simp [hl,hr,show ¬n≤r by omega]


theorem comparison_ring_color (s : Nat) (hs:4≤s) (a b : Nat) (tail : List Nat) (v : State)
    (hV:BoundaryValid s (a::b::tail,v)) (ha:0<a) (hb:0<b) (haS:a<s) (hbS:b<s) :
    let f:=boundaryColumn s (a::b::tail)
    compareColors f .up (List.range' 0 (s-1)) v.red=decide (a<b) ∧ ∃ x,f s=some x∧4<x := by
  let xs:=a::b::tail
  let f:=boundaryColumn s xs
  have hN : xs.Nodup := hV.2.1
  have hab : a≠b := by
    intro he; subst b
    exact (List.nodup_cons.mp hN).1 (by simp)
  have hlen : xs.length=s := hV.1
  let l:=s-1-a
  let r:=s-1-b
  have hl:l<s-1 := by unfold l; omega
  have hr:r<s-1 := by unfold r; omega
  have hne:l≠r := by unfold l r; omega
  have hia : xs.idxOf a=0 := by simp [xs]
  have hib : xs.idxOf b=1 := by
    have hbeq:(a==b)=false := by simp [hab]
    simp [xs,List.idxOf_cons,hbeq]
  have hL:f l=some 2 := by
    have hla:s-1-l=a := by unfold l; omega
    simp [f,boundaryColumn,hl,hla,columnOf,hia]
  have hR:f r=some 4 := by
    have hrb:s-1-r=b := by unfold r; omega
    simp [f,boundaryColumn,hr,hrb,columnOf,hib]
  have hOther : ∀ i x,i≠l→i≠r→f i=some x→4<x := by
    intro i x hi hj hx
    obtain ⟨c,hc,rfl,hci⟩:=boundaryColumn_value s hs xs i x hx
    have hcM:=hV.2.2.1 c hc
    by_cases hsmall:4<columnOf xs c
    · exact hsmall
    exfalso
    have hcIdx : xs.idxOf c=0∨xs.idxOf c=1 := by unfold columnOf at hsmall; omega
    rcases hcIdx with he|he
    · have hca:=idx_of_member_injective c a xs hcM (by simp [xs]) (he.trans hia.symm)
      subst c
      rcases hci with hci|hci <;> unfold l at hi <;> omega
    · have hcb:=idx_of_member_injective c b xs hcM (by simp [xs]) (he.trans hib.symm)
      subst c
      rcases hci with hci|hci <;> unfold r at hj <;> omega
  have hc:=compareColors_up_two f l r (s-1) hne hl hr v.red hL hR hOther
  have horder : (r<l)=(a<b) := propext ⟨by unfold r l; omega,by unfold r l; omega⟩
  refine ⟨?_,?_⟩
  · rw [hc]; by_cases h:a<b
    · have he:r<l := by unfold l r; omega
      simp [h,he]
    · have he:¬r<l := by unfold l r; omega
      simp [h,he]
  · 
    obtain ⟨x,hx⟩:=(boundary_layout s xs).2.1
    exact ⟨x,hx,hOther s x (by unfold l; omega) (by unfold r; omega) hx⟩

def cmpStart (c : Nat) : State := ⟨#[some c,some 1991,some 1936,some 1998],true,15⟩
def cmpMid (c : Nat) (r : Bool) : State := (fixedRound (recolor (cmpStart c) r) .up).getD (cmpStart c)
def cmpEnd (c : Nat) (r : Bool) : State := (fixedRound (recolor (cmpMid c r) r) .down).getD (cmpMid c r)

theorem cmp_fixed_bridge (c : Nat) (hc:c=854∨c=108) (r : Bool) :
    fixedRound (recolor (cmpStart c) r) .up=some (cmpMid c r) ∧
    fixedControllerNotGoal (cmpStart c)=true ∧ fixedControllerNotGoal (cmpMid c r)=true ∧
    (cmpMid c r).red=r ∧ normalizedGates (cmpMid c r) ∧
    fixedRound (recolor (cmpMid c r) r) .down=some (cmpEnd c r) ∧
    atomicFixed .compare r (cmpStart c)=some (cmpEnd c r) := by
  unfold normalizedGates
  rcases hc with rfl|rfl <;> cases r <;> native_decide

theorem compare_start_pattern (s : Nat) (f : Nat→Option Nat) (st : State)
    (hP:ringPattern s .right f 0 st) : comparePattern s f .up 0 st := by
  intro i; rw [hP i]
  simp only [Nat.not_lt_zero,if_false,compareRow,show (Dir.up==Dir.up)=true from rfl,Bool.true_eq_false]
  cases f i <;> simp

theorem compare_switch_pattern (s : Nat) (f : Nat→Option Nat) (st : State)
    (hL:ringLayout s f) (hP:comparePattern s f .up (s+4) st) : comparePattern s f .down 0 st := by
  intro i; rw [hP i]
  by_cases hi:i<s+4
  · simp [compareRow,hi,show (Dir.up==Dir.up)=true from rfl,show (Dir.down==Dir.up)=false from rfl]
  · simp [hL.2.2 i (by omega) (by omega)]

theorem compare_end_pattern (s : Nat) (f : Nat→Option Nat) (st : State)
    (hL:ringLayout s f) (hP:comparePattern s f .down (s+4) st) : ringPattern s .right f 0 st := by
  intro i; rw [hP i]
  by_cases hi:i<s+4
  · simp [compareRow,hi,show (Dir.down==Dir.up)=false from rfl]
  · simp [hL.2.2 i (by omega) (by omega)]

theorem actual_compare_boundary (s : Nat) (hs:4≤s) (a b : Nat) (tail : List Nat) (c : Nat) (hc:c=854∨c=108)
    (y : BoundaryState) (r : Bool)
    (hX:BoundaryValid s (a::b::tail,cmpStart c)) (hY:BoundaryValid s y)
    (ha:0<a) (hb:0<b) (haS:a<s) (hbS:b<s) (hr:r=decide (a<b))
    (hM:modelAtom r .compare (a::b::tail,cmpStart c)=some y) :
    committedRun (actualPackA s) (encodeBoundary s (a::b::tail,cmpStart c)) ((letters "UD").map rotateDir)=some (encodeBoundary s y) := by
  let xs:=a::b::tail
  let f:=boundaryColumn s xs
  let x : BoundaryState:=(xs,cmpStart c)
  let st:=encodeBoundary s x
  have hColor:=comparison_ring_color s hs a b tail (cmpStart c) hX ha hb haS hbS
  have hV:=boundary_column_valid s hs x hX
  have hF:=boundary_clear s hs xs
  have hLayout:=boundary_layout s xs
  have hE:=boundary_even s hs xs
  have hO:=boundary_owner s hs x hX
  have hP:=compare_start_pattern s f st (boundary_data s hs x hX)
  have hview:=boundary_view s hs x hX.2.2.2.1
  have hsize:=boundary_size s hs x
  have hLive:4≤living (dataProjection s st) := by rw [boundary_live s hs x hX]; exact hs
  have hN:normalizedGates st := rfl
  have hstRed:st.red=(cmpStart c).red := rfl
  have hG:=cmp_fixed_bridge c hc r
  have hfixedUp : fixedRound (recolor (fixedView s st) (compareColors f .up (List.range' 0 (s-1)) st.red)) .up=some (cmpMid c r) := by
    rw [show fixedView s st=cmpStart c from hview,hstRed,hColor.1,←hr]
    exact hG.1
  have hW : fixedControllerNotGoal (fixedView s st)=true := by
    rw [show fixedView s st=cmpStart c from hview]
    exact hG.2.1
  obtain ⟨u,hu,hVu,hPu,hOu,hbu,hsu,hLu⟩:=actual_compare_round s hs f .up (Or.inl rfl) st (cmpMid c r)
    hV hF hLayout hP hE hO hN hsize hLive hColor.2 hW hfixedUp
  have hNu:normalizedGates u := by
    have hp:=hG.2.2.2.2.1
    have hturn : (fixedView s u).turn=(cmpMid c r).turn := congrArg State.turn hVu
    have hred : (fixedView s u).red=(cmpMid c r).red := congrArg State.red hVu
    unfold normalizedGates at hp ⊢
    change (fixedView s u).turn=if (fixedView s u).red then 15 else 0
    rw [hturn,hred]; exact hp
  have huRed : (fixedView s u).red=(cmpMid c r).red := congrArg State.red hVu
  have hfixedDown : fixedRound (recolor (fixedView s u) (compareColors f .down (List.range' 0 (s-1)) u.red)) .down=some (cmpEnd c r) := by
    rw [hVu,compareColors_down,show u.red=(cmpMid c r).red from huRed,hG.2.2.2.1]
    exact hG.2.2.2.2.2.1
  obtain ⟨t,ht,hVt,hPt,hOt,hbt,hst,hLt⟩:=actual_compare_round s hs f .down (Or.inr rfl) u (cmpEnd c r)
    hV hF hLayout (compare_switch_pattern s f u hLayout hPu) hE hOu hNu hsu (by rw [hLu]; exact hLive)
    hColor.2 (by rw [hVu]; exact hG.2.2.1) hfixedDown
  have hYeq : y=(xs,cmpEnd c r) := by
    change modelAtom r .compare (xs,cmpStart c)=some y at hM
    simp only [modelAtom,atomFixedRed,atomRing,hG.2.2.2.2.2.2,Option.map_some] at hM
    exact (Option.some.inj hM).symm
  subst y
  have hp:=compare_end_pattern s f t hLayout hPt
  have hYp:=boundary_data s hs (xs,cmpEnd c r) hY
  have hD : (dataProjection s t).pos=(dataProjection s (encodeBoundary s (xs,cmpEnd c r))).pos := by
    apply Array.ext (by simp [dataProjection,hst,boundary_size s hs])
    intro i hi hj
    have hh:=(hp i).trans (hYp i).symm
    simpa [Array.getD,hi,hj] using hh
  let y' : BoundaryState := (xs,cmpEnd c r)
  change BoundaryValid s y' at hY
  have hYsz : y'.2.pos.size=4 := hY.2.2.2.1
  have hyView : fixedView s (encodeBoundary s y')=y'.2 := boundary_view s hs y' hYsz
  have hYY : fixedView s t=y'.2 := by rw [hVt]
  have hF' : fixedView s t=fixedView s (encodeBoundary s y') := hYY.trans hyView.symm
  have hsize' : t.pos.size=(encodeBoundary s y').pos.size := hst.trans (boundary_size s hs y').symm
  have heq : t=encodeBoundary s y' := actual_view_ext s hs t _ hOt (boundary_owner s hs y' hY) hsize' hD hF'
  change committedRun (actualPackA s) st ([.up,.down].map rotateDir)=some _
  simp only [List.map_cons,List.map_nil,committedRun,hu,ht,heq,Bool.false_eq_true,if_false]
  rfl


theorem compare_last_unique (p pre rest : List Atom) (hNo : Atom.compare∉p)
    (h:p++[.compare]=pre++Atom.compare::rest) : pre=p ∧ rest=[] := by
  induction p generalizing pre rest with
  | nil =>
    cases pre with
    | nil=>simp_all
    | cons a as=>simp at h
  | cons a p ih=>
    cases pre with
    | nil=>simp_all
    | cons b bs=>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩:=h
      obtain ⟨hh,hr⟩:=ih bs rest (by simp_all) h
      simp [hh,hr]

theorem compare_plan_cases (z : Stage) (pre rest : List Atom) (hp : atomPlan z=pre++Atom.compare::rest) :
    rest=[] ∧ ((∃ c, z=.scan c ∧ c.right≠[] ∧ pre=[.plain "RRLR" 1]) ∨
      (∃ c, z=.endTest c ∧ c.right≠[] ∧ pre=[.plain "RRLR" 1,.swap,.plain "RR" 1])) := by
  have hm : Atom.compare∈atomPlan z := by rw [hp]; simp
  cases z with
  | init c => simp [atomPlan] at hm
  | carry c => simp [atomPlan] at hm; split at hm <;> simp_all
  | scan c =>
    by_cases h:c.right=[]
    · simp [atomPlan,h] at hm
    · have he : [.plain "RRLR" 1]++[Atom.compare]=pre++Atom.compare::rest := by simpa [atomPlan,h] using hp
      have hh:=compare_last_unique [.plain "RRLR" 1] pre rest (by simp) he
      exact ⟨hh.2,Or.inl ⟨c,rfl,h,hh.1⟩⟩
  | cmp c=>simp [atomPlan] at hm; split at hm <;> simp_all
  | endTest c =>
    by_cases h:c.right=[]
    · simp [atomPlan,h] at hm
    · have he : [.plain "RRLR" 1,.swap,.plain "RR" 1]++[Atom.compare]=pre++Atom.compare::rest := by simpa [atomPlan,h] using hp
      have hh:=compare_last_unique [.plain "RRLR" 1,.swap,.plain "RR" 1] pre rest (by simp) he
      exact ⟨hh.2,Or.inr ⟨c,rfl,h,hh.1⟩⟩
  | choose c=>simp [atomPlan] at hm; split at hm <;> simp_all
  | done=>simp [atomPlan] at hm

theorem model_fixed_prefix (r : Bool) (pre : List Atom) (xs : List Nat) (v : State) (x : BoundaryState)
    (hm : modelAtoms r pre (xs,v)=some x) : planFixed pre r v=some x.2 := by
  rw [model_atoms_output] at hm
  cases hv:planFixed pre r v with
  | none=>simp [hv] at hm
  | some u=>simp [hv] at hm; exact congrArg some (congrArg Prod.snd hm)

theorem compare_input_fixed (z : Stage) (r : Bool) (pre rest : List Atom) (hp : atomPlan z=pre++Atom.compare::rest)
    (x : BoundaryState) (hm : modelAtoms r pre (stageRing z,stageFixed z)=some x) :
    ∃ c,(c=854∨c=108) ∧ x.2=cmpStart c := by
  obtain ⟨hrest,hcases⟩:=compare_plan_cases z pre rest hp
  have hfix:=model_fixed_prefix r pre _ _ x hm
  rcases hcases with ⟨c,rfl,hr,hpre⟩|⟨c,rfl,hr,hpre⟩
  · have hv : stageFixed (.scan c)=fixedAt 996 (5,10) (1,16) true := by
      cases he:c.right <;> simp_all [stage_fixed_at,stagePos,guardPoints,stageRed]
    rw [hpre,hv] at hfix
    have hh : planFixed [.plain "RRLR" 1] r (fixedAt 996 (5,10) (1,16) true)=some (cmpStart 854) := by cases r <;> native_decide
    rw [hh] at hfix
    exact ⟨854,Or.inl rfl,(Option.some.inj hfix).symm⟩
  · have hv : stageFixed (.endTest c)=fixedAt 799 (5,10) (1,16) true := by
      cases he:c.right <;> simp_all [stage_fixed_at,stagePos,guardPoints,stageRed]
    rw [hpre,hv] at hfix
    have hh : planFixed [.plain "RRLR" 1,.swap,.plain "RR" 1] r (fixedAt 799 (5,10) (1,16) true)=some (cmpStart 108) := by cases r <;> native_decide
    rw [hh] at hfix
    exact ⟨108,Or.inr rfl,(Option.some.inj hfix).symm⟩


theorem compare_cursor_bound (s : Nat) (c : Cursor)
    (h:(contents c).Perm (startPerm (s-1))) (a : Nat) (ha:a∈contents c) :
    0<a ∧ a<s := by
  have hm:=h.mem_iff.mp ha
  simp [startPerm] at hm
  obtain ⟨i,hi,rfl⟩:=hm
  omega

theorem compare_target_shape (s : Nat) (t : Stage) (hC:StageConsistent (s-1) t)
    (hT:stageTest t=.compare) :
    ∃ a b tail,stageRing t=a::b::tail ∧ 0<a ∧ 0<b ∧ a<s ∧ b<s ∧ stageRed t=decide (a<b) := by
  have hn : t≠.done := by intro he; subst t; simp [stageTest] at hT
  have hi : stagePos t≠1316 := by cases t <;> simp_all [stageTest,stagePos]
  have hred:=stage_test_red (s-1) t hC hn hi false
  rw [hT] at hred
  cases t with
  | cmp c =>
    cases c with
    | mk l x r =>
      cases r with
      | nil=>exact False.elim (hC.2 rfl)
      | cons y ys =>
        have hx:=compare_cursor_bound s _ hC.1 x (by simp [contents])
        have hy:=compare_cursor_bound s _ hC.1 y (by simp [contents])
        refine ⟨x,y,ys++0::l.reverse,rfl,hx.1,hy.1,hx.2,hy.2,?_⟩
        simpa [atomRed,stageRing,aroundFocus] using hred.symm
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil=>exact False.elim (hC.2.1 rfl)
      | cons y ys =>
        cases r with
        | nil=>exact False.elim (hC.2.2 rfl)
        | cons z zs =>
          have hx:=compare_cursor_bound s _ hC.1 y (by simp [contents])
          have hy:=compare_cursor_bound s _ hC.1 z (by simp [contents])
          exact ⟨y,z,x::(zs++0::ys.reverse),rfl,hx.1,hy.1,hx.2,hy.2,rfl⟩
  | init c=>simp [stageTest] at hT
  | carry c=>simp [stageTest] at hT
  | scan c=>simp [stageTest] at hT
  | endTest c=>simp [stageTest] at hT
  | done=>simp [stageTest] at hT

theorem actual_compare_plan_atom (s : Nat) (hs:4≤s) (z t : Stage) (w : List Dir)
    (hC:StageConsistent (s-1) z) (hstep:stageStep z=some (w,t))
    (pre rest : List Atom) (x y : BoundaryState)
    (hp:atomPlan z=pre++Atom.compare::rest)
    (hm:modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x)
    (ha:modelAtom (stageRed t) .compare x=some y) :
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord .compare).map rotateDir)=some (encodeBoundary s y) := by
  obtain ⟨rfl,hcases⟩:=compare_plan_cases z pre rest hp
  have htag : stageTest t=.compare ∧ t≠.done := by
    rcases hcases with ⟨c,hz,hr,hpre⟩|⟨c,hz,hr,hpre⟩
    · subst z
      cases he:c.right <;> simp_all [stageStep,stageTest]
      rw [←hstep.2]; exact ⟨rfl,by simp⟩
    · subst z
      cases he:c.right <;> simp_all [stageStep,stageTest]
      rw [←hstep.2]; exact ⟨rfl,by simp⟩
  have hn : z≠.done := by intro he; subst z; simp [stageStep] at hstep
  have hX:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) pre _ x hp hm
  have hp' : atomPlan z=(pre++[.compare])++[] := by simpa [List.append_assoc] using hp
  have hMfull : modelAtoms (stageRed t) (pre++[.compare]) (stageRing z,stageFixed z)=some y := by
    rw [model_atoms_append,hm]; simpa [modelAtoms] using ha
  have hY:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) _ [] y hp' hMfull
  have hfull:=model_atoms_stage (s-1) z t w hC (by omega) htag.2 hstep
  have hModel : modelAtoms (stageRed t) (pre++[.compare]) (stageRing z,stageFixed z)=some (stageRing t,stageFixed t) := by
    simpa [hp'] using hfull
  have hYeq := Option.some.inj (hMfull.symm.trans hModel)
  have hXring : x.1=y.1 := by
    unfold modelAtom at ha
    cases he:atomicFixed .compare (atomFixedRed .compare (stageRed t) x.2) x.2 with
    | none=>simp [he] at ha
    | some v=>
      simp [he,atomRing] at ha
      have hh : (x.1,v).1=y.1 := congrArg Prod.fst ha
      exact hh
  have hC':=stage_consistent_step (s-1) z t w hC hstep
  obtain ⟨a,b,tail,hRing,ha0,hb0,haS,hbS,hr⟩:=compare_target_shape s t hC' htag.1
  have hXring' : x.1=a::b::tail := hXring.trans ((congrArg Prod.fst hYeq).trans hRing)
  obtain ⟨c,hc,hfix⟩:=compare_input_fixed z (stageRed t) pre [] hp x hm
  have hXeq : x=(a::b::tail,cmpStart c) := Prod.ext hXring' hfix
  rw [hXeq] at hX ha ⊢
  change committedRun (actualPackA s) (encodeBoundary s (a::b::tail,cmpStart c)) ((letters "UD").map rotateDir)=some (encodeBoundary s y)
  exact actual_compare_boundary s hs a b tail c hc y (stageRed t) hX hY ha0 hb0 haS hbS hr ha

def RemainingActiveBridge (s : Nat) : Prop :=
  ∀ z t w, StageConsistent (s-1) z → stageStep z=some (w,t) →
  ∀ pre a rest x y, (a=.swap∨a=.sentinel) →
    atomPlan z=pre++a::rest →
    modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x →
    modelAtom (stageRed t) a x=some y →
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord a).map rotateDir)=some (encodeBoundary s y)

theorem active_from_remaining (s : Nat) (hs : 4≤s) (h : RemainingActiveBridge s) : ActiveBoundaryBridge s := by
  intro z t w hC hstep pre a rest x y had hp hm ha
  rcases had with rfl|rfl|rfl
  · exact h z t w hC hstep pre .swap rest x y (Or.inl rfl) hp hm ha
  · exact actual_compare_plan_atom s hs z t w hC hstep pre rest x y hp hm ha
  · exact h z t w hC hstep pre .sentinel rest x y (Or.inr rfl) hp hm ha

theorem exact_actual_under_two_atoms (s : Nat) (hs : 4≤s) (h : RemainingActiveBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_active_atoms s hs (active_from_remaining s hs h)

end Bobbies
