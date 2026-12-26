import Bobbies.AtomPlan

namespace Bobbies

-- The same product now treats left, right and an even-phase downward
-- no-op. A plain direction word uses no active swap/compare facilities.
def PlainReady (s : Nat) : List Dir → (Nat→Option Nat) → State → Prop
  | [],_,_ => True
  | d::ds,f,v =>
    (d=.left∨d=.right∨d=.down) ∧
    (d=.down→∀ i x,f i=some x→x%2=0) ∧
    fixedControllerNotGoal v=true ∧
    ∃ u, fixedRound v d=some u ∧ PlainReady s ds (ringMove s d f) u

def plainColumns (s : Nat) (w : List Dir) (f : Nat→Option Nat) : Nat→Option Nat :=
  w.foldl (fun a d=>ringMove s d a) f

theorem ring_move_valid_any (s : Nat) (d : Dir) (hd : d=.left∨d=.right∨d=.down)
    (hs : 4≤s) (f : Nat→Option Nat) (h : ringValid s f) :
    ringValid s (ringMove s d f) := by
  rcases hd with hL|hR|hD
  · exact ring_move_valid s d (Or.inl hL) hs f h
  · exact ring_move_valid s d (Or.inr hR) hs f h
  · subst d
    have he : ringMove s .down f=f := by
      funext i; cases h : f i <;> simp [ringMove,ringShift,h]
    rw [he]; exact h

theorem ring_pattern_zero_change (s : Nat) (d d' : Dir) (f : Nat→Option Nat) (st : State)
    (h : ringPattern s d f 0 st) : ringPattern s d' f 0 st := by
  intro i
  simpa using h i

theorem actual_plain_word (s : Nat) (hs : 4≤s) (w : List Dir) (f : Nat→Option Nat) (st : State)
    (hV : ringValid s f) (hF : ringFixedClear s f) (hLayout : ringLayout s f)
    (hP : ringPattern s .right f 0 st) (hO : Owner s st) (hb : st.turn<16)
    (hsize : st.pos.size=s+4) (hLive : 4≤living (dataProjection s st))
    (hR : PlainReady s w f (fixedView s st)) :
    ∃ t, committedRun (actualPackA s) st (w.map rotateDir)=some t ∧
      fixedWord (fixedView s st) w=some (fixedView s t) ∧
      ringPattern s .right (plainColumns s w f) 0 t ∧
      Owner s t ∧ t.turn<16 ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  induction w generalizing f st with
  | nil => exact ⟨st,rfl,rfl,hP,hO,hb,hsize,rfl⟩
  | cons d ds ih =>
    obtain ⟨hd,heven,hw,v,hv,hrest⟩:=hR
    obtain ⟨u,hu,hFu,hPu,hOu,hbu,hsu,hLu⟩:=
      actual_ring_round s d hd hs f heven st v hV hF hLayout
        (ring_pattern_zero_change s .right d f st hP) hO hb hsize hLive hw hv
    obtain ⟨t,ht,hFt,hPt,hOt,hbt,hst,hLt⟩:=ih (ringMove s d f) u
      (ring_move_valid_any s d hd hs f hV) (ring_move_clear s d f hF)
      (ring_move_layout s d f hLayout)
      (ring_pattern_zero_change s d .right _ u hPu) hOu hbu hsu
      (by rw [hLu]; exact hLive) (by rw [hFu]; exact hrest)
    refine ⟨t,?_,?_,hPt,hOt,hbt,hst,hLt.trans hLu⟩
    · simpa [committedRun,hu] using ht
    · simp only [fixedWord,hv,Option.bind_eq_bind,Option.some_bind]
      simpa [hFu] using hFt



def columnOf (xs : List Nat) (v : Nat) := 2*(xs.idxOf v+1)

theorem pairRight_col (s x : Nat) (h : 2≤x ∧ x≤2*s) (he : x%2=0) :
  ringShift s .right (ringShift s .right x)=if x=2*s then 2 else x+2 := by
  simp [ringShift,shiftCol,physicalRight]
  split <;> repeat first | split | omega

theorem pairLeft_col (s x : Nat) (h : 2≤x ∧ x≤2*s) (he : x%2=0) :
  ringShift s .left (ringShift s .left x)=if x=2 then 2*s else x-2 := by
  simp [ringShift,shiftCol,physicalLeft]
  split <;> repeat first | split | omega

theorem mixedLR_col (s x : Nat) (h : 2≤x ∧ x≤2*s) :
  ringShift s .right (ringShift s .left x)=x := by
  simp [ringShift,shiftCol,physicalLeft,physicalRight]
  repeat first | split | omega

theorem mixedRL_col (s x : Nat) (h : 2≤x ∧ x≤2*s) :
  ringShift s .left (ringShift s .right x)=x := by
  simp [ringShift,shiftCol,physicalLeft,physicalRight]
  repeat first | split | omega

theorem right_slot_column (s : Nat) (xs : List Nat) (v : Nat)
    (hlen : xs.length=s) (hn : xs.Nodup) (hv : v∈xs) :
    ringShift s .right (ringShift s .right (columnOf xs v))=columnOf (slotRight xs) v := by
  have hi:=List.idxOf_lt_length hv
  have hh : 2≤columnOf xs v ∧ columnOf xs v≤2*s := by unfold columnOf; omega
  rw [pairRight_col s _ hh (by unfold columnOf; omega)]
  cases hr : xs.reverse with
  | nil =>
    have he := congrArg List.reverse hr
    simp at he
    simp [he] at hv
  | cons a as =>
    have hx : xs=as.reverse++[a] := by
      have he:=congrArg List.reverse hr
      simpa using he
    subst xs
    rw [slot_right_append]
    have hn2:=List.pairwise_append.mp (show List.Pairwise (fun a b : Nat=>a≠b) (as.reverse++[a]) from hn)
    have hnot : a∉as.reverse := by
      intro hm
      exact hn2.2.2 a hm a (by simp) rfl
    by_cases h : v=a
    · subst v
      simp [columnOf,List.idxOf_append,hnot,List.idxOf_cons_self] at *
      omega
    · have hv' : v∈as.reverse := by simpa [h] using hv
      rw [columnOf,columnOf,List.idxOf_append,if_pos hv',List.idxOf_cons]
      have hb : (a==v)=false := by simp [Ne.symm h]
      simp only [hb,Bool.cond_false]
      have hi':=List.idxOf_lt_length hv'
      simp at hlen hi'
      split <;> omega

theorem left_slot_column (s : Nat) (xs : List Nat) (v : Nat)
    (hlen : xs.length=s) (hn : xs.Nodup) (hv : v∈xs) :
    ringShift s .left (ringShift s .left (columnOf xs v))=columnOf (slotLeft xs) v := by
  have hi:=List.idxOf_lt_length hv
  have hh : 2≤columnOf xs v ∧ columnOf xs v≤2*s := by unfold columnOf; omega
  rw [pairLeft_col s _ hh (by unfold columnOf; omega)]
  cases xs with
  | nil => simp at hv
  | cons a as =>
    have hnot : a∉as := (List.nodup_cons.mp hn).1
    by_cases h : v=a
    · subst v
      simp [columnOf,slotLeft,List.idxOf_append,hnot,List.idxOf_cons_self] at *
      omega
    · have hv' : v∈as := by simpa [h] using hv
      have hb : (a==v)=false := by simp [Ne.symm h]
      simp [columnOf,slotLeft,List.idxOf_append,hv',List.idxOf_cons,hb]
      have hi':=List.idxOf_lt_length hv'
      split <;> omega

theorem slotLeft_perm (xs : List Nat) : (slotLeft xs).Perm xs := by
  cases xs with
  | nil => rfl
  | cons x ys => simpa [slotLeft] using (List.perm_middle (a:=x) (l₁:=ys) (l₂:=[]))

theorem slotRight_perm (xs : List Nat) : (slotRight xs).Perm xs := by
  unfold slotRight
  exact (List.reverse_perm _).trans ((slotLeft_perm _).trans (List.reverse_perm _))

theorem left_right_cancel (xs : List Nat) : slotRight (slotLeft xs)=xs := by
  cases xs with
  | nil => rfl
  | cons x ys => exact slot_right_append ys x

theorem right_left_cancel (xs : List Nat) : slotLeft (slotRight xs)=xs := by
  cases hr:xs.reverse with
  | nil =>
    have h:=congrArg List.reverse hr
    have he : xs=[] := by simpa using h
    subst xs; rfl
  | cons a as =>
    have hx : xs=as.reverse++[a] := by
      have h:=congrArg List.reverse hr
      simpa using h
    subst xs
    rw [slot_right_append]; rfl

def pairRing : Dir→Dir→List Nat→List Nat
  | .right,.right,xs=>slotRight xs
  | .left,.left,xs=>slotLeft xs
  | _,_,xs=>xs

def pairWordOK : List Dir → Prop
  | []=>True
  | a::b::xs=>((a=.left∨a=.right)∧(b=.left∨b=.right)∨a=.down∧b=.down)∧pairWordOK xs
  | _=>False

def wordRing : List Dir→List Nat→List Nat
  | a::b::ds,xs=>wordRing ds (pairRing a b xs)
  | _,xs=>xs

theorem pairRing_perm (a b : Dir) (xs : List Nat) : (pairRing a b xs).Perm xs := by
  cases a <;> cases b <;> first | exact slotRight_perm xs | exact slotLeft_perm xs | rfl

theorem pairRing_column (s : Nat) (a b : Dir) (xs : List Nat) (v : Nat)
    (hl : xs.length=s) (hn : xs.Nodup) (hv : v∈xs)
    (hdir : (a=.left∨a=.right)∧(b=.left∨b=.right)∨a=.down∧b=.down) :
    ringShift s b (ringShift s a (columnOf xs v))=columnOf (pairRing a b xs) v := by
  have hi:=List.idxOf_lt_length hv
  have hc : 2≤columnOf xs v∧columnOf xs v≤2*s := by unfold columnOf; omega
  rcases hdir with ⟨ha,hb⟩|⟨rfl,rfl⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact left_slot_column s xs v hl hn hv
    · exact mixedLR_col s _ hc
    · exact mixedRL_col s _ hc
    · exact right_slot_column s xs v hl hn hv
  · rfl

theorem wordRing_column (s : Nat) (w : List Dir) (xs : List Nat) (v : Nat)
    (hl : xs.length=s) (hn : xs.Nodup) (hv : v∈xs) (hword : pairWordOK w) :
    w.foldl (fun x d=>ringShift s d x) (columnOf xs v)=columnOf (wordRing w xs) v := by
  match w with
  | []=>rfl
  | [_]=>exact False.elim hword
  | a::b::w =>
    have hpair:=pairRing_column s a b xs v hl hn hv hword.1
    have hp:=pairRing_perm a b xs
    simp only [List.foldl_cons,wordRing]
    rw [hpair]
    exact wordRing_column s w _ v (hp.length_eq.trans hl) (hp.nodup_iff.mpr hn) (hp.mem_iff.mpr hv) hword.2
termination_by w.length


def plainKinds : List (String×Int) :=
  [("LRRRRR",2),("DDLRLLLL",-2),("RRLRLL",0),("RR",1),
    ("DDLR",0),("RRLR",1),("DDLLLLLR",-2),("RRLLLLLL",-2),("DDLRRRRR",2),("RRLLLL",-1)]

theorem valid_plain_pairs (w : String) (k : Int) (h : (w,k)∈plainKinds) :
    pairWordOK (letters w) := by
  simp only [plainKinds,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;>
     simp [pairWordOK,letters,Dir.read]

theorem plain_word_ring (w : String) (k : Int) (h : (w,k)∈plainKinds) (xs : List Nat) :
    wordRing (letters w) xs=slotShift k xs := by
  simp only [plainKinds,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h
  all_goals first | rfl | simp [wordRing,pairRing,letters,Dir.read,slotShift,iterateSlot,left_right_cancel,right_left_cancel]

theorem actual_plain_column (s : Nat) (w : String) (k : Int) (h : (w,k)∈plainKinds)
    (xs : List Nat) (v : Nat) (hl : xs.length=s) (hn : xs.Nodup) (hv : v∈xs) :
    (letters w).foldl (fun x d=>ringShift s d x) (columnOf xs v)=columnOf (slotShift k xs) v := by
  rw [wordRing_column s _ xs v hl hn hv (valid_plain_pairs w k h),plain_word_ring w k h]



def fixedSafeWord : State→List Dir→Bool
  | _,[]=>true
  | v,d::ds=>fixedControllerNotGoal v && ((fixedRound v d).any (fun u=>fixedSafeWord u ds))

def evenColumns (f : Nat→Option Nat) : Prop := ∀ i x,f i=some x→x%2=0

theorem pair_even (s : Nat) (a b : Dir) (f : Nat→Option Nat) (hV : ringValid s f)
    (hE : evenColumns f)
    (hd : (a=.left∨a=.right)∧(b=.left∨b=.right)∨a=.down∧b=.down) :
    evenColumns (ringMove s b (ringMove s a f)) := by
  intro i x hx
  obtain ⟨y,hy,rfl⟩:=Option.map_eq_some'.mp hx
  obtain ⟨z,hz,rfl⟩:=Option.map_eq_some'.mp hy
  have he:=hE i z hz
  have hr : 2≤z∧z≤2*s := by have h:=hV.1 i z hz; have he:=hE i z hz; omega
  rcases hd with ⟨ha,hb⟩|⟨rfl,rfl⟩
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rw [pairLeft_col s z hr (hE i z hz)]; split <;> omega
    · rw [mixedLR_col s z hr]; exact hE i z hz
    · rw [mixedRL_col s z hr]; exact hE i z hz
    · rw [pairRight_col s z hr (hE i z hz)]; split <;> omega
  · exact hE i z hz

theorem fixed_safe_ready (s : Nat) (hs : 4≤s) (w : List Dir) (f : Nat→Option Nat) (v : State)
    (hV : ringValid s f) (hE : evenColumns f) (hW : pairWordOK w) (hS : fixedSafeWord v w=true) :
    PlainReady s w f v := by
  match w with
  | []=>trivial
  | [_]=>exact False.elim hW
  | a::b::w =>
    have hA : a=.left∨a=.right∨a=.down := hW.1.elim (fun h=>h.1.elim Or.inl (fun h=>Or.inr (Or.inl h))) (fun h=>Or.inr (Or.inr h.1))
    have hB : b=.left∨b=.right∨b=.down := hW.1.elim (fun h=>h.2.elim Or.inl (fun h=>Or.inr (Or.inl h))) (fun h=>Or.inr (Or.inr h.2))
    have hEB : b=.down→evenColumns (ringMove s a f) := by
      intro hb
      rcases hW.1 with h|⟨ha,_⟩
      · rcases h.2 with he|he <;> rw [hb] at he <;> contradiction
      · subst a
        intro i x hx
        obtain ⟨y,hy,rfl⟩:=Option.map_eq_some'.mp hx
        exact hE i y hy
    simp only [fixedSafeWord,Bool.and_eq_true] at hS
    cases huv : fixedRound v a with
    | none => simp [huv] at hS
    | some u =>
      simp only [huv,Option.any] at hS
      cases htu : fixedRound u b with
      | none=>simp [htu] at hS
      | some t =>
        simp only [htu,Option.any] at hS
        refine ⟨hA,fun _=>hE,hS.1,u,huv,hB,hEB,(Bool.and_eq_true_iff.mp hS.2).1,t,htu,?_⟩
        exact fixed_safe_ready s hs w _ t
          (ring_move_valid_any s b hB hs _ (ring_move_valid_any s a hA hs f hV))
          (pair_even s a b f hV hE hW.1) hW.2 (Bool.and_eq_true_iff.mp hS.2).2
termination_by w.length

def allPlainSafe (r : Bool) : List Atom→State→Bool
  | [],_=>true
  | a::as,v=>
    (match a with | .plain w _=>fixedSafeWord v (letters w) | _=>true) &&
    ((atomicFixed a (atomFixedRed a r v) v).any (fun u=>allPlainSafe r as u))

-- Only compact fixed registers are evaluated; no width or arrangement is
-- enumerated. The accompanying induction applies these checks for any ring.
theorem fixed_plan_safe_cases (r : Bool) :
  allPlainSafe r [.plain "LRRRRR" 2,.sentinel] (fixedAt 1316 (5,10) (3,16) false)=true ∧
  allPlainSafe r [.plain "RRLRLL" 0,.swap,.plain "RR" 1,.sentinel] (fixedAt 981 (5,10) (1,16) true)=true ∧
  allPlainSafe r [.plain "DDLRLLLL" (-2),.sentinel] (fixedAt 981 (5,10) (1,16) false)=true ∧
  allPlainSafe r [.plain "RRLR" 1,.compare] (fixedAt 996 (5,10) (1,16) true)=true ∧
  allPlainSafe r [.plain "DDLR" 0] (fixedAt 996 (5,10) (1,16) false)=true ∧
  allPlainSafe r [.plain "DDLLLLLR" (-2),.sentinel] (fixedAt 1006 (3,11) (3,16) false)=true ∧
  allPlainSafe r [.plain "RRLLLLLL" (-2),.sentinel] (fixedAt 1006 (3,11) (3,16) true)=true ∧
  allPlainSafe r [.plain "DDLRRRRR" 2,.sentinel] (fixedAt 799 (5,10) (1,16) false)=true ∧
  allPlainSafe r [.plain "RRLR" 1,.swap,.plain "RR" 1,.compare] (fixedAt 799 (5,10) (1,16) true)=true ∧
  allPlainSafe r [.plain "DDLR" 0,.sentinel] (fixedAt 812 (3,11) (3,16) false)=true ∧
  allPlainSafe r [.plain "RRLLLL" (-1),.swap,.plain "RR" 1,.sentinel] (fixedAt 812 (3,11) (3,16) true)=true := by
  cases r <;> native_decide

theorem all_plain_safe_stage (z : Stage) (r : Bool) :
    allPlainSafe r (atomPlan z) (stageFixed z)=true := by
  rw [stage_fixed_at]
  have h:=fixed_plan_safe_cases r
  cases z with
  | init c => exact h.1
  | carry c =>
    cases he:c.left with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.1
  | scan c =>
    cases he:c.right with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.2.2.1
  | cmp c =>
    by_cases he:c.focus>c.right.headD 0
    · have hf : ¬c.focus≤c.right.headD 0 := by omega
      simpa only [atomPlan,stagePos,guardPoints,stageRed,he,hf,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.1
    · have hf : c.focus≤c.right.headD 0 := by omega
      simpa only [atomPlan,stagePos,guardPoints,stageRed,he,hf,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.1
  | endTest c =>
    cases he:c.right with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.2.2.2.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.2.2.2.2.2.2.2.1
  | choose c =>
    by_cases he:c.right.headD 0>c.left.headD 0
    · simpa only [atomPlan,stagePos,guardPoints,stageRed,he,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.2.2.2.2
    · simpa only [atomPlan,stagePos,guardPoints,stageRed,he,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.2.2.2.1
  | done => rfl

theorem plain_safe_at_prefix (r : Bool) (pre rest : List Atom) (w : String) (k : Int)
    (xs : List Nat) (v : State) (x : BoundaryState)
    (hS : allPlainSafe r (pre++Atom.plain w k::rest) v=true)
    (hM : modelAtoms r pre (xs,v)=some x) :
    fixedSafeWord x.2 (letters w)=true := by
  induction pre generalizing xs v x with
  | nil =>
    simp [modelAtoms] at hM; subst x
    exact (Bool.and_eq_true_iff.mp hS).1
  | cons a pre ih =>
    simp only [List.cons_append,allPlainSafe,Bool.and_eq_true_iff] at hS
    simp only [modelAtoms,modelAtom] at hM
    cases hu : atomicFixed a (atomFixedRed a r v) v with
    | none => simp [hu] at hS
    | some u =>
      have hm : modelAtoms r pre (atomRing a xs,u)=some x := by simpa [hu] using hM
      exact ih (atomRing a xs) u x (by simpa [hu,Option.any] using hS.2) hm

theorem plain_kind_of_plan (z : Stage) (w : String) (k : Int)
    (hm : Atom.plain w k∈atomPlan z) : (w,k)∈plainKinds := by
  cases z <;> simp only [atomPlan] at hm
  all_goals try split at hm
  all_goals simp_all [plainKinds]
  all_goals rcases hm with hm|hm <;> simp_all


theorem plainColumns_lookup (s : Nat) (w : List Dir) (f : Nat→Option Nat) (i : Nat) :
  plainColumns s w f i=(f i).map (fun x=>w.foldl (fun x d=>ringShift s d x) x) := by
  induction w generalizing f with
  | nil => cases h:f i <;> simp [plainColumns,h]
  | cons d ds ih =>
    change plainColumns s ds (ringMove s d f) i=_
    rw [ih]
    cases h:f i <;> simp [ringMove,h]

def boundaryColumn (s : Nat) (xs : List Nat) (i : Nat) : Option Nat :=
  if i<s-1 then some (columnOf xs (s-1-i))
  else if i=s then some (columnOf xs 0) else none

theorem plainColumns_boundary (s : Nat) (w : String) (k : Int) (h : (w,k)∈plainKinds)
    (xs : List Nat) (hs : 4≤s) (hl : xs.length=s) (hn : xs.Nodup) (hc : ∀ v,v<s→v∈xs) :
    plainColumns s (letters w) (boundaryColumn s xs)=boundaryColumn s (slotShift k xs) := by
  funext i
  rw [plainColumns_lookup]
  unfold boundaryColumn
  split
  · simp [actual_plain_column s w k h xs (s-1-i) hl hn (hc _ (by omega))]
  · split
    · simp [actual_plain_column s w k h xs 0 hl hn (hc 0 (by omega))]
    · rfl


theorem actual_view_ext (s : Nat) (hs : 4≤s) (a b : State)
    (hA : Owner s a) (hB : Owner s b) (hsize : a.pos.size=b.pos.size)
    (hD : (dataProjection s a).pos=(dataProjection s b).pos)
    (hF : fixedView s a=fixedView s b) : a=b := by
  have hr : (fixedView s a).red=(fixedView s b).red := congrArg State.red hF
  have ht : (fixedView s a).turn=(fixedView s b).turn := congrArg State.turn hF
  refine state_ext ?_ (by exact hr) (by exact ht)
  apply Array.ext hsize
  intro i hi hj
  by_cases hf : ∃ j, j<4 ∧ i=requiredIndex s j
  · obtain ⟨j,hj',rfl⟩:=hf
    have he := congrArg (fun x : State=>x.pos.getD j none) hF
    change (fixedView s a).pos.getD j none=(fixedView s b).pos.getD j none at he
    rw [fixedView_lookup s a j hj',fixedView_lookup s b j hj'] at he
    simpa [Array.getD,hi,hj] using he
  · have hlocal : ∀ st : State, Owner s st → ∀ p, st.pos.getD i none=some p→packedTape s (packPoint p) := by
      intro st hO p hp
      rcases hO i p hp with h|⟨j,hj,hp',he⟩
      · exact h
      · exact False.elim (hf ⟨j,hj,he⟩)
    have he:=congrArg (fun a : Array (Option Nat)=>a.getD i none) hD
    change (dataProjection s a).pos.getD i none=(dataProjection s b).pos.getD i none at he
    rw [data_projection_lookup,data_projection_lookup] at he
    cases ha : a.pos.getD i none with
    | none =>
      cases hb : b.pos.getD i none with
      | none => simpa [Array.getD,hi,hj] using ha.trans hb.symm
      | some q =>
        have hq:=hlocal b hB q hb
        simp [ha,hb,projectedPos,hq] at he
    | some p =>
      have hp:=hlocal a hA p ha
      cases hb : b.pos.getD i none with
      | none => simp [ha,hb,projectedPos,hp] at he
      | some q =>
        have hq:=hlocal b hB q hb
        simp [ha,hb,projectedPos,hp,hq] at he
        have heq:=data_decode_injective s p q hs hp hq he
        simpa [Array.getD,hi,hj] using ha.trans ((congrArg some heq).trans hb.symm)

end Bobbies
