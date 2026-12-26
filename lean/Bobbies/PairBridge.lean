import Bobbies.Controller
import Bobbies.Direction

namespace Bobbies

abbrev GateNode := Nat × Bool

inductive PairResult where
  | rollback
  | dead
  | moved (q : GateNode)
  deriving DecidableEq, BEq

-- Local geometric transitions of the two compulsory single-rabbit rooms.
-- A belt loop in either room rolls back the entire direction; a dead rabbit
-- can never subsequently occupy the compulsory goal.
def pairStep (c : ControlCase) (s : GateNode) (d : Dir) : PairResult :=
  match localMove (Board.ofRows c.rows) s.1 d,
        localMove checkerBoard (if s.2 then 13 else 7) d with
  | some a,some b =>
    match a.pos.getD 0 none,b.pos.getD 0 none with
    | some p,some q =>
      if q=7 then .moved (p,false)
      else if q=13 then .moved (p,true) else .dead
    | _,_ => .dead
  | _,_ => .rollback

def phaseOf (c : ControlCase) (p : Nat) : Bool :=
  ((c.stops.find? (fun x => x.1==p)).map (fun x => x.2.1)).getD true

def gateNext (c : ControlCase) (s : GateNode) (d : Dir) : Option GateNode :=
  ((nextStops c s.1).getD (dirs.idxOf d) none).map (fun p => (p,phaseOf c p))

def stopNodes (c : ControlCase) : List GateNode :=
  c.stops.map (fun x => (x.1,x.2.1))

def pairAudit (c : ControlCase) : Bool :=
  (stopNodes c).all (fun s => dirs.all (fun d =>
    match gateNext c s d with
    | none => decide (pairStep c s d = .dead) || decide (pairStep c s d = .rollback)
    | some q => decide (pairStep c s d = .moved q) &&
        (stopNodes c).contains q ||
        decide (pairStep c s d = .moved q) && q.2 && (Board.ofRows c.rows).goals.contains q.1))

theorem pair_audited :
    pairAudit controller0 = true ∧ pairAudit controller1 = true ∧
    pairAudit controller2 = true ∧ pairAudit controller3 = true ∧
    pairAudit controller4 = true ∧ pairAudit controller5 = true ∧
    pairAudit controller6 = true := by native_decide

theorem pair_audit_step {c : ControlCase} (ha : pairAudit c=true)
    (hs : s∈stopNodes c) (d : Dir) :
    match gateNext c s d with
    | none => pairStep c s d = .dead ∨ pairStep c s d = .rollback
    | some q => pairStep c s d = .moved q ∧
        (q ∈ stopNodes c ∨ q.2=true ∧ q.1∈(Board.ofRows c.rows).goals) := by
  have hd : d∈dirs := by cases d <;> simp [dirs]
  have ht:=List.all_eq_true.mp (List.all_eq_true.mp ha s hs) d hd
  cases he : gateNext c s d with
  | none => simp_all
  | some q =>
    simp only [he,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,Array.contains_iff_mem] at ht
    exact ht.elim (fun h => ⟨h.1,Or.inl h.2⟩)
      (fun h => ⟨h.1.1,Or.inr ⟨h.1.2,h.2⟩⟩)

-- Surviving the physical pair along an arbitrary direction word. Rollbacks
-- caused by either room or any other room are permitted; death has no constructor. The controller goal
-- is a stopping condition, as in the original all-goals game.
inductive PairPath (c : ControlCase) : GateNode → List Dir → GateNode → Prop
  | nil : PairPath c s [] s
  | rollback : s∈stopNodes c →
      PairPath c s ds q → PairPath c s (d::ds) q
  | moved : s∈stopNodes c → pairStep c s d=.moved t →
      PairPath c t ds q → PairPath c s (d::ds) q

inductive GraphPath (c : ControlCase) : GateNode → List Dir → GateNode → Prop
  | nil : GraphPath c s [] s
  | moved : s∈stopNodes c → gateNext c s d=some t → GraphPath c t ds q → GraphPath c s (d::ds) q

/-- The graph language is extracted from actual geometric moves, not from
desired macro words. Any extra direction in a surviving pair path has
rolled back. -/
theorem pair_path_sound (ha : pairAudit c=true) (h : PairPath c s w q) :
    ∃ ws, ws.Sublist w ∧ GraphPath c s ws q := by
  induction h with
  | nil => exact ⟨[],List.Sublist.refl _,.nil⟩
  | rollback hs hp ih =>
    obtain ⟨ws,hw,hg⟩:=ih
    exact ⟨ws,.cons _ hw,hg⟩
  | @moved s d t ds q hs ht hp ih =>
    obtain ⟨ws,hw,hg⟩:=ih
    have hc:=pair_audit_step ha hs d
    cases he : gateNext c s d with
    | none =>
      simp [he,ht] at hc
    | some u =>
      simp only [he,ht,PairResult.moved.injEq] at hc
      have hu:=hc.1
      subst u
      exact ⟨d::ws,.cons₂ d hw,.moved hs he hg⟩

-- The packed A family uses controller5. Its five decision stops, initial
-- position (which is also revisited internally), and goal split the graph into eleven first-return corridors.
def cut (s : GateNode) : Bool :=
    [981,996,1006,799,812,1148].contains s.1

def uniqueAudit : Bool :=
    (stopNodes controller5).all (fun s =>
      cut s || dirs.all (fun d => dirs.all (fun e =>
        (gateNext controller5 s d).isNone ||
        (gateNext controller5 s e).isNone || decide (d=e))))

theorem internal_unique : uniqueAudit=true := by native_decide

theorem internal_distinct (hs : s∈stopNodes controller5) (hcut : cut s=false)
    (hd : gateNext controller5 s d=some t) (he : gateNext controller5 s e=some u) :
    d=e := by
  have h:=List.all_eq_true.mp internal_unique s hs
  simp only [hcut,Bool.false_or] at h
  have hd' : d∈dirs := by cases d <;> simp [dirs]
  have he' : e∈dirs := by cases e <;> simp [dirs]
  have h':=List.all_eq_true.mp (List.all_eq_true.mp h d hd') e he'
  simpa [hd,he] using h'

inductive Until : GateNode → List Dir → GateNode → Prop
  | stop : cut s=true → Until s [] s
  | step : cut s=false → s∈stopNodes controller5 →
      gateNext controller5 s d=some t →
      Until t ds q → Until s (d::ds) q

theorem until_unique (h1 : Until s w q) (h2 : Until s v r) : w=v ∧ q=r := by
  induction h1 generalizing v r with
  | stop h =>
    cases h2 with
    | stop => exact ⟨rfl,rfl⟩
    | step h' => simp [h] at h'
  | @step s d t ds q hcut hs hd ht ih =>
    cases h2 with
    | stop h => simp [h] at hcut
    | @step _ e u es r hcut' hs' he ht' =>
      have hde:=internal_distinct hs hcut hd he
      subst e
      rw [hd] at he
      simp only [Option.some.injEq] at he
      subst u
      obtain ⟨hv,hr⟩:=ih ht'
      exact ⟨congrArg (List.cons d) hv,hr⟩

def untilCheck (s : GateNode) : List Dir → GateNode → Bool
  | [],q => cut s && s==q
  | d::ds,q => !cut s && (stopNodes controller5).contains s &&
      ((gateNext controller5 s d).any (fun t => untilCheck t ds q))

theorem until_check_sound (h : untilCheck s w q = true) : Until s w q := by
  induction w generalizing s with
  | nil =>
    simp [untilCheck] at h
    obtain ⟨hc,rfl⟩:=h
    exact .stop hc
  | cons d ds ih =>
    simp only [untilCheck,Bool.and_eq_true,Bool.not_eq_true,List.contains_iff_mem] at h
    obtain ⟨⟨hc,hs⟩,ht⟩:=h
    cases he : gateNext controller5 s d with
    | none => simp [he] at ht
    | some t =>
      exact .step (by simpa using hc) hs he (ih (by simpa [he] using ht))

def atStop (p : Nat) : GateNode := (p,phaseOf controller5 p)
def firstCheck (p : Nat) (w : List Dir) (q : Nat) : Bool :=
  match w with
  | [] => false
  | d::ds => (p==1316 || cut (atStop p)) &&
      ((gateNext controller5 (atStop p) d).any (fun t => untilCheck t ds (atStop q)))

theorem first_checked :
    firstCheck 1316 initWord 981 = true ∧
    firstCheck 981 carryR 981 = true ∧ firstCheck 981 carryD 996 = true ∧
    firstCheck 996 scanR 1006 = true ∧ firstCheck 996 scanD 1148 = true ∧
    firstCheck 1006 cmpD 996 = true ∧ firstCheck 1006 cmpR 799 = true ∧
    firstCheck 799 chooseD 981 = true ∧ firstCheck 799 chooseR 812 = true ∧
    firstCheck 812 skipD 981 = true ∧ firstCheck 812 skipR 981 = true := by native_decide

theorem first_unique (h : firstCheck p (d::ds) q=true)
    (he : gateNext controller5 (atStop p) d=some t)
    (ht : Until t ws r) : ws=ds ∧ r=atStop q := by
  have hc : untilCheck t ds (atStop q)=true := by
    simp only [firstCheck,Bool.and_eq_true] at h
    simpa [he] using h.2
  exact until_unique ht (until_check_sound hc)

/-- Every actual controller path ending at a decision/goal stop has a
first return to the set of decision/goal stops. -/
theorem split_at_cut (h : GraphPath controller5 s w q) (hq : cut q=true) :
    ∃ u v t, w=u++v ∧ Until s u t ∧ GraphPath controller5 t v q := by
  induction h with
  | nil => exact ⟨[],[],_,rfl,.stop hq,.nil⟩
  | @moved s d t ds q hs he hp ih =>
    cases hc : cut s with
    | true => exact ⟨[],d::ds,s,rfl,.stop hc,.moved hs he hp⟩
    | false =>
      obtain ⟨u,v,r,hv,hu,hr⟩:=ih hq
      exact ⟨d::u,v,r,congrArg (List.cons d) hv,.step hc hs he hu,hr⟩

theorem graph_first_return {p q r d ds w}
    (hword : firstCheck p (d::ds) q=true)
    (hp : GraphPath controller5 (atStop p) (d::w) r)
    (hr : cut r=true) :
    ∃ tail, w=ds++tail ∧ GraphPath controller5 (atStop q) tail r := by
  cases hp with
  | moved hs he hp' =>
    obtain ⟨u,v,t,hw,hu,hv⟩:=split_at_cut hp' hr
    obtain ⟨hu',ht'⟩:=first_unique hword he hu
    exact ⟨v,by simpa [hu'] using hw,ht' ▸ hv⟩

end Bobbies
