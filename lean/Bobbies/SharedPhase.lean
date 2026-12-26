import Bobbies.FocusMotion

namespace Bobbies
@[local simp] theorem xorBit (x y i : Nat) : (x.xor y).testBit i = (x.testBit i ^^ y.testBit i) := Nat.testBit_xor x y i

-- Remove the global red inversion from the direction of an individual
-- straight gate. The only remaining write to this bit is departure from
-- that very gate, regardless of other rooms' switches.
def relativeGate (s : State) (g : Nat) : Bool :=
  s.turn.testBit g ^^ s.red

theorem relativeGate_micro (b : Board) (s t : State) (i : Nat) (d : Dir)
    (e : Option Dir) (g : Nat) (hg : g<b.gates.length)
    (hm : micro b s i d=some (t,e)) :
    relativeGate t g =
      (relativeGate s g ^^ (s.pos.getD i none).any (fun p => b.gates.idxOf p=g)) := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at hm
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at hm
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at hm
      split at hm
      · simp at hm
      · split at hm
        · simp only [Option.some.injEq,Prod.mk.injEq] at hm
          rw [←hm.1]
          simp only [relativeGate,hp,Option.any_some]
          by_cases hidx : b.gates.idxOf p<b.gates.length
          · simp only [hidx,if_true,xorBit,Nat.testBit_xor,Nat.testBit_two_pow,State.turn,State.red]
            cases hred : s.red <;> cases hbit : s.turn.testBit g <;> by_cases h : b.gates.idxOf p=g <;> simp_all [Nat.testBit_xor,Nat.testBit_two_pow]
          · have hn : b.gates.idxOf p≠g := by omega
            simp [relativeGate,hidx,hn]
        · simp only [Option.some.injEq,Prod.mk.injEq] at hm
          rw [←hm.1]
          simp only [relativeGate,hp,Option.any_some]
          by_cases hidx : b.gates.idxOf p<b.gates.length
          · by_cases hr : b.tile s q='R'
            · simp [hidx,hr,Nat.testBit_two_pow,hg]
              cases hred : s.red <;> cases hbit : s.turn.testBit g <;> by_cases h : b.gates.idxOf p=g <;> simp_all [Nat.testBit_xor,Nat.testBit_two_pow]
            · simp [hidx,hr,Nat.testBit_two_pow]
              cases hred : s.red <;> cases hbit : s.turn.testBit g <;> by_cases h : b.gates.idxOf p=g <;> simp_all [Nat.testBit_xor,Nat.testBit_two_pow]
          · have hn : b.gates.idxOf p≠g := by omega
            by_cases hr : b.tile s q='R'
            · simp [hidx,hn,hr,hg]
              all_goals cases hred : s.red <;> cases hbit : s.turn.testBit g <;> simp_all [Nat.testBit_xor]
            · simp [hidx,hn,hr]

-- A closed component can never touch another component's gates.
def ClosedRegion (b : Board) (R : Nat → Prop) : Prop :=
  ∀ s p q d, R p → b.neighbor p d=some q → b.tile s q≠'#' →
    b.tile s q≠'.' → R q

def Located (R : Nat → Prop) (s : State) (i : Nat) : Prop :=
  ∀ p, s.pos.getD i none = some p → R p

theorem micro_located (b : Board) (R : Nat → Prop) (hR : ClosedRegion b R)
    {s t : State} {i : Nat} {d : Dir} {e : Option Dir}
    (hs : Located R s i) (hm : micro b s i d=some (t,e)) :
    Located R t i := by
  let rel := fun p q => R p → R q
  have ht := micro_transport (b:=b) (R:=rel) (fun p h => h)
    (fun st p q d h h1 h2 hp => hR st p q d hp h h1 h2) hm
  intro q hq
  obtain ⟨p,hp,hr⟩:=ht i q (getD_some hq)
  have hh : s.pos.getD i none = some p := by simpa [Array.getD_getElem?,hp]
  exact hr (hs p hh)

theorem relativeGate_phase (b : Board) (R : Nat → Prop) (hR : ClosedRegion b R)
    (g : Nat) (hg : g<b.gates.length) (outside : ∀ p, R p → b.gates.idxOf p≠g)
    (i k : Nat) (seen : List Mark) (s t : State) (d : Dir)
    (hs : Located R s i) (h : phase b i k seen s d=some t) :
    relativeGate t g=relativeGate s g := by
  induction k generalizing seen s t d with
  | zero => simp [phase] at h
  | succ k ih =>
    simp only [phase] at h
    split at h
    · simp at h
    · cases hm : micro b s i d with
      | none => simp [hm] at h; subst t; rfl
      | some pair =>
        obtain ⟨u,e⟩:=pair
        have he := relativeGate_micro b s u i d e g hg hm
        have hz : (s.pos.getD i none).any (fun p => b.gates.idxOf p=g)=false := by
          cases hp : s.pos.getD i none with
          | none => rfl
          | some p => simp [outside p (hs p hp)]
        rw [hz] at he
        simp only [Bool.xor_false] at he
        cases e with
        | none => simp [hm] at h; subst t; exact he
        | some e =>
          simp only [hm] at h
          split at h
          · simp at h; subst t; exact he
          · exact (ih _ _ _ _ (micro_located b R hR hs hm) h).trans he

theorem phase_preserves_region (b : Board) (R : Nat → Prop) (hR : ClosedRegion b R)
    (i fuel : Nat) (seen : List Mark) (s t : State) (d : Dir)
    (h : phase b i fuel seen s d=some t) (j : Nat) (hs : Located R s j) :
    Located R t j := by
  let rel := fun p q => R p → R q
  have ht:=phase_transport (b:=b) (R:=rel) (fun p h => h)
    (fun hp hq h => hq (hp h))
    (fun st p q d h h1 h2 hp => hR st p q d hp h h1 h2) h
  intro q hq
  obtain ⟨p,hp,hr⟩:=ht j q (getD_some hq)
  have hh : s.pos.getD j none=some p := by simp [Array.getD_getElem?,hp]
  exact hr (hs p hh)

theorem relativeGate_serial (b : Board) (R : Nat → Prop) (hR : ClosedRegion b R)
    (g : Nat) (hg : g<b.gates.length) (outside : ∀ p, R p → b.gates.idxOf p≠g)
    (is : List Nat) (k : Nat) (s t : State) (d : Dir)
    (hs : ∀ i∈is, Located R s i) (h : serial b d k is s=some t) :
    relativeGate t g=relativeGate s g := by
  induction is generalizing s t with
  | nil => simp [serial] at h; subst t; rfl
  | cons i is ih =>
    simp only [serial] at h
    split at h
    · simp at h; subst t; rfl
    · split at h
      · exact ih _ _ (fun j hj => hs j (by simp [hj])) h
      · cases hm : phase b i k [] s d with
        | none => simp [hm] at h
        | some u =>
          simp [hm] at h
          have he:=relativeGate_phase b R hR g hg outside i k [] s u d (hs i (by simp)) hm
          exact (ih _ _ (fun j hj=>phase_preserves_region b R hR i k [] s u d hm j
            (hs j (by simp [hj]))) h).trans he

theorem gateVector_ext (b : Board) (s t : State)
    (hs : s.turn<2^b.gates.length) (ht : t.turn<2^b.gates.length)
    (hr : s.red=t.red)
    (hg : ∀ g, g<b.gates.length → relativeGate s g=relativeGate t g) :
    s.turn=t.turn := by
  apply Nat.eq_of_testBit_eq
  intro g
  by_cases h : g<b.gates.length
  · have he:=hg g h
    unfold relativeGate at he
    rw [hr] at he
    cases hred : t.red <;> simp_all
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega)))]

-- At a loop-detection checkpoint only the moving component's relative
-- gate bits need to be compared; all other relative bits stay constant
-- during the component's phase. The original global mark is equivalent,
-- not replaced by a weaker detector.
theorem localMark_exact (b : Board) (s t : State) (i : Nat) (d e : Dir)
    (G : Nat → Prop) (hs : s.turn<2^b.gates.length) (ht : t.turn<2^b.gates.length)
    (hout : ∀ g, g<b.gates.length → ¬G g → relativeGate s g=relativeGate t g) :
    mark s i d=mark t i e ↔
      s.pos.getD i none=t.pos.getD i none ∧ d=e ∧ s.red=t.red ∧
      (∀ g, g<b.gates.length → G g → relativeGate s g=relativeGate t g) := by
  constructor
  · intro h
    simp only [mark,Prod.mk.injEq] at h
    obtain ⟨hp,hd,hr,hturn⟩:=h
    exact ⟨hp,hd,hr,fun g _ _ => by simp [relativeGate,hturn,hr]⟩
  · rintro ⟨hp,hd,hr,hl⟩
    have he : s.turn=t.turn := gateVector_ext b s t hs ht hr (fun g hg => by
      by_cases h : G g
      · exact hl g hg h
      · exact hout g hg h)
    simp [mark,hp,hd,hr,he]

theorem serial_split (b : Board) (d : Dir) (fuel : Nat)
    (a c : List Nat) (s : State) :
    serial b d fuel (a++c) s = (serial b d fuel a s).bind (serial b d fuel c) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append,serial]
    split
    · rename_i hl
      cases c <;> simp [serial,hl]
    · split
      · exact ih _
      · cases h : phase b i fuel [] s d <;> simp [h,ih]

theorem micro_turn_bound (b : Board) (s t : State) (i : Nat) (d : Dir)
    (e : Option Dir) (hs : s.turn<2^b.gates.length)
    (hm : micro b s i d=some (t,e)) : t.turn<2^b.gates.length := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at hm
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at hm
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at hm
      split at hm
      · simp at hm
      · have hb : (if b.gates.idxOf p<b.gates.length then
            s.turn.xor (2^b.gates.idxOf p) else s.turn)<2^b.gates.length := by
          split
          · rename_i hl
            exact Nat.xor_lt_two_pow hs (Nat.pow_lt_pow_of_lt (by omega) hl)
          · exact hs
        have hmask : 2^b.gates.length-1<2^b.gates.length := by
          have := Nat.two_pow_pos b.gates.length
          omega
        split at hm
        · simp only [Option.some.injEq,Prod.mk.injEq] at hm
          rw [←hm.1]
          exact hb
        · simp only [Option.some.injEq,Prod.mk.injEq] at hm
          rw [←hm.1]
          dsimp only
          split
          · exact Nat.xor_lt_two_pow hb hmask
          · exact hb

theorem phase_turn_bound (b : Board) (s t : State) (i k : Nat)
    (seen : List Mark) (d : Dir) (hs : s.turn<2^b.gates.length)
    (hm : phase b i k seen s d=some t) : t.turn<2^b.gates.length := by
  induction k generalizing seen s t d with
  | zero => simp [phase] at hm
  | succ k ih =>
    simp only [phase] at hm
    split at hm
    · simp at hm
    · cases he : micro b s i d with
      | none => simp [he] at hm; subst t; exact hs
      | some pair =>
        obtain ⟨u,e⟩:=pair
        have hu := micro_turn_bound b s u i d e hs he
        cases e with
        | none => simp [he] at hm; subst t; exact hu
        | some e =>
          simp only [he] at hm
          split at hm
          · simp at hm; subst t; exact hu
          · exact ih _ _ _ _ hu hm

-- A control room without switches or gates is independent of all global
-- flag values, including flags written before it in the same serial scan.
def StaticRegion (b : Board) (R : Nat→Prop) : Prop :=
  ∀ p, R p →
    b.gates.length≤b.gates.idxOf p ∧
    (∀ a c : State, b.tile a p=b.tile c p) ∧
    ∀ q d, b.neighbor p d=some q →
      (∀ a c : State, b.tile a q=b.tile c q) ∧
      ∀ a : State, b.tile a q≠'R'

def withFlags (s : State) (r : Bool) (g : Nat) : State := {s with red:=r,turn:=g}

theorem static_micro (b : Board) (R : Nat→Prop) (hR : StaticRegion b R)
    (s : State) (i : Nat) (d : Dir) (r : Bool) (g : Nat) (hs : Located R s i) :
    micro b (withFlags s r g) i d =
      (micro b s i d).map (fun (t,e) => (withFlags t r g,e)) := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,withFlags,hp]
  | some p =>
    obtain ⟨hg,ht,hn⟩:=hR p (hs p hp)
    cases hq : b.neighbor p d with
    | none => simp [micro,withFlags,hp,hq]
    | some q =>
      obtain ⟨htq,hr⟩:=hn q d hq
      have ht' := ht (withFlags s r g) s
      have htq' := htq (withFlags s r g) s
      unfold micro
      simp only [withFlags, hp, hq, Option.bind_eq_bind,Option.some_bind] at ht' htq' ⊢
      rw [ht',htq']
      split
      · rfl
      · split
        · simp [withFlags,show ¬b.gates.idxOf p<b.gates.length by omega]
        · simp [withFlags,show ¬b.gates.idxOf p<b.gates.length by omega,hr s]

theorem static_micro_flags (b : Board) (R : Nat→Prop) (hR : StaticRegion b R)
    (s t : State) (i : Nat) (d : Dir) (e : Option Dir) (hs : Located R s i)
    (hm : micro b s i d=some (t,e)) : t.red=s.red ∧ t.turn=s.turn := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at hm
  | some p =>
    obtain ⟨hg,ht,hn⟩:=hR p (hs p hp)
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at hm
    | some q =>
      obtain ⟨htq,hr⟩:=hn q d hq
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at hm
      split at hm
      · simp at hm
      · split at hm <;> simp only [Option.some.injEq,Prod.mk.injEq] at hm
        all_goals rw [←hm.1]; simp [show ¬b.gates.idxOf p<b.gates.length by omega,hr s]

-- Mark comparison sees exactly position and direction on a static room's
-- entire phase, since neither red nor the gate vector can change there.
def flagMark (m : Mark) (r : Bool) (g : Nat) : Mark := (m.1,m.2.1,r,g)

local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

theorem static_seen (s : State) (i : Nat) (d : Dir) (seen : List Mark)
    (r : Bool) (g : Nat) (h : ∀ m∈seen, m.2.2=(s.red,s.turn)) :
    (seen.map (fun m => flagMark m r g)).contains (mark (withFlags s r g) i d)
      = seen.contains (mark s i d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨m,hm,he⟩
    have hf:=h m hm
    have hh : flagMark m r g=flagMark (mark s i d) r g := he
    rcases m with ⟨p,e,red,turn⟩
    simp [flagMark,mark] at hh
    simp at hf
    obtain ⟨rfl,rfl⟩:=hh
    obtain ⟨rfl,rfl⟩:=hf
    simpa [mark,Array.getD_getElem?] using hm
  · intro hm
    exact ⟨mark s i d,hm,rfl⟩

theorem static_phase (b : Board) (R : Nat→Prop) (hC : ClosedRegion b R)
    (hR : StaticRegion b R) (s : State) (i k : Nat) (d : Dir)
    (seen : List Mark) (r : Bool) (g : Nat) (hs : Located R s i)
    (hm : ∀ m∈seen, m.2.2=(s.red,s.turn)) :
    phase b i k (seen.map (fun m => flagMark m r g)) (withFlags s r g) d =
      (phase b i k seen s d).map (fun t=>withFlags t r g) := by
  induction k generalizing s seen d with
  | zero => rfl
  | succ k ih =>
    simp only [phase,static_seen _ _ _ _ _ _ hm]
    split
    · rfl
    · rw [static_micro b R hR s i d r g hs]
      cases he : micro b s i d with
      | none => rfl
      | some pair =>
        obtain ⟨u,e⟩:=pair
        cases e with
        | none => rfl
        | some e =>
          have hf:=static_micro_flags b R hR s u i d _ hs he
          have hu:=micro_located b R hC hs he
          change (if lost b (withFlags u r g) then some (withFlags u r g) else
            phase b i k (mark (withFlags s r g) i d :: List.map (fun m => flagMark m r g) seen)
              (withFlags u r g) e) =
            (if lost b u then some u else phase b i k (mark s i d::seen) u e).map (fun t => withFlags t r g)
          have hl : lost b (withFlags u r g)=lost b u := rfl
          rw [hl]
          split
          · rfl
          · apply ih u e (mark s i d::seen) hu
            intro m h
            rcases List.mem_cons.mp h with rfl|h
            · simp [mark,hf]
            · rw [hf.1,hf.2]
              exact hm m h

theorem static_tile (b : Board) (hg : b.gates=[])
    (hr : b.grid.all (fun c=>c != 'R' && c != 'r') = true)
    (p : Nat) (s : State) :
    b.tile s p = (if b.grid.getD p '#'='@' then ' ' else b.grid.getD p '#') := by
  have hc : b.grid.getD p '#'≠'R' ∧ b.grid.getD p '#'≠'r' := by
    by_cases hp : p<b.grid.size
    · have h := Array.all_eq_true.mp hr p hp
      simp_all [Array.getD,beq_iff_eq]
    · simp [Array.getD,hp]
  have hc' : b.grid[p]?.getD '#' ≠ 'R' ∧ b.grid[p]?.getD '#' ≠ 'r' := by simpa using hc
  simp [Board.tile,hg,hc.1,hc.2,hc'.1,hc'.2]

theorem static_all (b : Board) (hg : b.gates=[])
    (hr : b.grid.all (fun c=>c != 'R' && c != 'r')=true) :
    StaticRegion b (fun _=>True) := by
  intro p _
  refine ⟨by simp [hg], ?_, ?_⟩
  · intro a c
    rw [static_tile b hg hr p a,static_tile b hg hr p c]
  · intro q d _
    refine ⟨?_,?_⟩
    · intro a c
      rw [static_tile b hg hr q a,static_tile b hg hr q c]
    · intro a
      rw [static_tile b hg hr q a]
      by_cases hq : q<b.grid.size
      · have h := Array.all_eq_true.mp hr q hq
        simp_all [Array.getD,beq_iff_eq]
        split <;> simp_all
      · simp [Array.getD,hq]

theorem controller5_static : StaticRegion (Board.ofRows controller5.rows) (fun _=>True) :=
  static_all _ (by native_decide) (by native_decide)
theorem checker_static : StaticRegion checkerBoard (fun _=>True) :=
  static_all _ (by native_decide) (by native_decide)

theorem controller5_actual_flags (p k : Nat) (d : Dir) (r : Bool) (g : Nat) :
    phase (Board.ofRows controller5.rows) 0 k [] ⟨#[some p],r,g⟩ d =
      (phase (Board.ofRows controller5.rows) 0 k [] ⟨#[some p],false,0⟩ d).map
      (fun t=>withFlags t r g) := by
  exact static_phase _ _ (fun _ _ _ _ _ _ _ _=>trivial)
    controller5_static ⟨#[some p],false,0⟩ 0 k d [] r g (by intro p hp; trivial) (by simp)
theorem checker_actual_flags (p k : Nat) (d : Dir) (r : Bool) (g : Nat) :
    phase checkerBoard 0 k [] ⟨#[some p],r,g⟩ d =
      (phase checkerBoard 0 k [] ⟨#[some p],false,0⟩ d).map
      (fun t=>withFlags t r g) := by
  exact static_phase _ _ (fun _ _ _ _ _ _ _ _=>trivial)
    checker_static ⟨#[some p],false,0⟩ 0 k d [] r g (by intro p hp; trivial) (by simp)

-- The physical pair sees independently chosen flag values: the first
-- may execute after all data/guard writes, the second after the first.
-- The pair's transition graph is unchanged for every such choice.
def pairDecode (a b : Option State) : PairResult :=
  match a,b with
  | some a,some b =>
    match a.pos.getD 0 none,b.pos.getD 0 none with
    | some p,some q =>
      if q=7 then .moved (p,false)
      else if q=13 then .moved (p,true) else .dead
    | _,_ => .dead
  | _,_ => .rollback

def pairStepFlags (s : GateNode) (d : Dir) (r₁ r₂ : Bool) (g₁ g₂ : Nat) : PairResult :=
  let b:=Board.ofRows controller5.rows
  pairDecode (phase b 0 (b.grid.size*8*2^b.gates.length+1) [] ⟨#[some s.1],r₁,g₁⟩ d)
    (phase checkerBoard 0 (checkerBoard.grid.size*8*2^checkerBoard.gates.length+1) []
      ⟨#[some (if s.2 then 13 else 7)],r₂,g₂⟩ d)

theorem pairDecode_flags (a b : Option State) (r₁ r₂ : Bool) (g₁ g₂ : Nat) :
    pairDecode (a.map (fun t=>withFlags t r₁ g₁)) (b.map (fun t=>withFlags t r₂ g₂))
      = pairDecode a b := by cases a <;> cases b <;> rfl

theorem pairStep_decode (c : ControlCase) (s : GateNode) (d : Dir) :
    pairDecode (localMove (Board.ofRows c.rows) s.1 d)
      (localMove checkerBoard (if s.2 then 13 else 7) d)=pairStep c s d := by rfl

theorem actual_pair_shared_flags (s : GateNode) (d : Dir) (r₁ r₂ : Bool) (g₁ g₂ : Nat) :
    pairStepFlags s d r₁ r₂ g₁ g₂=pairStep controller5 s d := by
  unfold pairStepFlags
  dsimp only
  rw [controller5_actual_flags,checker_actual_flags,pairDecode_flags]
  exact pairStep_decode controller5 s d

theorem wrong_pair_direction_shared_flags (s : GateNode) (hs : s∈stopNodes controller5)
    (d : Dir) (hd : gateNext controller5 s d=none) (r₁ r₂ : Bool) (g₁ g₂ : Nat) :
    pairStepFlags s d r₁ r₂ g₁ g₂=.dead ∨ pairStepFlags s d r₁ r₂ g₁ g₂=.rollback := by
  rw [actual_pair_shared_flags]
  have ha:=pair_audit_step pair_audited.2.2.2.2.2.1 hs d
  simpa only [hd] using ha

end Bobbies
