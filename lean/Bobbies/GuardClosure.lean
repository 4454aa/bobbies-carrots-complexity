import Bobbies.SharedPhase

namespace Bobbies
local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

-- A correct choice restores the guard's relative gate directions as well
-- as its stopping cell. These are the missing reusable invariants at
-- subsequent comparisons.
def guardReset (b : Board) (bit : Bool) (word : String) : Bool :=
  match guardRun b (guardState b bit) (letters word) with
  | none => false
  | some t =>
    (t.pos.getD 0 none).isSome &&
    (List.range b.gates.length).all (fun g => relativeGate t g == false)

theorem ordinary_guard_normalized :
    guardReset (Board.ofRows ordinaryGuard) false "DDLR"=true ∧
    guardReset (Board.ofRows ordinaryGuard) true "RRLL"=true := by native_decide

theorem sentinel_guard_normalized :
    guardReset (Board.ofRows sentinelGuard) false "DDLR"=true ∧
    guardReset (Board.ofRows sentinelGuard) true "RRLRLL"=true := by native_decide

-- Inject all external red writes between two turns. This is the true
-- broadcast action on the local door orientations, not an independent
-- assignment of the red bit alone.
def applyRed (b : Board) (st : State) (r : Bool) : State :=
  if r=st.red then st
  else {st with red:=r,turn:=st.turn.xor (2^b.gates.length-1)}

theorem applyRed_relative (b : Board) (st : State) (r : Bool) (g : Nat) (hg : g<b.gates.length) :
    relativeGate (applyRed b st r) g=relativeGate st g := by
  unfold applyRed
  split
  · rfl
  · rename_i h
    have hx : (st.turn.xor (2^b.gates.length-1)).testBit g =
        (st.turn.testBit g ^^ (2^b.gates.length-1).testBit g) :=
      Nat.testBit_xor .. 
    simp only [relativeGate,hx,Nat.testBit_two_pow_sub_one,hg,decide_true]
    cases hs : st.red <;> cases r <;> simp_all

def guardInputs (b : Board) : State → List (Dir×Bool) → Option State
  | st,[] => some st
  | st,(d,r)::ds => do
    let t ← phase b 0 (b.grid.size*8*2^b.gates.length+1) [] (applyRed b st r) d
    guardInputs b t ds

def guardDead (b : Board) (bit : Bool) (ins : List (Dir×Bool)) : Bool :=
  (guardInputs b (guardState b bit) ins).any (fun t=>t.pos.getD 0 none=none)

theorem wrong_guard_stable_red :
    guardDead (Board.ofRows ordinaryGuard) false [(.right,false),(.right,false)]=true ∧
    guardDead (Board.ofRows ordinaryGuard) true [(.down,true),(.down,true)]=true ∧
    guardDead (Board.ofRows sentinelGuard) false [(.right,false),(.right,false)]=true ∧
    guardDead (Board.ofRows sentinelGuard) true [(.down,true),(.down,true)]=true := by native_decide

-- The two repeated wrong directions are not intrinsically fatal if an
-- external red trigger occurs between them. This explains exactly why
-- clearing the data-side red-write proof cannot be skipped.
theorem wrong_guard_red_flip_counterexample :
    guardDead (Board.ofRows ordinaryGuard) false [(.right,false),(.right,true)]=false ∧
    guardDead (Board.ofRows ordinaryGuard) true [(.down,true),(.down,false)]=false ∧
    guardDead (Board.ofRows sentinelGuard) false [(.right,false),(.right,true)]=false ∧
    guardDead (Board.ofRows sentinelGuard) true [(.down,true),(.down,false)]=false := by native_decide

theorem down_even_char (s x : Nat) (hs : 4≤s) (hx : 2≤x∧x≤2*s)
    (he : x%2=0) :
    tapeChar s x 4=if x=2 then '^' else '#' := by
  simp [tapeChar,show x≠2*s+1 by omega,show x≠2*s+2 by omega,show x≠1 by omega]

theorem down_even_tile (s x : Nat) (hs : 4≤s) (hx : 2≤x∧x≤2*s)
    (he : x%2=0) (st : State) :
    (tapeBoard s).tile st (dataCell s x 4)=if x=2 then '^' else '#' := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hg : (tapeBoard s).gates=[] := rfl
  unfold Board.tile
  rw [data_cell_grid _ _ _ hw (by decide),hg,down_even_char s x hs hx he]
  split <;> simp

-- At an even-slot comparison stop a downward direction either probes a wall
-- or enters the upward return belt immediately underneath slot 1.
theorem even_down_one (s x : Nat) (hs : 4≤s) (hx : 2≤x∧x≤2*s)
    (he : x%2=0) (bit : Bool) (extra : Array (Option Nat))
    (hE : interiorExterior s extra) (hN : some (dataCell s x 3)∉extra) :
    phase (tapeBoard s) 0 2 [] (augment (oneData s x 3 bit) extra) .down =
      some (augment (oneData s x 3 bit) extra) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hd : (tapeBoard s).neighbor (dataCell s x 3) .down=some (dataCell s x 4) := by
    simp [data_neighbor s x 3 hw (by decide) .down]
  have hu : (tapeBoard s).neighbor (dataCell s x 4) .up=some (dataCell s x 3) := by
    simp [data_neighbor s x 4 hw (by decide) .up]
  have hc : some (dataCell s x 4)∉extra := by
    intro h
    have := (hE _ h).1
    rw [data_cell_row _ _ _ hw] at this
    omega
  have hi : 0<(oneData s x 3 bit).pos.size := by simp [oneData]
  have hf:=micro_frame (tapeBoard s) (oneData s x 3 bit) extra 0 .down hi
     (one_probe_clear hd hc)
  by_cases hx2 : x=2
  · subst x
    have h1 : micro (tapeBoard s) (oneData s 2 3 bit) 0 .down =
        some (oneData s 2 4 bit,some .up) := by
      exact one_data_micro hd (by unfold dataCell; omega)
        (far_floor_tile _ _ (by omega) _) (by simpa using down_even_tile s 2 hs hx he _)
        (by decide) (by decide)
    have h2 : micro (tapeBoard s) (oneData s 2 4 bit) 0 .up =
        some (oneData s 2 3 bit,none) := by
      exact one_data_micro hu (by unfold dataCell; omega)
        (by simpa using down_even_tile s 2 hs hx he _) (far_floor_tile _ _ (by omega) _)
        (by decide) (by decide)
    rw [h1] at hf
    have hf2:=micro_frame (tapeBoard s) (oneData s 2 4 bit) extra 0 .up
      (by simp [oneData]) (one_probe_clear hu hN)
    rw [h2] at hf2
    have hn : lost (tapeBoard s) (augment (oneData s 2 4 bit) extra)=false :=
      cell_not_lost_extra s (2,4) bit extra
    have hmark : mark (augment (oneData s 2 4 bit) extra) 0 .up ≠
        mark (augment (oneData s 2 3 bit) extra) 0 .down := by
      intro h
      have hh := congrArg (fun m : Mark => m.2.1) h
      contradiction
    have hm : (mark (augment (oneData s 2 4 bit) extra) 0 .up ==
        mark (augment (oneData s 2 3 bit) extra) 0 .down)=false := by
      simpa using hmark
    simp [phase,hf,hf2,hn,hm,hmark]
  · have h1 : micro (tapeBoard s) (oneData s x 3 bit) 0 .down=none := by
      exact one_data_block hd (by simpa [hx2] using down_even_tile s x hs hx he _)
    rw [h1] at hf
    simp [phase,hf]

theorem actual_down_at_index (s : Nat) (hs : 4≤s) (st : State) (i x : Nat)
    (hi : i<st.pos.size) (hx : 2≤x∧x≤2*s) (he : x%2=0)
    (hturn : st.turn=0) (hp : st.pos.getD i none=some (dataCell s x 3))
    (hE : interiorExterior s st.pos) (hn : st.pos.toList.Nodup) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st .down=some st := by
  let u:=focusSwap st i
  have hui : i<u.pos.size := by rw [focus_size]; exact hi
  have hui' : focusSwap u i=st := focus_involution st i hi
  have hfirst : u.pos.getD 0 none=some (dataCell s x 3) := by
    rw [←focus_lookup u i hui,hui']; exact hp
  let extra:=u.pos.toList.tail.toArray
  have hpos : u.pos=#[some (dataCell s x 3)]++extra := by
    apply Array.toList_inj.mp
    cases hlist : u.pos.toList with
    | nil =>
      have hzero:=congrArg List.length hlist
      have hz : u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hzero
      omega
    | cons a l =>
      have ha : a=some (dataCell s x 3) := by
        have hget : u.pos[0]?=some (some (dataCell s x 3)) := getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [extra,hlist,ha]
  have hstate : u=augment (oneData s x 3 st.red) extra :=
    state_ext hpos rfl hturn
  have hE' : interiorExterior s extra := by
    intro p h
    have hmu : some p∈u.pos := by rw [hpos]; exact Array.mem_append.mpr (Or.inr h)
    apply hE p
    rw [Array.mem_def] at hmu ⊢
    exact (focus_perm st i hi).mem_iff.mp hmu
  have hN : some (dataCell s x 3)∉extra := by
    have hnodup : u.pos.toList.Nodup := (focus_perm st i hi).nodup_iff.mpr hn
    rw [hpos] at hnodup
    simp at hnodup
    exact hnodup.1
  have hp2 : phase (tapeBoard s) 0 2 [] u .down=some u := by
    rw [hstate]
    exact even_down_one s x hs hx he st.red extra hE' hN
  have hfuel : 2≤(tapeBoard s).grid.size*8+1 := by simp [tapeBoard]; omega
  have hp3:=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hp2
  have hp4:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) .down [] hui
  rw [hui',hp3] at hp4
  simpa [hui'] using hp4

theorem actual_down_serial (s : Nat) (hs : 4≤s) (st : State)
    (hE : interiorExterior s st.pos) (hn : st.pos.toList.Nodup)
    (hturn : st.turn=0)
    (hslot : ∀ i p, st.pos.getD i none=some p →
      ∃ x, 2≤x ∧ x≤2*s ∧ x%2=0 ∧ p=dataCell s x 3)
    (is : List Nat) :
    serial (tapeBoard s) .down ((tapeBoard s).grid.size*8+1) is st=some st := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [serial]
    split
    · rfl
    · cases hp : st.pos.getD i none with
      | none => simpa [hp] using ih
      | some p =>
        have hi : i<st.pos.size := by
          have hh:=getD_some hp
          exact (Array.getElem?_eq_some_iff.mp hh).1
        obtain ⟨x,hx,hy,he,rfl⟩:=hslot i p hp
        simp only [hp,Option.isNone_some,Bool.false_eq_true,if_false]
        rw [actual_down_at_index s hs st i x hi ⟨hx,hy⟩ he hturn hp hE hn]
        exact ih

theorem nodup_map_relative (f g : Nat→Nat) (xs : List Nat)
    (hn : (xs.map f).Nodup)
    (hh : ∀ a b, a∈xs → b∈xs → g a=g b → f a=f b) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn ⊢
    refine ⟨?_,ih hn.2 (fun a b ha hb h=>hh a b (by simp [ha]) (by simp [hb]) h)⟩
    intro hm
    obtain ⟨y,hy,h⟩:=List.mem_map.mp hm
    exact hn.1 (List.mem_map.mpr ⟨y,hy,hh y x (by simp [hy]) (by simp) h⟩)

-- Any number of data rabbits can undergo two rightward inputs with no
-- switch write; the intermediate odd cells have distinct ring quotients.
theorem actual_two_right (s : Nat) (hs : 4≤s) (xs : List Nat) (bit : Bool)
    (hr : ∀ x∈xs,1≤x∧x≤2*s+1)
    (hn : (xs.map (ringColumn s)).Nodup)
    (hp : ∀ x∈xs,∀ y∈xs,ringColumn s x%2=ringColumn s y%2) :
    let ys:=xs.map (shiftCol s .right)
    let fuel:=(tapeBoard s).grid.size*8+1
    (serial (tapeBoard s) .right fuel (List.range xs.length) (tapeState s xs bit)).bind
        (serial (tapeBoard s) .right fuel (List.range xs.length)) =
      some (tapeState s (ys.map (shiftCol s .right)) bit) := by
  let ys:=xs.map (shiftCol s .right)
  have hr' : ∀ y∈ys,1≤y∧y≤2*s+1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact shift_range s x (by omega) (hr x hx) .right
  have hn' : (ys.map (ringColumn s)).Nodup := by
    have hh : ∀ (a b : Nat), a∈xs → b∈xs →
        ringColumn s (shiftCol s .right a) = ringColumn s (shiftCol s .right b) →
        ringColumn s a=ringColumn s b := fun a b ha hb h => shift_proj_inj s a b (by omega)
          (hr a ha) (hr b hb) .right (Or.inr rfl) h
    simp only [ys,List.map_map]
    exact nodup_map_relative _ _ xs hn hh
  have hp' : ∀ x∈ys,∀ y∈ys,ringColumn s x%2=ringColumn s y%2 := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hy
    have ha':=shift_parity s a (by omega) (hr a ha) .right (Or.inr rfl)
    have hb':=shift_parity s b (by omega) (hr b hb) .right (Or.inr rfl)
    have hh:=hp a ha b hb
    omega
  have h1:=actual_rotation_suffix s hs [] xs bit .right (Or.inr rfl)
    (by simpa using hr) (by simpa using hn) (by simpa using hp)
  have h2:=actual_rotation_suffix s hs [] ys bit .right (Or.inr rfl)
    (by simpa using hr') (by simpa using hn') (by simpa using hp')
  simp [ys,List.range_eq_range',List.length_map] at h1 h2 ⊢
  rw [h1]
  exact h2

def guardFirstTwo (b : Board) (bit : Bool) (d : Dir) : Bool :=
  let st:=guardState b bit
  match phase b 0 (b.grid.size*8*2^b.gates.length+1) [] st d with
  | none => false
  | some t => t.red==bit &&
    match phase b 0 (b.grid.size*8*2^b.gates.length+1) [] t d with
    | none => false
    | some u => u.red==bit

theorem guard_first_two_red_stable :
    [ordinaryGuard,sentinelGuard].all (fun rows =>
      [false,true].all (fun bit => [.right,.down].all (fun d =>
        guardFirstTwo (Board.ofRows rows) bit d)))=true := by native_decide

end Bobbies
