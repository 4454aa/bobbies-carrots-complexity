import Bobbies.ControlProjection

namespace Bobbies

def Owner (s : Nat) (st : State) : Prop :=
  ∀ i p, st.pos.getD i none=some p →
    packedTape s (packPoint p) ∨ ∃ j, j<fixedNumber ∧
      packPoint p∈fixedRoomAt j ∧ i=requiredIndex s j

def OwnerRel (s : Nat) (p q : Nat) : Prop :=
  (packedTape s (packPoint p) → packedTape s (packPoint q)) ∧
  (∀ j, j<fixedNumber → packPoint p∈fixedRoomAt j → packPoint q∈fixedRoomAt j)

theorem owner_refl (s p : Nat) : OwnerRel s p p := ⟨id,fun _ _=>id⟩
theorem owner_trans (s : Nat) {p q t : Nat}
    (h : OwnerRel s p q) (he : OwnerRel s q t) : OwnerRel s p t :=
  ⟨fun hp=>he.1 (h.1 hp),fun j hj hp=>he.2 j hj (h.2 j hj hp)⟩

theorem actual_owner_law (s : Nat) (hs : 4≤s) : NeighborLaw (actualPackA s) (OwnerRel s) := by
  intro st p q d hn hw hd
  exact ⟨fun hp=>packed_tape_closed s hs st p q d hp hn hw hd,
    fun j hj hp=>actual_fixed_room_closed s hs j hj st p q d hp hn hw hd⟩

theorem owner_start (s : Nat) (hs : 4≤s) : Owner s (actualPackStart s) := by
  intro i p h
  exact start_classify s hs i p (getD_some h)

theorem owner_transport (s : Nat) (st t : State) (hO : Owner s st)
    (h : Transport (OwnerRel s) st t) : Owner s t := by
  intro i q hq
  obtain ⟨p,hp,hr⟩:=h i q (getD_some hq)
  have hp' : st.pos.getD i none=some p := by simp [Array.getD_getElem?,hp]
  rcases hO i p hp' with hT|⟨j,hj,hR,hi⟩
  · exact Or.inl (hr.1 hT)
  · exact Or.inr ⟨j,hj,hr.2 j hj hR,hi⟩

theorem owner_phase (s : Nat) (hs : 4≤s) (st t : State) (i k : Nat)
    (seen : List Mark) (d : Dir) (hO : Owner s st)
    (h : phase (actualPackA s) i k seen st d=some t) : Owner s t :=
  owner_transport s st t hO (phase_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) h)

theorem owner_serial (s : Nat) (hs : 4≤s) (st t : State) (is : List Nat) (k : Nat) (d : Dir)
    (hO : Owner s st) (h : serial (actualPackA s) d k is st=some t) : Owner s t :=
  owner_transport s st t hO (serial_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) h)

theorem owner_run (s : Nat) (hs : 4≤s) (word : List Dir) :
    Owner s (run (actualPackA s) (actualPackStart s) word) :=
  owner_transport s _ _ (owner_start s hs)
    (run_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) _ word)

theorem micro_other_index (b : Board) (st t : State) (i j : Nat) (d : Dir)
    (e : Option Dir) (hne : i≠j) (h : micro b st i d=some (t,e)) :
    t.pos.getD j none=st.pos.getD j none := by
  cases hp : st.pos.getD i none with
  | none => simp [micro,hp] at h
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at h
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at h
      split at h
      · simp at h
      · split at h <;> simp only [Option.some.injEq,Prod.mk.injEq] at h
        all_goals rw [←h.1]; simp [Array.getD_getElem?,Array.set!,Array.getElem?_setIfInBounds,hne,Ne.symm hne]

theorem phase_other_index (b : Board) (st t : State) (i j k : Nat)
    (seen : List Mark) (d : Dir) (hne : i≠j) (h : phase b i k seen st d=some t) :
    t.pos.getD j none=st.pos.getD j none := by
  induction k generalizing st t seen d with
  | zero => simp [phase] at h
  | succ k ih =>
    simp only [phase] at h
    split at h
    · simp at h
    · cases hm : micro b st i d with
      | none => simp [hm] at h; subst t; rfl
      | some p =>
        obtain ⟨u,e⟩:=p
        have hu:=micro_other_index b st u i j d e hne hm
        cases e with
        | none => simp [hm] at h; subst t; exact hu
        | some e =>
          simp only [hm] at h
          split at h
          · simp at h; subst t; exact hu
          · exact (ih _ _ _ _ h).trans hu

theorem serial_other_index (b : Board) (st t : State) (is : List Nat) (j k : Nat)
    (d : Dir) (hj : j∉is) (h : serial b d k is st=some t) :
    t.pos.getD j none=st.pos.getD j none := by
  induction is generalizing st t with
  | nil => simp [serial] at h; subst t; rfl
  | cons i is ih =>
    simp only [serial] at h
    have hne : i≠j := by intro he; subst i; exact hj (by simp)
    have hj' : j∉is := by intro hm; exact hj (by simp [hm])
    split at h
    · simp at h; subst t; rfl
    · split at h
      · exact ih _ _ hj' h
      · cases hm : phase b i k [] st d with
        | none => simp [hm] at h
        | some u =>
          simp [hm] at h
          exact (ih _ _ hj' h).trans (phase_other_index b st u i j k [] d hne hm)

theorem serial_turn_bound (b : Board) (st t : State) (is : List Nat) (k : Nat) (d : Dir)
    (hb : st.turn<2^b.gates.length) (h : serial b d k is st=some t) : t.turn<2^b.gates.length := by
  induction is generalizing st t with
  | nil => simp [serial] at h; subst t; exact hb
  | cons i is ih =>
    simp only [serial] at h
    split at h
    · simp at h; subst t; exact hb
    · split at h
      · exact ih _ _ hb h
      · cases hm : phase b i k [] st d with
        | none => simp [hm] at h
        | some u =>
          simp [hm] at h
          exact ih _ _ (phase_turn_bound b st u i k [] d hb hm) h

theorem required_index_injective (s j k : Nat) (hs : 4≤s) (hj : j<fixedNumber)
    (hk : k<fixedNumber) (h : requiredIndex s j=requiredIndex s k) : j=k := by
  have hnum : fixedNumber=4 := rfl
  rw [hnum] at hj hk
  have hj' : j=0∨j=1∨j=2∨j=3 := by omega
  have hk' : k=0∨k=1∨k=2∨k=3 := by omega
  rcases hj' with rfl|rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl|rfl <;>
    simp [requiredIndex] at h ⊢ <;> omega

theorem focus_extra_origin (st : State) (i q : Nat) (hi : i<st.pos.size)
    (h : some q∈(focusSwap st i).pos.toList.tail.toArray) :
    ∃ j, j≠i ∧ st.pos.getD j none=some q := by
  rw [Array.mem_toArray] at h
  obtain ⟨k,hk⟩:=List.mem_iff_getElem?.mp h
  rw [List.getElem?_tail,Array.getElem?_toList] at hk
  have h0 : 0<st.pos.size := by omega
  simp only [focusSwap,Array.swapIfInBounds,h0,hi,dif_pos,if_true] at hk
  rw [Array.getElem?_swap h0 hi] at hk
  by_cases hk' : i=k+1
  · refine ⟨0,by omega,?_⟩
    simp [hk'] at hk
    simp [Array.getD,h0,hk]
  · refine ⟨k+1,by omega,?_⟩
    simp [hk'] at hk
    simp [Array.getD_getElem?,hk]

theorem focus_single_split (st : State) (i p : Nat) (hi : i<st.pos.size)
    (hp : st.pos.getD i none=some p) :
    focusSwap st i=augment (singleAt p st.red st.turn) (focusSwap st i).pos.toList.tail.toArray := by
  let u:=focusSwap st i
  have hui : i<u.pos.size := by rw [focus_size]; exact hi
  have hfirst : u.pos.getD 0 none=some p := by
    rw [←focus_lookup u i hui,focus_involution st i hi]
    exact hp
  apply state_ext
  · change u.pos = #[some p]++u.pos.toList.tail.toArray
    apply Array.toList_inj.mp
    cases hlist : u.pos.toList with
    | nil =>
      have hzero:=congrArg List.length hlist
      have hz : u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hzero
      omega
    | cons a l =>
      have ha : a=some p := by
        have hget : u.pos[0]?=some (some p) := getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [hlist,ha]
  · rfl
  · rfl

theorem room_phase_at_actual_state (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber)
    (b : Board) (f : Nat→Nat) (ps : List Nat) (ha : roomAudit b f ps=true)
    (st : State) (p : Nat) (hp : p∈ps) (hpos : packPoint (f p)∈fixedRoomAt j)
    (hO : Owner s st) (hl : lost (actualPackA s) st=false) (ht : st.turn<16) (d : Dir)
    (hstart : st.pos.getD (requiredIndex s j) none=some (f p)) :
    indexResult (requiredIndex s j) (phase (actualPackA s) (requiredIndex s j) (actualFuel s) []
        st (rotateDir d)) = localResult b p d f := by
  let i:=requiredIndex s j
  have hi : i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hstart)).1
  let extra:=(focusSwap st i).pos.toList.tail.toArray
  have hsplit:=focus_single_split st i (f p) hi hstart
  have hsize : i<(augment (singleAt (f p) st.red st.turn) extra).pos.size := by
    rw [←hsplit,focus_size]; exact hi
  have hlose : lost (actualPackA s) (augment (singleAt (f p) st.red st.turn) extra)=false := by
    rw [←hsplit]
    simpa [lost,focus_living st i hi] using hl
  have he : fixedExterior s j extra := by
    apply fixed_exterior_from_owners s hs j hj
    intro q hq
    obtain ⟨k,hki,hk⟩:=focus_extra_origin st i q hi hq
    rcases hO k q hk with hT|⟨l,hL,hR,hEq⟩
    · exact Or.inl hT
    · refine Or.inr ⟨l,hL,?_,hR⟩
      intro he; subst l
      exact hki hEq
  have hh:=packed_room_lift s hs j hj b f ps ha p hp hpos st.red st.turn ht d extra i hsize he hlose
  rw [←hsplit,focus_involution st i hi] at hh
  exact hh

theorem actual_controller_at_state (s : Nat) (hs : 4≤s) (st : State) (p : Nat)
    (hp : p∈controlPositions) (hO : Owner s st) (hl : lost (actualPackA s) st=false)
    (ht : st.turn<16) (d : Dir) (hstart : st.pos.getD (requiredIndex s 0) none=some (ctrlIndex p)) :
    indexResult (requiredIndex s 0) (phase (actualPackA s) (requiredIndex s 0) (actualFuel s) []
        st (rotateDir d)) = localResult (Board.ofRows controller5.rows) p d ctrlIndex :=
  room_phase_at_actual_state s hs 0 (by decide) _ _ _ packed_control_audited st p hp
    (of_decide_eq_true (List.all_eq_true.mp packed_control_locations p hp)) hO hl ht d hstart

theorem actual_checker_at_state (s : Nat) (hs : 4≤s) (st : State) (p : Nat)
    (hp : p∈[7,13]) (hO : Owner s st) (hl : lost (actualPackA s) st=false)
    (ht : st.turn<16) (d : Dir) (hstart : st.pos.getD (requiredIndex s 3) none=some (checkIndex p)) :
    indexResult (requiredIndex s 3) (phase (actualPackA s) (requiredIndex s 3) (actualFuel s) []
        st (rotateDir d)) = localResult checkerBoard p d checkIndex :=
  room_phase_at_actual_state s hs 3 (by decide) _ _ _ packed_checker_audited st p hp
    (of_decide_eq_true (List.all_eq_true.mp packed_checker_locations p hp)) hO hl ht d hstart

theorem serial_size {b : Board} {st t : State} {is : List Nat} {k : Nat} {d : Dir}
    (h : serial b d k is st=some t) : t.pos.size=st.pos.size := by
  induction is generalizing st t with
  | nil => simp [serial] at h; subst t; rfl
  | cons i is ih =>
    simp only [serial] at h
    split at h
    · simp at h; subst t; rfl
    · split at h
      · exact ih h
      · cases hm : phase b i k [] st d with
        | none => simp [hm] at h
        | some u => simp [hm] at h; exact (ih h).trans (phase_size hm)

theorem step_size (b : Board) (st : State) (d : Dir) : (step b st d).1.pos.size=st.pos.size := by
  unfold step
  split
  · rfl
  · split
    · rename_i t ht
      exact serial_size ht
    · rfl

theorem actual_start_size (s : Nat) (hs : 4≤s) : (actualPackStart s).pos.size=s+4 := by
  simp [actualPackStart]
  omega

theorem actual_run_size (s : Nat) (hs : 4≤s) (word : List Dir) :
    (run (actualPackA s) (actualPackStart s) word).pos.size=s+4 := by
  have h : ∀ st : State, (run (actualPackA s) st word).pos.size=st.pos.size := by
    induction word with
    | nil => intro st; rfl
    | cons d ds ih =>
      intro st
      simp only [run,ih,step_size]
  rw [h,actual_start_size s hs]

def PairAt (s : Nat) (st : State) (z : GateNode) : Prop :=
  st.pos.getD (requiredIndex s 0) none=some (ctrlIndex z.1) ∧
  st.pos.getD (requiredIndex s 3) none=some (checkIndex (if z.2 then 13 else 7))

theorem checker_targets (p : Nat) (hp : p∈[7,13]) (d : Dir) (a : State) (q : Nat)
    (ha : localMove checkerBoard p d=some a) (hq : a.pos.getD 0 none=some q) :
    q=7∨q=13 := by
  have hc : [7,13].all (fun p=>dirs.all (fun d=>
    (localMove checkerBoard p d).all (fun t=>(t.pos.getD 0 none).all (fun q=>q==7||q==13))))=true := by native_decide
  have h:=List.all_eq_true.mp (List.all_eq_true.mp hc p hp) d (dir_mem d)
  simpa only [ha,Option.all_some,hq,Bool.or_eq_true,beq_iff_eq] using h

theorem serial_lost (b : Board) (st : State) (is : List Nat) (k : Nat) (d : Dir)
    (h : lost b st=true) : serial b d k is st=some st := by
  cases is <;> simp [serial,h]

theorem local_result_eq (b : Board) (p : Nat) (d : Dir) (f : Nat→Nat) (a : State) (v : Option Nat)
    (hm : localMove b p d=some a) (hp : a.pos.getD 0 none=v) :
    localResult b p d f=some (v.map f) := by
  unfold localResult positionResult
  rw [hm]
  change some ((a.pos.getD 0 none).map f)=_
  rw [hp]

theorem local_result_none (b : Board) (p : Nat) (d : Dir) (f : Nat→Nat)
    (hm : localMove b p d=none) : localResult b p d f=none := by
  unfold localResult positionResult
  rw [hm]; rfl

theorem pair_local_moved (c : ControlCase) (z : GateNode) (d : Dir) (a a' : State) (p q : Nat)
    (hC : localMove (Board.ofRows c.rows) z.1 d=some a)
    (hK : localMove checkerBoard (if z.2 then 13 else 7) d=some a')
    (hp : a.pos.getD 0 none=some p) (hq : a'.pos.getD 0 none=some q) (h : q=7∨q=13) :
    pairStep c z d=.moved (p,q=13) := by
  unfold pairStep
  rw [hC,hK]
  change (match a.pos.getD 0 none,a'.pos.getD 0 none with
    | some p,some q => if q=7 then PairResult.moved (p,false) else if q=13 then PairResult.moved (p,true) else PairResult.dead
    | _,_ => PairResult.dead)=_
  rw [hp,hq]
  rcases h with rfl|rfl <;> rfl

theorem actual_pair_round (s : Nat) (hs : 4≤s) (st t : State) (z : GateNode) (d : Dir)
    (hsize : st.pos.size=s+4) (hO : Owner s st) (hturn : st.turn<16)
    (hz : z∈stopNodes controller5) (hpos : PairAt s st z)
    (h : serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t)
    (hl : lost (actualPackA s) t=false)
    (hc : (t.pos.getD (requiredIndex s 0) none).isSome=true)
    (hk : (t.pos.getD (requiredIndex s 3) none).isSome=true) :
    ∃ z', gateNext controller5 z d=some z' ∧ PairAt s t z' := by
  let b:=actualPackA s
  let k:=actualFuel s
  let pre:=List.range (s+2)
  have hrange : List.range st.pos.size=pre++[requiredIndex s 0,requiredIndex s 3] := by
    rw [hsize]
    simp [pre,requiredIndex,List.range_succ]
  rw [hrange,serial_split] at h
  cases hu : serial b (rotateDir d) k pre st with
  | none => simp [b,k,pre] at hu; rw [hu] at h; contradiction
  | some u =>
    change (serial b (rotateDir d) k pre st).bind (serial b (rotateDir d) k [requiredIndex s 0,requiredIndex s 3])=some t at h
    rw [hu] at h
    change serial b (rotateDir d) k [requiredIndex s 0,requiredIndex s 3] u=some t at h
    have hloseU : lost b u=false := by
      by_cases he : lost b u=true
      · rw [serial_lost _ _ _ _ _ he] at h
        simp at h; subst t
        simp [b,he] at hl
      · exact Bool.eq_false_iff.mpr he
    have hpreC : requiredIndex s 0∉pre := by simp [requiredIndex,pre]
    have hpreK : requiredIndex s 3∉pre := by simp [requiredIndex,pre]
    have hC := (serial_other_index b st u pre (requiredIndex s 0) k (rotateDir d) hpreC hu).trans hpos.1
    have hK := (serial_other_index b st u pre (requiredIndex s 3) k (rotateDir d) hpreK hu).trans hpos.2
    have hOu := owner_serial s hs st u pre k (rotateDir d) hO hu
    have hb : st.turn<2^b.gates.length := hturn
    have hturnU : u.turn<16 := serial_turn_bound b st u pre k (rotateDir d) hb hu
    have hp : z.1∈controlPositions := List.mem_map.mpr ⟨z,hz,rfl⟩
    have hcp:=actual_controller_at_state s hs u z.1 hp hOu hloseU hturnU d hC
    simp only [serial,hloseU,hC,Option.isNone_some,Bool.false_eq_true,if_false] at h
    cases hv : phase b (requiredIndex s 0) k [] u (rotateDir d) with
    | none => rw [show phase (actualPackA s) (requiredIndex s 0) (actualFuel s) [] u (rotateDir d)=none from hv] at h; contradiction
    | some v =>
      change (phase b (requiredIndex s 0) k [] u (rotateDir d)).bind
        (serial b (rotateDir d) k [requiredIndex s 3])=some t at h
      rw [hv] at h
      change serial b (rotateDir d) k [requiredIndex s 3] v=some t at h
      have hloseV : lost b v=false := by
        by_cases he : lost b v=true
        · rw [serial_lost _ _ _ _ _ he] at h
          simp at h; subst t
          simp [b,he] at hl
        · exact Bool.eq_false_iff.mpr he
      have hne : requiredIndex s 0≠requiredIndex s 3 := by simp [requiredIndex]
      have hK' := (phase_other_index b u v (requiredIndex s 0) (requiredIndex s 3) k [] (rotateDir d) hne hv).trans hK
      have hOv:=owner_phase s hs u v (requiredIndex s 0) k [] (rotateDir d) hOu hv
      have hturnV : v.turn<16 := phase_turn_bound b u v (requiredIndex s 0) k [] (rotateDir d) hturnU hv
      have hpK : (if z.2 then 13 else 7)∈[7,13] := by cases z.2 <;> decide
      have hkp:=actual_checker_at_state s hs v (if z.2 then 13 else 7) hpK hOv hloseV hturnV d hK'
      simp only [serial,hloseV,hK',Option.isNone_some,Bool.false_eq_true,if_false] at h
      cases hw : phase b (requiredIndex s 3) k [] v (rotateDir d) with
      | none => rw [show phase (actualPackA s) (requiredIndex s 3) (actualFuel s) [] v (rotateDir d)=none from hw] at h; contradiction
      | some w =>
        change (phase b (requiredIndex s 3) k [] v (rotateDir d)).bind some=some t at h
        rw [hw] at h
        simp at h
        subst w
        have htt := phase_other_index b v t (requiredIndex s 3) (requiredIndex s 0) k [] (rotateDir d) (Ne.symm hne) hw
        change indexResult (requiredIndex s 0) (phase b (requiredIndex s 0) k [] u (rotateDir d))=_ at hcp
        rw [hv] at hcp
        change some (v.pos.getD (requiredIndex s 0) none)=_ at hcp
        rw [←htt] at hcp
        change indexResult (requiredIndex s 3) (phase b (requiredIndex s 3) k [] v (rotateDir d))=_ at hkp
        rw [hw] at hkp
        change some (t.pos.getD (requiredIndex s 3) none)=_ at hkp
        cases hlocalC : localMove (Board.ofRows controller5.rows) z.1 d with
        | none =>
          rw [local_result_none _ _ _ _ hlocalC] at hcp
          exact Option.noConfusion hcp
        | some a =>
          cases ha : a.pos.getD 0 none with
          | none =>
            have he:=local_result_eq _ _ _ ctrlIndex _ _ hlocalC ha
            rw [he] at hcp
            have hz : t.pos.getD (requiredIndex s 0) none=none := Option.some.inj hcp
            rw [hz] at hc; contradiction
          | some c =>
            cases hlocalK : localMove checkerBoard (if z.2 then 13 else 7) d with
            | none =>
              rw [local_result_none _ _ _ _ hlocalK] at hkp
              exact Option.noConfusion hkp
            | some a' =>
              cases ha' : a'.pos.getD 0 none with
              | none =>
                rw [local_result_eq _ _ _ _ _ _ hlocalK ha'] at hkp
                have hz : t.pos.getD (requiredIndex s 3) none=none := Option.some.inj hkp
                rw [hz] at hk; contradiction
              | some q =>
                have hq:=checker_targets _ hpK d a' q hlocalK ha'
                have hpair:=pair_local_moved controller5 z d a a' c q hlocalC hlocalK ha ha' hq
                have hAud:=pair_audit_step pair_audited.2.2.2.2.2.1 hz d
                cases hnext : gateNext controller5 z d with
                | none =>
                  simp only [hnext,hpair] at hAud
                  rcases hAud with hbad|hbad <;> exact PairResult.noConfusion hbad
                | some z' =>
                  simp only [hnext,hpair,PairResult.moved.injEq] at hAud
                  obtain ⟨he,_⟩:=hAud
                  subst z'
                  refine ⟨(c,q=13),rfl,?_⟩
                  constructor
                  · rw [local_result_eq _ _ _ ctrlIndex _ _ hlocalC ha] at hcp
                    exact Option.some.inj hcp
                  · rw [local_result_eq _ _ _ checkIndex _ _ hlocalK ha'] at hkp
                    rcases hq with rfl|rfl <;> exact Option.some.inj hkp

theorem step_owner (s : Nat) (hs : 4≤s) (st : State) (d : Dir) (hO : Owner s st) :
    Owner s (step (actualPackA s) st d).1 :=
  owner_transport s st _ hO (step_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) st d)

theorem actual_win_goal_from_owner (s : Nat) (hs : 4≤s) (st : State) (hO : Owner s st)
    (word : List Dir) (j : Nat) (hj : j<fixedNumber)
    (hw : won (actualPackA s) (run (actualPackA s) st word)=true) :
    (run (actualPackA s) st word).pos.getD (requiredIndex s j) none=some (packIndex (requiredGoal j)) := by
  let b:=actualPackA s
  let t:=run b st word
  let q:=packIndex (requiredGoal j)
  have hOt:=owner_transport s st t hO
    (run_transport (owner_refl s) (owner_trans s) (actual_owner_law s hs) st word)
  obtain ⟨hRm,hg,hq⟩:=required_goal_properties s j hj
  have howner : packPoint q∈fixedRoomAt j := by simpa [q,hq] using hRm
  have hm : some q∈t.pos := by
    have hh : b.goals.all (fun p=>t.pos.contains (some p))=true :=
      (Bool.and_eq_true_iff.mp hw).2
    obtain ⟨i,hi⟩:=Array.mem_iff_getElem?.mp hg
    obtain ⟨hI,hEq⟩:=Array.getElem?_eq_some_iff.mp hi
    have he:=Array.all_eq_true.mp hh i hI
    change t.pos.contains (some (actualPackA s).goals[i])=true at he
    rw [hEq] at he
    exact Array.contains_iff_mem.mp he
  obtain ⟨i,hi⟩:=Array.mem_iff_getElem?.mp hm
  have hp : t.pos.getD i none=some q := by simp [Array.getD_getElem?,hi]
  rcases hOt i q hp with hT|⟨k,hk,hR,hEq⟩
  · have hb : packPoint q∈blocked := List.mem_flatMap.mpr
      ⟨packPoint q,fixed_room_mem_flatten j hj _ howner,by simp [withBoundary]⟩
    exact False.elim (no_collision_all_sizes s hs _ hb hT)
  · have hkj : k=j := by
      by_cases h : k=j
      · exact h
      · exact False.elim (fixed_room_boundary k j hk hj h _ _ hR howner (by simp [withBoundary]))
    subst k
    rw [hEq] at hp
    exact hp

theorem lost_cannot_win (b : Board) (st : State) (word : List Dir)
    (h : lost b st=true) : won b (run b st word)=false := by
  have hrun : run b st word=st := by
    induction word with
    | nil => rfl
    | cons d ds ih => simp [run,step,h,ih]
  simp [hrun,won,h]

theorem required_alive_for_win (s : Nat) (hs : 4≤s) (st : State) (hO : Owner s st)
    (word : List Dir) (j : Nat) (hj : j<fixedNumber)
    (hw : won (actualPackA s) (run (actualPackA s) st word)=true) :
    (st.pos.getD (requiredIndex s j) none).isSome=true := by
  have hg:=actual_win_goal_from_owner s hs st hO word j hj hw
  have h:=getD_some hg
  obtain ⟨p,hp⟩:=no_resurrection (actualPackA s) st word _ _ h
  simp [Array.getD_getElem?,hp]

def FinalGate : GateNode := (1148,true)
theorem terminal_controller_position :
    (Board.ofRows controller5.rows).goals = #[1148] := by native_decide

def nonterminalControlCheck : Bool :=
  controlPositions.all (fun p=>ctrlIndex p != packIndex (requiredGoal 0))
theorem nonterminal_control_checked : nonterminalControlCheck=true := by native_decide

theorem stopped_not_won (s : Nat) (hs : 4≤s) (st : State) (hO : Owner s st)
    (z : GateNode) (hz : z∈stopNodes controller5) (hpos : PairAt s st z) :
    won (actualPackA s) st=false := by
  by_cases h : won (actualPackA s) st=true
  · have hg:=actual_win_goal_from_owner s hs st hO [] 0 (by decide) h
    change st.pos.getD (requiredIndex s 0) none=some (packIndex (requiredGoal 0)) at hg
    have hc : z.1∈controlPositions := List.mem_map.mpr ⟨z,hz,rfl⟩
    have hnot:=List.all_eq_true.mp nonterminal_control_checked z.1 hc
    have he : ctrlIndex z.1=packIndex (requiredGoal 0) := Option.some.inj (hpos.1.symm.trans hg)
    simp [he] at hnot
  · exact Bool.eq_false_iff.mpr h

theorem next_stop_or_goal (z z' : GateNode) (hz : z∈stopNodes controller5) (d : Dir)
    (h : gateNext controller5 z d=some z') : z'∈stopNodes controller5 ∨ z'=FinalGate := by
  have hh:=pair_audit_step pair_audited.2.2.2.2.2.1 hz d
  rw [h] at hh
  rcases hh.2 with hstop|⟨ht,hgoal⟩
  · exact Or.inl hstop
  · right
    rw [terminal_controller_position] at hgoal
    simp at hgoal
    exact Prod.ext hgoal ht

-- Delete actual rolled-back inputs and stop at the first controller goal.
-- This is a theorem about arbitrary successful words of the actual
-- complete packed game, not about a proposed abstract controller trace.
theorem actual_winning_projects (s : Nat) (hs : 4≤s) (st : State) (z : GateNode)
    (hsize : st.pos.size=s+4) (hO : Owner s st) (hturn : st.turn<16)
    (hz : z∈stopNodes controller5) (hpos : PairAt s st z) (word : List Dir)
    (hw : won (actualPackA s) (run (actualPackA s) st (word.map rotateDir))=true) :
    ∃ ws, ws.Sublist word ∧ GraphPath controller5 z ws FinalGate := by
  induction word generalizing st z with
  | nil =>
    have hn:=stopped_not_won s hs st hO z hz hpos
    exact False.elim (Bool.noConfusion (hn.symm.trans hw))
  | cons d ds ih =>
    let b:=actualPackA s
    have hlose : lost b st=false := by
      by_cases h : lost b st=true
      · exact False.elim (Bool.noConfusion ((lost_cannot_win b st ((d::ds).map rotateDir) h).symm.trans hw))
      · exact Bool.eq_false_iff.mpr h
    have hwon : won b st=false := stopped_not_won s hs st hO z hz hpos
    have hstep : (step b st (rotateDir d)).1 =
      (match serial b (rotateDir d) (actualFuel s) (List.range st.pos.size) st with
         | some t => t | none => st) := by
      simp [step,hlose,hwon,actualFuel,b]
      split <;> rename_i hmatch <;> rw [hmatch]
    change won b (run b (step b st (rotateDir d)).1 (ds.map rotateDir))=true at hw
    rw [hstep] at hw
    cases h : serial b (rotateDir d) (actualFuel s) (List.range st.pos.size) st with
    | none =>
      rw [h] at hw
      have hw' : won b (run b st (ds.map rotateDir))=true := hw
      obtain ⟨ws,hsub,hg⟩:=ih st z hsize hO hturn hz hpos hw'
      exact ⟨ws,.cons d hsub,hg⟩
    | some t =>
      rw [h] at hw
      have hw' : won b (run b t (ds.map rotateDir))=true := hw
      have hOt := owner_serial s hs st t _ _ _ hO h
      have hsize' : t.pos.size=s+4 := (serial_size h).trans hsize
      have hturn' : t.turn<16 := serial_turn_bound b st t _ _ _ hturn h
      have hlose' : lost b t=false := by
        by_cases hL : lost b t=true
        · exact False.elim (Bool.noConfusion ((lost_cannot_win b t (ds.map rotateDir) hL).symm.trans hw'))
        · exact Bool.eq_false_iff.mpr hL
      have hC:=required_alive_for_win s hs t hOt (ds.map rotateDir) 0 (by decide) hw'
      have hK:=required_alive_for_win s hs t hOt (ds.map rotateDir) 3 (by decide) hw'
      obtain ⟨z',hnext,hpos'⟩ := actual_pair_round s hs st t z d hsize hO hturn hz hpos h hlose' hC hK
      rcases next_stop_or_goal z z' hz d hnext with hstop|hgoal
      · obtain ⟨ws,hsub,hg⟩:=ih t z' hsize' hOt hturn' hstop hpos' hw'
        exact ⟨d::ws,.cons₂ d hsub,.moved hz hnext hg⟩
      · subst z'
        exact ⟨[d],.cons₂ d (List.nil_sublist _),.moved hz hnext .nil⟩

theorem arrayD_as_q (a : Array (Option Nat)) (i : Nat) : a.getD i none=a[i]?.getD none := by simp [Array.getD_getElem?]

theorem actual_start_pair (s : Nat) (hs : 4≤s) :
    PairAt s (actualPackStart s) (1316,false) := by
  constructor
  · have h : (requiredIndex s 0)-(s-1)=3 := by simp [requiredIndex]; omega
    simp only [actualPackStart,arrayD_as_q,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_append_right (by simp [requiredIndex]; omega)]
    simp only [List.length_map,List.length_range,h]
    rfl
  · have h : (requiredIndex s 3)-(s-1)=4 := by simp [requiredIndex]; omega
    simp only [actualPackStart,arrayD_as_q,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_append_right (by simp [requiredIndex]; omega)]
    simp only [List.length_map,List.length_range,h]
    rfl

def InitialGate : GateNode := (1316,false)
theorem initial_gate_valid : InitialGate∈stopNodes controller5 := by native_decide

theorem actual_start_winning_projects (s : Nat) (hs : 4≤s) (word : List Dir)
    (hw : won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true) :
    ∃ ws, ws.Sublist word ∧ GraphPath controller5 InitialGate ws FinalGate :=
  actual_winning_projects s hs _ _ (actual_start_size s hs) (owner_start s hs)
    (by simp [actualPackStart]) initial_gate_valid (actual_start_pair s hs) word hw

end Bobbies
