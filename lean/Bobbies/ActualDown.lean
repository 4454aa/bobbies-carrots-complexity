import Bobbies.ActualStage

namespace Bobbies

-- A stage's four fixed-room records in their canonical index order.
def fixedView (s : Nat) (st : State) : State :=
  ⟨Array.ofFn (n:=4) (fun j=>st.pos.getD (requiredIndex s j.val) none),st.red,st.turn⟩

theorem fixedView_lookup (s : Nat) (st : State) (j : Nat) (hj : j<4) :
    (fixedView s st).pos.getD j none=st.pos.getD (requiredIndex s j) none := by
  simp [fixedView,Array.getD,hj]

def fixedTick (st : State) (j : Nat) (d : Dir) : Option State := do
  match st.pos.getD j none with
  | none => some st
  | some p => do
    let u ← phase (goalFree (actualPackA 4)) 0 phaseBudget [] (singleAt p st.red st.turn) (rotateDir d)
    some ⟨st.pos.set! j (u.pos.getD 0 none),u.red,u.turn⟩

theorem projection_le_live (s : Nat) (st : State) : living (dataProjection s st)≤living st := by
  simp only [living,dataProjection,Array.toList_map,←List.countP_eq_length_filter,List.countP_map]
  apply List.countP_mono_left
  intro v hv h
  cases v <;> simp_all

theorem stage_same_notlost (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st : State) (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos) :
    lost (actualPackA s) st=false := by
  have hdl : living (dataProjection s st)=s := by
    simp only [living,hD]
    exact encoded_data_live s hs z hC hn
  have hl:=projection_le_live s st
  simp [lost,actualPackA]; omega

theorem stage_fixed_no_data (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (j : Nat) (hj : j<4) :
    (dataProjection s (encodedStage s z)).pos.getD (requiredIndex s j) none=none := by
  rw [stage_data_lookup s z hs hC hn]
  have hh : j=0∨j=1∨j=2∨j=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> simp [requiredIndex] <;> omega

theorem fixed_location_from_view (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st : State) (hO : Owner s st)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos)
    (j p : Nat) (hj : j<4) (hp : st.pos.getD (requiredIndex s j) none=some p) :
    packPoint p∈fixedRoomAt j := by
  have hd := stage_fixed_no_data s z hs hC hn j hj
  rw [←hD,data_projection_lookup,hp] at hd
  rcases hO _ p hp with ht|⟨k,hk,hR,he⟩
  · simp [projectedPos,ht] at hd
  · have he' := required_index_injective s j k hs hj hk he
    simpa [←he'] using hR

-- A fixed phase cannot alter any data record; even its own position maps
-- to none before and after, while red is allowed to change.
theorem fixed_phase_data_unchanged (s j : Nat) (hs : 4≤s) (hj : j<4)
    (st t : State) (d : Dir) (k : Nat)
    (hR : Located (fun p=>packPoint p∈fixedRoomAt j) st (requiredIndex s j))
    (h : phase (actualPackA s) (requiredIndex s j) k [] st d=some t) :
    (dataProjection s t).pos=(dataProjection s st).pos := by
  have hsize:=phase_size h
  have hRt:=phase_preserves_region _ _ (actual_fixed_room_closed s hs j hj)
    (requiredIndex s j) k [] st t d h (requiredIndex s j) hR
  have hnone : ∀ a : State, Located (fun p=>packPoint p∈fixedRoomAt j) a (requiredIndex s j) →
      projectedPos s (a.pos.getD (requiredIndex s j) none)=none := by
    intro a ha
    cases hp : a.pos.getD (requiredIndex s j) none with
    | none => rfl
    | some p =>
      have hmem:=fixed_room_mem_flatten j hj _ (ha p hp)
      have hb := no_collision_all_sizes s hs (packPoint p) (List.mem_flatMap.mpr ⟨_,hmem,by simp [withBoundary]⟩)
      simp [projectedPos,hb]
  apply Array.ext (by simpa [dataProjection] using hsize)
  intro i hi ht
  have he : (dataProjection s t).pos.getD i none=(dataProjection s st).pos.getD i none := by
    rw [data_projection_lookup,data_projection_lookup]
    by_cases he : i=requiredIndex s j
    · subst i; rw [hnone t hRt,hnone st hR]
    · rw [phase_other_index _ _ _ _ _ _ _ _ (Ne.symm he) h]
  simpa [Array.getD,hi,ht] using he

theorem fixed_view_update (s j : Nat) (hs : 4≤s) (hj : j<4) (st t u : State)
    (hp : t.pos.getD (requiredIndex s j) none=u.pos.getD 0 none) (hr : t.red=u.red) (ht : t.turn=u.turn)
    (hother : ∀ k, k≠requiredIndex s j → t.pos.getD k none=st.pos.getD k none) :
    fixedView s t=⟨(fixedView s st).pos.set! j (u.pos.getD 0 none),u.red,u.turn⟩ := by
  refine state_ext ?_ (by exact hr) (by exact ht)
  apply Array.ext (by simp [fixedView,Array.set!])
  intro k hk hl
  have hk' : k<4 := by simpa [fixedView] using hk
  have he : (fixedView s t).pos.getD k none=((fixedView s st).pos.set! j (u.pos.getD 0 none)).getD k none := by
    rw [fixedView_lookup s t k hk']
    by_cases he : k=j
    · subst k
      rw [hp]
      simp [Array.getD,Array.set!,fixedView,hj]
    · have hn : requiredIndex s k≠requiredIndex s j := fun h=>he (required_index_injective s k j hs hk' hj h)
      rw [hother _ hn]
      rw [←fixedView_lookup s st k hk']
      simp [arrayD_as_q,Array.set!,Array.getElem?_setIfInBounds,he,Ne.symm he]
  have hkst : k<(fixedView s st).pos.size := by simpa [fixedView] using hk'
  simpa [Array.getD,hk,hl,hkst] using he

-- Each member of the four-record compact product performs exactly the
-- original fixed-room phase, with all actual data records left intact.
theorem fixed_tick_general (s : Nat) (hs : 4≤s) (st v : State) (hO : Owner s st) (hb : st.turn<16)
    (hL : lost (actualPackA s) st=false) (j : Nat) (hj : j<4)
    (hR : Located (fun q=>packPoint q∈fixedRoomAt j) st (requiredIndex s j)) (d : Dir) (h : fixedTick (fixedView s st) j d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [requiredIndex s j] st=some t ∧
      fixedView s t=v ∧ Owner s t ∧ t.turn<16 ∧ (dataProjection s t).pos=(dataProjection s st).pos := by
  unfold fixedTick at h
  rw [fixedView_lookup s st j hj] at h
  cases hp : st.pos.getD (requiredIndex s j) none with
  | none =>
    simp [hp] at h; subst v
    exact ⟨st,by simp [serial,hL,hp],rfl,hO,hb,rfl⟩
  | some p =>
    have hpR:=hR p hp
    simp only [hp,Option.bind_eq_bind,Option.some_bind] at h
    rw [show (fixedView s st).red=st.red from rfl,show (fixedView s st).turn=st.turn from rfl] at h
    cases hu : phase (goalFree (actualPackA 4)) 0 phaseBudget [] (singleAt p st.red st.turn) (rotateDir d) with
    | none => simp [hu] at h
    | some u =>
      simp [hu] at h; subst v
      have hu':=phase_fuel_mono _ _ _ _ _ _ _ _ (actual_fuel_enough s) hu
      obtain ⟨t,ht,hget,hr,hg,hother⟩:=actual_fixed_solo_result s j p hs hj st u d hO hL hpR hp hu'
      have hO':=owner_phase s hs st t _ _ _ _ hO ht
      have hb' : t.turn<16 := phase_turn_bound _ _ _ _ _ _ _ hb ht
      have hD':=fixed_phase_data_unchanged s j hs hj st t (rotateDir d) (actualFuel s) hR ht
      exact ⟨t,by simp [serial,hL,hp,ht],by simpa [Array.set!,arrayD_as_q] using fixed_view_update s j hs hj st t u hget hr hg hother,hO',hb',hD'⟩

theorem fixed_tick_lift (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st v : State) (hO : Owner s st) (hb : st.turn<16)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos)
    (j : Nat) (hj : j<4) (d : Dir) (h : fixedTick (fixedView s st) j d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [requiredIndex s j] st=some t ∧
      fixedView s t=v ∧ Owner s t ∧ t.turn<16 ∧ (dataProjection s t).pos=(dataProjection s (encodedStage s z)).pos := by
  have hL:=stage_same_notlost s z hs hC hn st hD
  have hR : Located (fun q=>packPoint q∈fixedRoomAt j) st (requiredIndex s j) :=
    fun p hp=>fixed_location_from_view s z hs hC hn st hO hD j p hj hp
  obtain ⟨t,ht,hv,hO',hb',hD'⟩:=fixed_tick_general s hs st v hO hb hL j hj hR d h
  exact ⟨t,ht,hv,hO',hb',hD'.trans hD⟩

-- No-op data-only prefix of a downward round, with all original records
-- and arbitrary current flags. A guard is never skipped by this lemma.
theorem down_data_prefix (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st : State) (hb : st.turn<16)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos)
    (is : List Nat) (hi : ∀ i∈is,(dataProjection s st).pos.getD i none≠none) :
    serial (actualPackA s) (rotateDir .down) (actualFuel s) is st=some st := by
  have hL:=stage_same_notlost s z hs hC hn st hD
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hdata:=hi i (by simp)
    cases hp : st.pos.getD i none with
    | none =>
      rw [data_projection_lookup,hp] at hdata; contradiction
    | some p =>
      have hR : packedTape s (packPoint p) := by
        by_cases hh : packedTape s (packPoint p)
        · exact hh
        · rw [data_projection_lookup,hp] at hdata
          simp [projectedPos,hh] at hdata
      have ha:=actual_data_down_same s z hs st hC hn i p hp hR hb hD
      simp [serial,hL,hp,show phase (actualPackA s) i (actualFuel s) [] st (rotateDir .down)=some st from ha]
      exact ih (fun j hj=>hi j (by simp [hj]))

def fixedRound (v : State) (d : Dir) : Option State := do
  let a ← fixedTick v 2 d
  let b ← fixedTick a 1 d
  let c ← fixedTick b 0 d
  fixedTick c 3 d

theorem actual_serial_order (s : Nat) (hs : 4≤s) :
    List.range (s+4)=List.range (s-1)++[requiredIndex s 2,s,requiredIndex s 1,requiredIndex s 0,requiredIndex s 3] := by
  have h : s+4=(s-1)+5 := by omega
  rw [h]
  simp [List.range_succ,List.append_assoc,requiredIndex]
  omega

theorem actual_down_serial_product (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st v : State) (hO : Owner s st) (hb : st.turn<16) (hsize : st.pos.size=s+4)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos)
    (h : fixedRound (fixedView s st) .down=some v) :
    ∃ t, serial (actualPackA s) (rotateDir .down) (actualFuel s) (List.range st.pos.size) st=some t ∧
      fixedView s t=v ∧ Owner s t ∧ t.turn<16 ∧ t.pos.size=s+4 ∧
      (dataProjection s t).pos=(dataProjection s (encodedStage s z)).pos := by
  have hpref := down_data_prefix s z hs hC hn st hb hD (List.range (s-1)) (by
    intro i hi; rw [hD,stage_data_lookup s z hs hC hn,if_pos (List.mem_range.mp hi)]; simp)
  unfold fixedRound at h
  cases ha : fixedTick (fixedView s st) 2 .down with
  | none => simp [ha] at h
  | some a =>
    obtain ⟨st1,h1,hv1,hO1,hb1,hD1⟩:=fixed_tick_lift s z hs hC hn st a hO hb hD 2 (by decide) .down ha
    have hsent := down_data_prefix s z hs hC hn st1 hb1 hD1 [s] (by
      intro i hi; simp at hi; subst i; rw [hD1,stage_data_lookup s z hs hC hn,if_neg (by omega : ¬s<s-1),if_pos rfl]; simp)
    simp only [ha,Option.bind_eq_bind,Option.some_bind] at h
    cases ha2 : fixedTick a 1 .down with
    | none => simp [ha2] at h
    | some b =>
      obtain ⟨st2,h2,hv2,hO2,hb2,hD2⟩:=fixed_tick_lift s z hs hC hn st1 b hO1 hb1 hD1 1 (by decide) .down (hv1.symm ▸ ha2)
      simp only [ha2,Option.bind_eq_bind,Option.some_bind] at h
      cases ha3 : fixedTick b 0 .down with
      | none => simp [ha3] at h
      | some c =>
        obtain ⟨st3,h3,hv3,hO3,hb3,hD3⟩:=fixed_tick_lift s z hs hC hn st2 c hO2 hb2 hD2 0 (by decide) .down (hv2.symm ▸ ha3)
        simp only [ha3,Option.bind_eq_bind,Option.some_bind] at h
        obtain ⟨t,h4,hv4,hO4,hb4,hD4⟩:=fixed_tick_lift s z hs hC hn st3 v hO3 hb3 hD3 3 (by decide) .down (hv3.symm ▸ h)
        have hfull : serial (actualPackA s) (rotateDir .down) (actualFuel s) (List.range st.pos.size) st=some t := by
          rw [hsize,actual_serial_order s hs,serial_split,hpref]
          change serial (actualPackA s) (rotateDir .down) (actualFuel s) ([requiredIndex s 2]++[s]++[requiredIndex s 1]++[requiredIndex s 0]++[requiredIndex s 3]) st=some t
          rw [serial_split,serial_split,serial_split,serial_split,h1]
          simp only [Option.bind_eq_bind,Option.some_bind,hsent,h2,h3,h4]
        exact ⟨t,hfull,hv4,hO4,hb4,(serial_size hfull).trans hsize,hD4⟩

-- All initial fixed records are independent of tape size and permutation.
def stageFixed (z : Stage) : State :=
  ⟨#[some (ctrlIndex (stagePos z)),some (packIndex (guardPoints z).2),some (packIndex (guardPoints z).1),
    some (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))],stageRed z,if stageRed z then 15 else 0⟩

theorem fixedView_encoded (s : Nat) (z : Stage) (hs : 4≤s) : fixedView s (encodedStage s z)=stageFixed z := by
  refine state_ext ?_ rfl rfl
  apply Array.ext (by simp [fixedView,stageFixed])
  intro j hj hk
  have hj' : j<4 := by simpa [fixedView] using hj
  have hlookup:=fixedView_lookup s (encodedStage s z) j hj'
  have hlookup' : (encodedStage s z).pos.getD (requiredIndex s j) none=(stageFixed z).pos.getD j none := by
    simp only [encodedStage,arrayD_as_q,List.getElem?_toArray,List.getElem?_map]
    rw [List.getElem?_append_right (by
      have hh : j=0∨j=1∨j=2∨j=3 := by omega
      rcases hh with rfl|rfl|rfl|rfl <;> simp [requiredIndex] <;> omega)]
    simp only [List.length_map,List.length_range]
    have hh : j=0∨j=1∨j=2∨j=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl
    · have h : requiredIndex s 0-(s-1)=3 := by simp [requiredIndex]; omega
      rw [h]; simp [stageFixed,pack_index_point]
    · have h : requiredIndex s 1-(s-1)=2 := by simp [requiredIndex]; omega
      rw [h]; rfl
    · have h : requiredIndex s 2-(s-1)=0 := by simp [requiredIndex]
      rw [h]; rfl
    · have h : requiredIndex s 3-(s-1)=4 := by simp [requiredIndex]; omega
      rw [h]; simp [stageFixed,pack_index_point]
  have he:=hlookup.trans hlookup'
  simpa [Array.getD,hj,hk] using he

def fixedControllerNotGoal (v : State) : Bool :=
  v.pos.getD 0 none != some (packIndex (requiredGoal 0))

theorem view_not_won (s : Nat) (hs : 4≤s) (st : State) (hO : Owner s st)
    (h : fixedControllerNotGoal (fixedView s st)=true) : won (actualPackA s) st=false := by
  by_cases hw : won (actualPackA s) st=true
  · have hgo:=actual_win_goal_from_owner s hs st hO [] 0 (by decide) hw
    change st.pos.getD (requiredIndex s 0) none=some (packIndex (requiredGoal 0)) at hgo
    simp [fixedControllerNotGoal,fixedView_lookup s st 0 (by decide),hgo] at h
  · exact Bool.eq_false_iff.mpr hw

theorem actual_down_round (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (st v : State) (hO : Owner s st) (hb : st.turn<16) (hsize : st.pos.size=s+4)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos)
    (hw : fixedControllerNotGoal (fixedView s st)=true)
    (h : fixedRound (fixedView s st) .down=some v) :
    ∃ t, step (actualPackA s) st (rotateDir .down)=(t,false) ∧ fixedView s t=v ∧ Owner s t ∧ t.turn<16 ∧
      t.pos.size=s+4 ∧ (dataProjection s t).pos=(dataProjection s (encodedStage s z)).pos := by
  obtain ⟨t,ht,hv,hO',hb',hs',hD'⟩:=actual_down_serial_product s z hs hC hn st v hO hb hsize hD h
  have hl:=stage_same_notlost s z hs hC hn st hD
  exact ⟨t,by unfold actualFuel at ht; simp [step,hl,view_not_won s hs st hO hw,ht],hv,hO',hb',hs',hD'⟩

def fixedGuard (z : Stage) : Nat := match z with
  | .cmp _ | .choose _ => 1
  | _ => 2

def fixedBadDown (v : State) (j : Nat) : Bool :=
  fixedControllerNotGoal v && (match fixedRound v .down with
    | none => false
    | some w => fixedControllerNotGoal w && (match fixedRound w .down with
      | none => false
      | some u => (u.pos.getD j none).isNone))

def fixedAt (p : Nat) (g2 g1 : Point) (r : Bool) : State :=
  ⟨#[some (ctrlIndex p),some (packIndex g1),some (packIndex g2),
    some (checkIndex (if phaseOf controller5 p then 13 else 7))],r,if r then 15 else 0⟩

-- Each of these checks is genuinely only four rabbits on fixed rooms;
-- the arbitrary-size serial data phases have already been removed by proof.
theorem fixed_bad_down_cases (z : Stage) (hr : stageRed z=true)
    (hn : z≠.done) (hi : stagePos z≠1316) : fixedBadDown (stageFixed z) (fixedGuard z)=true := by
  cases z with
  | init _ => exact False.elim (hi rfl)
  | done => exact False.elim (hn rfl)
  | carry _ =>
    change fixedBadDown (fixedAt 981 (5,10) (1,16) (stageRed (Stage.carry _))) 2=true
    rw [hr]
    exact (show fixedBadDown (fixedAt 981 (5,10) (1,16) true) 2=true from by native_decide)
  | scan _ =>
    change fixedBadDown (fixedAt 996 (5,10) (1,16) (stageRed (Stage.scan _))) 2=true
    rw [hr]
    exact (show fixedBadDown (fixedAt 996 (5,10) (1,16) true) 2=true from by native_decide)
  | cmp _ =>
    change fixedBadDown (fixedAt 1006 (3,11) (3,16) (stageRed (Stage.cmp _))) 1=true
    rw [hr]
    exact (show fixedBadDown (fixedAt 1006 (3,11) (3,16) true) 1=true from by native_decide)
  | endTest _ =>
    change fixedBadDown (fixedAt 799 (5,10) (1,16) (stageRed (Stage.endTest _))) 2=true
    rw [hr]
    exact (show fixedBadDown (fixedAt 799 (5,10) (1,16) true) 2=true from by native_decide)
  | choose _ =>
    change fixedBadDown (fixedAt 812 (3,11) (3,16) (stageRed (Stage.choose _))) 1=true
    rw [hr]
    exact (show fixedBadDown (fixedAt 812 (3,11) (3,16) true) 1=true from by native_decide)

theorem wrong_down_all_sizes (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (hi : stagePos z≠1316)
    (hr : stageRed z=true) : wrongBranchAudit (actualPackA s) s z=true := by
  let st:=encodedStage s z
  have hu:=fixed_bad_down_cases z hr hn hi
  rw [←fixedView_encoded s z hs] at hu
  unfold fixedBadDown at hu
  have hw0 := (Bool.and_eq_true_iff.mp hu).1
  have hu' := (Bool.and_eq_true_iff.mp hu).2
  cases h1 : fixedRound (fixedView s st) .down with
  | none => simpa [st,h1] using hu'
  | some a =>
    change fixedRound (fixedView s st) .down=_ at h1
    change (match fixedRound (fixedView s st) .down with | none=>false | some w=>fixedControllerNotGoal w &&
      (match fixedRound w .down with | none=>false | some u=>(u.pos.getD (fixedGuard z) none).isNone))=true at hu'
    rw [h1] at hu'
    have hw1 := (Bool.and_eq_true_iff.mp hu').1
    have hu'' := (Bool.and_eq_true_iff.mp hu').2
    cases h2 : fixedRound a .down with
    | none => simp [h2] at hu''
    | some b =>
      rw [h2] at hu''
      obtain ⟨t,hstep1,hv1,hO1,hb1,hs1,hD1⟩:=actual_down_round s z hs hC hn st a (encoded_owner s z hs hC hn)
        (encoded_turn s z) (encoded_size s hs z) rfl hw0 h1
      obtain ⟨u,hstep2,hv2,hO2,hb2,hs2,hD2⟩:=actual_down_round s z hs hC hn t b hO1 hb1 hs1 hD1
        (hv1.symm ▸ hw1) (hv1.symm ▸ h2)
      have hguard : fixedGuard z<4 := by cases z <;> simp [fixedGuard]
      have hj : guardIndexFor s z=requiredIndex s (fixedGuard z) := by cases z <;> rfl
      have hdead : (u.pos.getD (guardIndexFor s z) none).isNone=true := by
        rw [hj,←fixedView_lookup s u (fixedGuard z) hguard,hv2]
        exact hu''
      have hwrong : wrongBranchDir z=.down := by simp [wrongBranchDir,hr]
      have hdef : wrongBranchAudit (actualPackA s) s z =
          (committedRun (actualPackA s) st ([wrongBranchDir z,wrongBranchDir z].map rotateDir)).any
            (fun a=>(a.pos.getD (guardIndexFor s z) none).isNone) := by
        cases z <;> first | exact False.elim (hi rfl) | exact False.elim (hn rfl) | rfl
      rw [hdef,hwrong]
      simpa [committedRun,hstep1,hstep2,arrayD_as_q] using hdead

end Bobbies
