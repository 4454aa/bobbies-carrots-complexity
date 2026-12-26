import Bobbies.ActualTape

namespace Bobbies

-- All six real decisions place the complete s labels on distinct even
-- tape slots. The comparison window temporarily changes only their order.
theorem stage_ring_perm (n : Nat) (z : Stage) (hC : StageConsistent n z) (hn : z≠.done) :
    (stageRing z).Perm (0::startPerm n) := by
  have hp : ∀ c : Cursor, (contents c).Perm (startPerm n) →
      (aroundFocus c).Perm (0::startPerm n) := by
    intro c hc
    have h : (aroundFocus c).Perm (0::contents c) := by
      unfold aroundFocus contents
      have h1 : (c.focus::(c.right++0::c.left.reverse)).Perm ((0::c.left.reverse)++c.focus::c.right) :=
        List.perm_append_comm (l₁:=c.focus::c.right) (l₂:=0::c.left.reverse)
      simpa [List.append_assoc] using h1
    exact h.trans (.cons 0 hc)
  cases z with
  | done => exact False.elim (hn rfl)
  | init c => exact .cons 0 hC.1
  | carry c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => simpa [aroundPrev,contents,stageRing] using List.Perm.cons 0 hC
      | cons y ys =>
        have h1 : (y::x::(r++0::ys.reverse)).Perm ((0::ys.reverse)++y::x::r) :=
          List.perm_append_comm (l₁:=y::x::r) (l₂:=0::ys.reverse)
        have h2 : ((0::ys.reverse)++y::x::r).Perm (0::startPerm n) := by
          simpa [StageConsistent,contents,List.reverse_cons,List.append_assoc] using List.Perm.cons 0 hC
        exact h1.trans h2
  | scan c | endTest c =>
    have hP : (contents c).Perm (startPerm n) := by first | exact hC | exact hC.1
    have h1 : (aroundNext c).Perm (0::contents c) := by
      unfold aroundNext contents
      simpa [List.append_assoc] using (List.perm_append_comm (l₁:=c.right) (l₂:=0::c.left.reverse++[c.focus]))
    exact h1.trans (.cons 0 hP)
  | cmp c => exact hp c hC.1
  | choose c =>
    cases c with
    | mk l x r =>
      cases l with
      | nil => exact False.elim (hC.2.1 rfl)
      | cons y ys =>
        cases r with
        | nil => exact False.elim (hC.2.2 rfl)
        | cons v vs =>
          have h1 : (y::v::x::(vs++0::ys.reverse)).Perm ((0::ys.reverse)++y::v::x::vs) :=
            List.perm_append_comm (l₁:=y::v::x::vs) (l₂:=0::ys.reverse)
          have h2 : ((0::ys.reverse)++y::v::x::vs).Perm ((0::ys.reverse)++y::x::v::vs) :=
            List.Perm.append_left _ (.cons y (.swap x v vs))
          have h3 : ((0::ys.reverse)++y::x::v::vs).Perm (0::startPerm n) := by
            simpa [StageConsistent,contents,List.reverse_cons,List.append_assoc] using List.Perm.cons 0 hC.1
          exact h1.trans (h2.trans h3)

theorem stage_slot_bound (s : Nat) (z : Stage) (hC : StageConsistent (s-1) z) (hn : z≠.done)
    (hs : 4≤s) (v : Nat) (hv : v<s) : (stageRing z).idxOf v<s := by
  have hp:=stage_ring_perm (s-1) z hC hn
  have hlen : (stageRing z).length=s := by
    have hh:=hp.length_eq
    simp [startPerm] at hh
    omega
  have hv' : v∈0::startPerm (s-1) := by
    by_cases h : v=0
    · simp [h]
    · simp [startPerm]
      exact Or.inr ⟨v-1,by omega,by omega⟩
  rw [←hlen]
  exact List.idxOf_lt_length (hp.mem_iff.mpr hv')

theorem stage_slot_packed (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (v : Nat) (hv : v<s) :
    let x:=2*((stageRing z).idxOf v+1)
    let p:=packIndex (dataSlotPoint s (stageRing z) v)
    2≤x ∧ x≤2*s ∧ x%2=0 ∧ packedTape s (packPoint p) ∧ dataDecode s p=dataCell s x 3 := by
  have hidx:=stage_slot_bound s z hC hn hs v hv
  let x:=2*((stageRing z).idxOf v+1)
  have hx : 2≤x ∧ x≤2*s ∧ x%2=0 := by dsimp [x]; omega
  have hpt : dataSlotPoint s (stageRing z) v=tapePoint s x 3 := by
    simp [dataSlotPoint,tapePoint,x]
  have hopen : tapeOpen s (x:Int) 3 := by simp [tapeOpen]; omega
  have hpoint : packPoint (packIndex (dataSlotPoint s (stageRing z) v))=tapePoint s x 3 := by
    rw [hpt]; exact tape_point_inverse _ _ _ (by omega) (by decide)
  refine ⟨hx.1,hx.2.1,hx.2.2,?_,?_⟩
  · rw [hpoint]
    change tapeOpen s (tapeOffset s+(x:Int)-tapeOffset s) 3
    rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega]
    exact hopen
  · unfold dataDecode
    rw [hpoint]
    change dataCell s (tapeOffset s+(x:Int)-tapeOffset s).toNat 3=dataCell s x 3
    rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega,Int.toNat_ofNat]

theorem actual_down_at_index_sparse (s : Nat) (hs : 4≤s) (st : State) (i x : Nat)
    (hi : i<st.pos.size) (hx : 2≤x∧x≤2*s) (he : x%2=0)
    (hturn : st.turn=0) (hp : st.pos.getD i none=some (dataCell s x 3))
    (hE : interiorExterior s st.pos)
    (hn : ∀ j, j≠i → st.pos.getD j none≠some (dataCell s x 3)) :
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
    intro h
    obtain ⟨j,hj,hjpos⟩:=focus_extra_origin st i _ hi h
    exact hn j hj hjpos
  have hp2 : phase (tapeBoard s) 0 2 [] u .down=some u := by
    rw [hstate]
    exact even_down_one s x hs hx he st.red extra hE' hN
  have hfuel : 2≤(tapeBoard s).grid.size*8+1 := by simp [tapeBoard]; omega
  have hp3:=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hp2
  have hp4:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) .down [] hui
  rw [hui',hp3] at hp4
  simpa [hui'] using hp4

def slotCoord (s : Nat) (z : Stage) (v : Nat) := dataCell s (2*((stageRing z).idxOf v+1)) 3

theorem stage_slot_projected (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (v : Nat) (hv : v<s) :
    projectedPos s (some (packIndex (dataSlotPoint s (stageRing z) v)))=some (slotCoord s z v) := by
  have h:=stage_slot_packed s z hs hC hn v hv
  dsimp only at h
  simp [projectedPos,h.2.2.2.1,h.2.2.2.2,slotCoord]

theorem fixed_projection_none (s : Nat) (hs : 4≤s) (p : Point) (hp : p∈fixedRooms.flatten) :
    projectedPos s (some (packIndex p))=none := by
  have hb:=of_decide_eq_true (List.all_eq_true.mp all_fixed_rooms_in_bounds _ hp)
  have hx : p.1≤80 := by omega
  have hy : p.2<25 := hb.2.2
  have hpt := pack_point_index p hx hy
  have hn : ¬packedTape s p := no_collision_all_sizes s hs p (List.mem_flatMap.mpr ⟨p,hp,by simp [withBoundary]⟩)
  simp [projectedPos,hpt,hn]

theorem stage_fixed_points (z : Stage) :
    (guardPoints z).1∈fixedRooms.flatten ∧ (guardPoints z).2∈fixedRooms.flatten ∧
    packPoint (ctrlIndex (stagePos z))∈fixedRooms.flatten ∧
    packPoint (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))∈fixedRooms.flatten := by
  cases z with
  | init _ =>
    exact (show (5,10)∈fixedRooms.flatten ∧ (3,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 1316)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 1316 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | carry _ =>
    exact (show (5,10)∈fixedRooms.flatten ∧ (1,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 981)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 981 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | scan _ =>
    exact (show (5,10)∈fixedRooms.flatten ∧ (1,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 996)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 996 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | cmp _ =>
    exact (show (3,11)∈fixedRooms.flatten ∧ (3,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 1006)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 1006 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | endTest _ =>
    exact (show (5,10)∈fixedRooms.flatten ∧ (1,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 799)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 799 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | choose _ =>
    exact (show (3,11)∈fixedRooms.flatten ∧ (3,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 812)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 812 then 13 else 7))∈fixedRooms.flatten from by native_decide)
  | done =>
    exact (show (3,11)∈fixedRooms.flatten ∧ (1,16)∈fixedRooms.flatten ∧ packPoint (ctrlIndex 1148)∈fixedRooms.flatten ∧
      packPoint (checkIndex (if phaseOf controller5 1148 then 13 else 7))∈fixedRooms.flatten from by native_decide)

theorem encoded_data_projection (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) :
    (dataProjection s (encodedStage s z)).pos =
      (((List.range (s-1)).map (fun j=>some (slotCoord s z (s-1-j))))++
        [none,some (slotCoord s z 0),none,none,none]).toArray := by
  have hf:=stage_fixed_points z
  have hd : (List.range (s-1)).map (fun j=>projectedPos s (some (packIndex (dataSlotPoint s (stageRing z) (s-1-j))))) =
      (List.range (s-1)).map (fun j=>some (slotCoord s z (s-1-j))) := by
    apply List.map_congr_left
    intro j hj
    exact stage_slot_projected s z hs hC hn _ (by omega)
  change ((encodedStage s z).pos.map (projectedPos s))=_
  simp only [encodedStage, List.map_append, List.map_cons,List.map_nil,List.map_toArray,List.map_map,Function.comp_def]
  rw [hd,fixed_projection_none s hs _ hf.1,fixed_projection_none s hs _ hf.2.1,
    fixed_projection_none s hs _ hf.2.2.1,fixed_projection_none s hs _ hf.2.2.2,
    stage_slot_projected s z hs hC hn 0 (by omega)]

theorem stage_data_lookup (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i : Nat) :
    (dataProjection s (encodedStage s z)).pos.getD i none=
    (if i<s-1 then some (slotCoord s z (s-1-i)) else if i=s then some (slotCoord s z 0) else none) := by
  rw [encoded_data_projection s z hs hC hn,arrayD_as_q,List.getElem?_toArray]
  by_cases hi : i<s-1
  · rw [if_pos hi,List.getElem?_append_left (by simpa using hi),List.getElem?_map,List.getElem?_range]
    all_goals simp [hi]
  · rw [if_neg hi,List.getElem?_append_right (by simpa using hi)]
    simp only [List.length_map,List.length_range]
    by_cases he : i=s
    · subst i
      rw [if_pos rfl,show s-(s-1)=1 by omega]; rfl
    · rw [if_neg he]
      have h : i-(s-1)=0 ∨ i-(s-1)=2 ∨ i-(s-1)=3 ∨ i-(s-1)=4 ∨ 5≤i-(s-1) := by omega
      rcases h with h|h|h|h|h
      all_goals try rw [h]; try rfl
      have heq : ([none,some (slotCoord s z 0),none,none,none] : List (Option Nat))[i-(s-1)]?=none :=
        List.getElem?_eq_none (by simp; omega)
      rw [heq]; rfl

theorem idx_of_member_injective (a b : Nat) (xs : List Nat) (ha : a∈xs) (hb : b∈xs)
    (h : xs.idxOf a=xs.idxOf b) : a=b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases h1 : x=a
    · subst a; by_cases h2 : x=b
      · exact h2
      · rw [List.idxOf_cons_self,List.idxOf_cons] at h
        have hb : (x==b)=false := by simp [h2]
        rw [hb] at h; simp at h
    · by_cases h2 : x=b
      · subst b
        rw [List.idxOf_cons,List.idxOf_cons_self] at h
        have hb : (x==a)=false := by simp [h1]
        rw [hb] at h; simp at h
      · rw [List.idxOf_cons,List.idxOf_cons] at h
        have h1' : (x==a)=false := by simp [h1]
        have h2' : (x==b)=false := by simp [h2]
        simp [h1',h2'] at h
        exact ih (List.mem_cons.mp ha |>.resolve_left (Ne.symm h1))
          (List.mem_cons.mp hb |>.resolve_left (Ne.symm h2)) h

theorem stage_slot_member (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (v : Nat) (hv : v<s) : v∈stageRing z := by
  apply (stage_ring_perm (s-1) z hC hn).mem_iff.mpr
  by_cases h : v=0
  · simp [h]
  · simp [startPerm]
    exact Or.inr ⟨v-1,by omega,by omega⟩

theorem stage_slot_inj (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z)
    (hn : z≠.done) (a b : Nat) (ha : a<s) (hb : b<s) (h : slotCoord s z a=slotCoord s z b) : a=b := by
  have hc : (stageRing z).idxOf a=(stageRing z).idxOf b := by
    unfold slotCoord dataCell at h
    omega
  exact idx_of_member_injective a b _ (stage_slot_member s z hs hC hn a ha)
    (stage_slot_member s z hs hC hn b hb) hc

theorem stage_data_unique (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i j p : Nat)
    (hi : (dataProjection s (encodedStage s z)).pos.getD i none=some p)
    (hj : (dataProjection s (encodedStage s z)).pos.getD j none=some p) : i=j := by
  rw [stage_data_lookup s z hs hC hn] at hi hj
  split at hi <;> split at hj <;> simp_all
  · rename_i hi' hj'
    have h := stage_slot_inj s z hs hC hn (s-1-i) (s-1-j) (by omega) (by omega) (hi.trans hj.symm)
    omega
  · have h := stage_slot_inj s z hs hC hn (s-1-i) 0 (by omega) (by omega) (hi.trans hj.2.symm)
    omega
  · have h := stage_slot_inj s z hs hC hn 0 (s-1-j) (by omega) (by omega) (hi.2.trans hj.symm)
    omega

theorem stage_data_even (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i p : Nat)
    (h : (dataProjection s (encodedStage s z)).pos.getD i none=some p) :
    ∃ x, 2≤x ∧ x≤2*s ∧ x%2=0 ∧ p=dataCell s x 3 := by
  rw [stage_data_lookup s z hs hC hn] at h
  split at h
  · simp at h
    have hv:=stage_slot_packed s z hs hC hn (s-1-i) (by omega)
    dsimp only at hv
    exact ⟨_,hv.1,hv.2.1,hv.2.2.1,h.symm⟩
  · split at h
    · simp at h
      have hv:=stage_slot_packed s z hs hC hn 0 (by omega)
      dsimp only at hv
      exact ⟨_,hv.1,hv.2.1,hv.2.2.1,h.symm⟩
    · simp at h

theorem stage_data_interior (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) :
    interiorExterior s (dataProjection s (encodedStage s z)).pos := by
  intro p hp
  obtain ⟨i,hi⟩:=Array.mem_iff_getElem?.mp hp
  have he : (dataProjection s (encodedStage s z)).pos.getD i none=some p := by simp [arrayD_as_q,hi]
  obtain ⟨x,hx,hx',_,rfl⟩:=stage_data_even s z hs hC hn i p he
  have hW : x<dataWidth s := by unfold dataWidth; omega
  rw [data_cell_row _ _ _ hW,data_cell_col _ _ _ hW]
  omega

theorem stage_data_down (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i p : Nat)
    (h : (dataProjection s (encodedStage s z)).pos.getD i none=some p) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s (encodedStage s z)) .down=
      some (dataProjection s (encodedStage s z)) := by
  have hi : i<(dataProjection s (encodedStage s z)).pos.size := (Array.getElem?_eq_some_iff.mp (getD_some h)).1
  obtain ⟨x,hx,hx',he,rfl⟩:=stage_data_even s z hs hC hn i p h
  exact actual_down_at_index_sparse s hs _ i x hi ⟨hx,hx'⟩ he rfl h (stage_data_interior s z hs hC hn)
    (fun j hj h' => hj ((stage_data_unique s z hs hC hn i j _ h h').symm))

theorem encoded_live (s : Nat) (hs : 4≤s) (z : Stage) : living (encodedStage s z)=s+4 := by
  simp [living,encodedStage,←List.countP_eq_length_filter,List.countP_map,Function.comp_def]
  omega

theorem encoded_data_live (s : Nat) (hs : 4≤s) (z : Stage) (hC : StageConsistent (s-1) z) (hn : z≠.done) :
    living (dataProjection s (encodedStage s z))=s := by
  simp [living,encoded_data_projection s z hs hC hn,←List.countP_eq_length_filter,List.countP_map,Function.comp_def]
  omega

theorem actual_data_same_from_project (s : Nat) (hs : 4≤s) (st : State)
    (i p : Nat) (d : Dir) (hpos : st.pos.getD i none=some p)
    (hp : packedTape s (packPoint p)) (hb : st.turn<16)
    (hdLive : 4≤living (dataProjection s st))
    (hphase : phase (tapeBoard s) i ((actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1) []
      (dataProjection s st) d=some (dataProjection s st)) :
    phase (actualPackA s) i ((actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1) []
      st (rotateDir d)=some st := by
  let K:=(actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1
  have hR : Located (fun q=>packedTape s (packPoint q)) st i := by
    intro q hq; change st.pos.getD i none=some p at hpos
    have hh:=Option.some.inj (hpos.symm.trans hq); simpa [←hh] using hp
  have hi : i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpos)).1
  have hle : living (dataProjection s st)≤living st := by
    simp only [living,dataProjection,Array.toList_map,←List.countP_eq_length_filter,List.countP_map]
    apply List.countP_mono_left
    intro v hv h
    cases v <;> simp_all
  have hA : lost (actualPackA s) st=false := by
    simp [lost,actualPackA]; omega
  have hL : lost (tapeBoard s) (dataProjection s st)=false := by
    simp [lost,tapeBoard]; omega
  have hlocal : (dataProjection s st).pos.getD i none=some (dataDecode s p) := by
    rw [data_projection_lookup,hpos]; simp [projectedPos,hp]
  obtain ⟨t,ht,he,hother,hgate⟩:=actual_data_phase_result s i K hs st (dataProjection s st) d hR hi hb hA hL hphase
  have hred : t.red=st.red := show (dataProjection s t).red=(dataProjection s st).red from congrArg State.red he
  have hsize:=phase_size ht
  have hb' : t.turn<16 := phase_turn_bound _ _ _ _ _ _ _ hb ht
  have hturn : t.turn=st.turn := gateVector_ext (actualPackA s) t st hb' hb hred hgate
  have hpos' : t.pos.getD i none=some p := by
    have hlookup:=congrArg (fun a : State => a.pos.getD i none) he
    change (dataProjection s t).pos.getD i none=(dataProjection s st).pos.getD i none at hlookup
    rw [data_projection_lookup,hlocal] at hlookup
    cases hq : t.pos.getD i none with
    | none => simp [hq,projectedPos] at hlookup
    | some q =>
      have hqR := phase_preserves_region _ _ (packed_tape_closed s hs) i K [] st t (rotateDir d) ht i hR q hq
      simp [hq,projectedPos,hqR] at hlookup
      have hqeq := data_decode_injective s q p hs hqR hp hlookup
      exact congrArg some hqeq
  have harray : t.pos=st.pos := by
    apply Array.ext hsize
    intro j hj hk
    have hget : t.pos.getD j none=st.pos.getD j none := by
      by_cases h : j=i
      · subst j; rw [hpos',hpos]
      · exact hother j h
    simpa [Array.getD,hj,hk] using hget
  have hEq : t=st := state_ext harray hred hturn
  exact ht.trans (congrArg some hEq)

theorem actual_data_down_geometry (s : Nat) (hs : 4≤s) (st : State)
    (i p x : Nat) (hpos : st.pos.getD i none=some p)
    (hp : packedTape s (packPoint p)) (hb : st.turn<16)
    (hdLive : 4≤living (dataProjection s st))
    (hx : 1≤x∧x≤2*s+1) (he : x%2=0)
    (hdecode : dataDecode s p=dataCell s x 3)
    (hE : interiorExterior s (dataProjection s st).pos)
    (hN : ∀ j, j≠i → (dataProjection s st).pos.getD j none≠some (dataCell s x 3)) :
    phase (actualPackA s) i ((actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1) []
      st (rotateDir .down)=some st := by
  let K:=(actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1
  have hi : i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpos)).1
  have hlocal : (dataProjection s st).pos.getD i none=some (dataDecode s p) := by
    rw [data_projection_lookup,hpos]; simp [projectedPos,hp]
  have hfuel : (tapeBoard s).grid.size*8+1≤K := by
    have hg : (actualPackA s).gates.length=4 := rfl
    simp [K,tapeBoard,actual_grid_size,packHeight,hg]; omega
  have hpx : dataDecode s p=dataCell s x 3 := hdecode
  rw [hpx] at hlocal
  have hiL : i<(dataProjection s st).pos.size := by simpa [dataProjection] using hi
  have hdown := actual_down_at_index_sparse s hs _ i x hiL (by omega) he rfl hlocal hE hN
  have hphase := phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hdown
  exact actual_data_same_from_project s hs st i p .down hpos hp hb hdLive hphase

theorem actual_data_down_same (s : Nat) (z : Stage) (hs : 4≤s) (st : State)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i p : Nat)
    (hpos : st.pos.getD i none=some p)
    (hp : packedTape s (packPoint p)) (hb : st.turn<16)
    (hD : (dataProjection s st).pos=(dataProjection s (encodedStage s z)).pos) :
    phase (actualPackA s) i ((actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1) []
      st (rotateDir .down)=some st := by
  have hdLive : 4≤living (dataProjection s st) := by
    have hEq : living (dataProjection s st)=s := by
      simp only [living,hD]
      exact encoded_data_live s hs z hC hn
    omega
  have hlocal : (dataProjection s st).pos.getD i none=some (dataDecode s p) := by
    rw [data_projection_lookup,hpos]; simp [projectedPos,hp]
  have hloc' : (dataProjection s (encodedStage s z)).pos.getD i none=some (dataDecode s p) := by rw [←hD]; exact hlocal
  obtain ⟨x,hx,hx',he,hpx⟩:=stage_data_even s z hs hC hn i _ hloc'
  have hE : interiorExterior s (dataProjection s st).pos := by rw [hD]; exact stage_data_interior s z hs hC hn
  have hN : ∀ j, j≠i → (dataProjection s st).pos.getD j none≠some (dataCell s x 3) := by
    intro j hj h
    rw [hD] at h
    rw [←hpx] at h
    exact hj ((stage_data_unique s z hs hC hn i j _ hloc' h).symm)
  exact actual_data_down_geometry s hs st i p x hpos hp hb hdLive (by omega) he hpx hE hN

theorem actual_stage_data_down (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (i p : Nat)
    (hpos : (encodedStage s z).pos.getD i none=some p)
    (hp : packedTape s (packPoint p)) :
    phase (actualPackA s) i ((actualPackA s).grid.size*8*2^(actualPackA s).gates.length+1) []
      (encodedStage s z) (rotateDir .down)=some (encodedStage s z) :=
  actual_data_down_same s z hs _ hC hn i p hpos hp (encoded_turn s z) rfl

-- Unlike position-only controller projection, this result retains the
-- exact shared red and gate bits returned by a fixed guard's phase.
theorem actual_fixed_solo_result (s j p : Nat) (hs : 4≤s) (hj : j<fixedNumber)
    (st u : State) (d : Dir) (hO : Owner s st) (hL : lost (actualPackA s) st=false)
    (hp : packPoint p∈fixedRoomAt j) (hpos : st.pos.getD (requiredIndex s j) none=some p)
    (h : phase (goalFree (actualPackA 4)) 0 (actualFuel s) [] (singleAt p st.red st.turn) (rotateDir d)=some u) :
    ∃ t, phase (actualPackA s) (requiredIndex s j) (actualFuel s) [] st (rotateDir d)=some t ∧
      t.pos.getD (requiredIndex s j) none=u.pos.getD 0 none ∧ t.red=u.red ∧ t.turn=u.turn ∧
      (∀ k, k≠requiredIndex s j → t.pos.getD k none=st.pos.getD k none) := by
  let i:=requiredIndex s j
  have hi : i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpos)).1
  let extra:=(focusSwap st i).pos.toList.tail.toArray
  have hsplit:=focus_single_split st i p hi hpos
  have hsize : i<(augment (singleAt p st.red st.turn) extra).pos.size := by rw [←hsplit,focus_size]; exact hi
  have hlose : lost (actualPackA s) (augment (singleAt p st.red st.turn) extra)=false := by
    rw [←hsplit]
    simpa [lost,focus_living st i hi] using hL
  have he : fixedExterior s j extra := by
    apply fixed_exterior_from_owners s hs j hj
    intro q hq
    obtain ⟨k,hki,hk⟩:=focus_extra_origin st i q hi hq
    rcases hO k q hk with hT|⟨l,hL,hR,hEq⟩
    · exact Or.inl hT
    · refine Or.inr ⟨l,hL,?_,hR⟩
      intro he; subst l; exact hki hEq
  have hR : Located (fun q=>packPoint q∈fixedRoomAt j) (singleAt p st.red st.turn) 0 := by
    intro q hq; simp [singleAt] at hq; subst q; exact hp
  have hf:=actual_fixed_frame s hs j hj (singleAt p st.red st.turn) extra 0 (actualFuel s)
    (rotateDir d) [] (by simp [singleAt]) hR he hlose
  rw [h] at hf
  have hh:=focus_phase (actualPackA s) (augment (singleAt p st.red st.turn) extra) i (actualFuel s) (rotateDir d) [] hsize
  rw [hf,←hsplit,focus_involution st i hi] at hh
  let t:=focusSwap (augment u extra) i
  have ht : phase (actualPackA s) i (actualFuel s) [] st (rotateDir d)=some t := hh
  have hu : u.pos.size=1 := by simpa [singleAt] using phase_size h
  have hti : i<(augment u extra).pos.size := by
    have ht' := phase_size ht
    simpa [t,focus_size] using (show i<t.pos.size by omega)
  have hget : t.pos.getD i none=u.pos.getD 0 none := by
    rw [focus_lookup _ _ hti,append_lookup _ _ _ (by omega : 0<u.pos.size)]
  exact ⟨t,ht,hget,rfl,rfl,fun k hk=>phase_other_index _ _ _ _ _ _ _ _ (Ne.symm hk) ht⟩

-- The required four entities are located in their own rooms, never in the
-- nearby data window. This stronger identity invariant is preserved by the
-- full original rules, even when a guard dies.
theorem stage_rooms_exact (z : Stage) :
    (guardPoints z).1∈fixedRoomAt 2 ∧ (guardPoints z).2∈fixedRoomAt 1 ∧
    packPoint (ctrlIndex (stagePos z))∈fixedRoomAt 0 ∧
    packPoint (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))∈fixedRoomAt 3 := by
  cases z with
  | init _ =>
    exact (show (5,10)∈fixedRoomAt 2 ∧ (3,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 1316)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 1316 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | carry _ =>
    exact (show (5,10)∈fixedRoomAt 2 ∧ (1,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 981)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 981 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | scan _ =>
    exact (show (5,10)∈fixedRoomAt 2 ∧ (1,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 996)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 996 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | cmp _ =>
    exact (show (3,11)∈fixedRoomAt 2 ∧ (3,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 1006)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 1006 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | endTest _ =>
    exact (show (5,10)∈fixedRoomAt 2 ∧ (1,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 799)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 799 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | choose _ =>
    exact (show (3,11)∈fixedRoomAt 2 ∧ (3,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 812)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 812 then 13 else 7))∈fixedRoomAt 3 from by native_decide)
  | done =>
    exact (show (3,11)∈fixedRoomAt 2 ∧ (1,16)∈fixedRoomAt 1 ∧ packPoint (ctrlIndex 1148)∈fixedRoomAt 0 ∧
      packPoint (checkIndex (if phaseOf controller5 1148 then 13 else 7))∈fixedRoomAt 3 from by native_decide)

theorem encoded_owner (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) : Owner s (encodedStage s z) := by
  intro i p h
  have hf:=stage_rooms_exact z
  simp only [encodedStage,arrayD_as_q,List.getElem?_toArray,List.getElem?_map,List.map_map,Function.comp_def] at h
  by_cases hi : i<s-1
  · rw [List.getElem?_append_left (by simpa using hi),List.getElem?_map,List.getElem?_range] at h
    all_goals try exact hi
    simp [hi] at h
    subst p
    exact Or.inl (stage_slot_packed s z hs hC hn (s-1-i) (by omega)).2.2.2.1
  · rw [List.getElem?_append_right (by simpa using hi)] at h
    simp only [List.length_map,List.length_range] at h
    have hi' : i-(s-1)<5 := by
      by_cases hh : i-(s-1)<5
      · exact hh
      · have hnone : ([(guardPoints z).1,dataSlotPoint s (stageRing z) 0,(guardPoints z).2,
              packPoint (ctrlIndex (stagePos z)),packPoint (checkIndex (if phaseOf controller5 (stagePos z) then 13 else 7))] : List Point)[i-(s-1)]?=none :=
              List.getElem?_eq_none (by simp; omega)
        rw [hnone] at h; contradiction
    have hh : i-(s-1)=0 ∨ i-(s-1)=1 ∨ i-(s-1)=2 ∨ i-(s-1)=3 ∨ i-(s-1)=4 := by omega
    rcases hh with hh|hh|hh|hh|hh <;> rw [hh] at h <;> simp at h <;> subst p
    · right; refine ⟨2,by decide,?_,by simp [requiredIndex]; omega⟩
      have hb:=of_decide_eq_true (List.all_eq_true.mp all_fixed_rooms_in_bounds _ (fixed_room_mem_flatten 2 (by decide) _ hf.1))
      simpa [pack_point_index _ (by omega : (guardPoints z).1.1≤80) hb.2.2] using hf.1
    · exact Or.inl (stage_slot_packed s z hs hC hn 0 (by omega)).2.2.2.1
    · right; refine ⟨1,by decide,?_,by simp [requiredIndex]; omega⟩
      have hb:=of_decide_eq_true (List.all_eq_true.mp all_fixed_rooms_in_bounds _ (fixed_room_mem_flatten 1 (by decide) _ hf.2.1))
      simpa [pack_point_index _ (by omega : (guardPoints z).2.1≤80) hb.2.2] using hf.2.1
    · right; refine ⟨0,by decide,?_,by simp [requiredIndex]; omega⟩
      simpa [pack_index_point] using hf.2.2.1
    · right; refine ⟨3,by decide,?_,by simp [requiredIndex]; omega⟩
      simpa [pack_index_point] using hf.2.2.2

end Bobbies
