import Bobbies.CompareMotion
namespace Bobbies

def compareNear (x : Nat) : Bool := x≤4
def compareRow (d : Dir) (done : Bool) (x : Nat) : Nat :=
  if compareNear x then (if (d==.up)==done then 2 else 3) else 3

def slotPattern (s : Nat) (f : Nat→Option Nat) (point : Bool→Nat→Nat) (cut : Nat) (st : State) : Prop :=
  ∀ i,(dataProjection s st).pos.getD i none=(f i).map (fun x=>point (decide (i<cut)) x)

def comparePattern (s : Nat) (f : Nat→Option Nat) (d : Dir) (cut : Nat) (st : State) : Prop :=
  slotPattern s f (fun done x=>dataCell s x (compareRow d done x)) cut st

theorem compare_row_col (s x : Nat) (hx : 1≤x∧x≤2*s+1) (d : Dir) (done : Bool) :
    dataCell s x (compareRow d done x)%dataWidth s=x := by
  exact data_cell_col s x _ (by unfold dataWidth; omega)

theorem comparison_unique_column (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (cut : Nat) (st : State)
    (hV:ringValid s f) (hP:comparePattern s f d cut st) (i x : Nat) (hx:f i=some x)
    (j q : Nat) (hji:j≠i) (hq:(dataProjection s st).pos.getD j none=some q) :
    q%dataWidth s≠x := by
  rw [hP j] at hq
  obtain ⟨y,hy,rfl⟩:=Option.map_eq_some'.mp hq
  rw [compare_row_col s y (hV.1 j y hy)]
  intro he
  subst y
  exact hji (hV.2.1 j i x x hy hx rfl)

theorem comparison_near_free (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (st : State)
    (hV:ringValid s f) (i x : Nat) (hP:comparePattern s f d i st) (hx:f i=some x)
    (hd:d=.up∨d=.down) (hn:x≤4) :
    some (dataCell s x (compareRow d true x))∉(dataProjection s st).pos := by
  intro hm
  obtain ⟨j,hj⟩:=Array.mem_iff_getElem?.mp hm
  have hq : (dataProjection s st).pos.getD j none=some (dataCell s x (compareRow d true x)) := by simp [arrayD_as_q,hj]
  by_cases he:j=i
  · subst j
    rw [hP i,hx] at hq
    simp [compareRow,compareNear,hn] at hq
    have hh : dataCell s x 2≠dataCell s x 3 := by
      unfold dataCell; have hp:=data_width_pos s; omega
    rcases hd with rfl|rfl <;> simp_all [show (Dir.up==Dir.up)=true from rfl,show (Dir.down==Dir.up)=false from rfl]
  · have hc:=comparison_unique_column s hs f d i st hV hP i x hx j _ he hq
    exact hc (compare_row_col s x (hV.1 i x hx) d true)


def compareColor (d : Dir) (x : Nat) (r : Bool) : Bool :=
  if d=.up ∧ x≤4 then buttonValue x else r

def slotDataUpdate (point : Bool→Nat→Nat) (color : Nat→Bool→Bool) (i x : Nat) (st : State) : State :=
  ⟨st.pos.set! i (some (point true x)),color x st.red,st.turn⟩

def compareDataUpdate (s : Nat) (d : Dir) (i x : Nat) (st : State) : State :=
  slotDataUpdate (fun done x=>dataCell s x (compareRow d done x)) (compareColor d) i x st

theorem comparison_projected_phase (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (st : State) (i x : Nat) (hV:ringValid s f) (hP:comparePattern s f d i st) (hx:f i=some x)
    (hEven:evenColumns f) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d =
      some (compareDataUpdate s d i x (dataProjection s st)) := by
  have hxR:=hV.1 i x hx
  have hE:=hEven i x hx
  have hpos : (dataProjection s st).pos.getD i none=some (dataCell s x (compareRow d false x)) := by
    rw [hP i,hx]; simp
  have hi : i<(dataProjection s st).pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpos)).1
  by_cases hn:x≤4
  · have hnear : x=2∨x=4 := by omega
    have hfree:=comparison_near_free s hs f d st hV i x hP hx hd hn
    rcases hd with rfl|rfl
    · have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by
        simpa [compareRow,compareNear,hn,show (Dir.up==Dir.up)=true from rfl] using hpos
      have hfree' : some (dataCell s x 2)∉(dataProjection s st).pos := by
        simpa [compareRow,compareNear,hn,show (Dir.up==Dir.up)=true from rfl] using hfree
      have h:=comparison_data_up s x i ((tapeBoard s).grid.size*8) hs hnear _ hpos' hfree' rfl
      simpa [compareDataUpdate,slotDataUpdate,compareRow,compareNear,compareColor,hn,show (Dir.up==Dir.up)=true from rfl] using h
    · have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s x 2) := by
        simpa [compareRow,compareNear,hn,show (Dir.down==Dir.up)=false from rfl] using hpos
      have hfree' : some (dataCell s x 3)∉(dataProjection s st).pos := by
        simpa [compareRow,compareNear,hn,show (Dir.down==Dir.up)=false from rfl] using hfree
      have h:=comparison_data_down s x i ((tapeBoard s).grid.size*8) hs hnear _ hpos' hfree' rfl
      simpa [compareDataUpdate,slotDataUpdate,compareRow,compareNear,compareColor,hn,show (Dir.down==Dir.up)=false from rfl] using h
  · have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by simpa [compareRow,compareNear,hn] using hpos
    have hsame:=comparison_far_same s x i hs (by omega) _ d hd hi rfl hpos'
      (fun j q hj hq=>comparison_unique_column s hs f d i st hV hP i x hx j q hj hq)
    rw [hsame]
    congr
    have ha : ((dataProjection s st).pos.set! i (some (dataCell s x 3)))=(dataProjection s st).pos := by
      apply Array.ext (by simp [Array.set!])
      intro j hj hk
      by_cases he:j=i
      · subst j; simpa [Array.set!,Array.getD,hi] using hpos'.symm
      · simp [Array.set!,Array.getElem_setIfInBounds_ne hk (Ne.symm he)]
    change dataProjection s st=compareDataUpdate s d i x (dataProjection s st)
    refine state_ext ?_ ?_ rfl
    · simpa only [compareDataUpdate,slotDataUpdate,compareRow,compareNear,hn,if_false] using ha.symm
    · simp [compareDataUpdate,slotDataUpdate,compareColor,hn]


theorem slot_pattern_next (s : Nat) (f : Nat→Option Nat) (point : Bool→Nat→Nat) (color : Nat→Bool→Bool) (st t : State) (i x : Nat)
    (hP:slotPattern s f point i st) (hx:f i=some x)
    (h : dataProjection s t=slotDataUpdate point color i x (dataProjection s st)) :
    slotPattern s f point (i+1) t := by
  have hp : (dataProjection s st).pos.getD i none=some (point false x) := by rw [hP i,hx]; simp
  have hi : i<(dataProjection s st).pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hp)).1
  intro j
  rw [h]
  by_cases he:j=i
  · subst j; simp [slotDataUpdate,arrayD_as_q,Array.set!,Array.getElem?_setIfInBounds,hi,hx]
  · have hh : (j<i)=(j<i+1) := propext ⟨by omega,by omega⟩
    simp only [slotDataUpdate,arrayD_as_q,Array.set!,Array.getElem?_setIfInBounds,Ne.symm he,if_false]
    rw [←arrayD_as_q,hP j]
    by_cases hj:j<i
    · simp [hj,show j<i+1 by omega]
    · simp [hj,show ¬j<i+1 by omega]

def recolor (v : State) (r : Bool) : State := ⟨v.pos,r,if r then 15 else 0⟩
def normalizedGates (st : State) : Prop := st.turn=(if st.red then 15 else 0)

theorem slot_data_tick (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (point : Bool→Nat→Nat) (color : Nat→Bool→Bool)
    (st : State) (i x : Nat) (hF:ringFixedClear s f)
    (hP:slotPattern s f point i st) (hx:f i=some x)
    (hO:Owner s st) (hN:normalizedGates st)
    (hLive:4≤living (dataProjection s st))
    (hPhase : phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d =
      some (slotDataUpdate point color i x (dataProjection s st))) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [i] st=some t ∧
      fixedView s t=recolor (fixedView s st) (color x st.red) ∧
      slotPattern s f point (i+1) t ∧ Owner s t ∧ normalizedGates t ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
  have hLoc : (dataProjection s st).pos.getD i none=some (point false x) := by rw [hP i,hx]; simp
  have hi : i<st.pos.size := by
    have hh := (Array.getElem?_eq_some_iff.mp (getD_some hLoc)).1
    simpa [dataProjection] using hh
  obtain ⟨p,hp,hpR,hdecode⟩ : ∃ p, st.pos.getD i none=some p ∧ packedTape s (packPoint p) ∧ dataDecode s p=point false x := by
    rw [data_projection_lookup] at hLoc
    cases he : st.pos.getD i none with
    | none => simp [he,projectedPos] at hLoc
    | some p =>
      by_cases hR : packedTape s (packPoint p)
      · exact ⟨p,rfl,hR,by simpa [he,projectedPos,hR] using hLoc⟩
      · simp [he,projectedPos,hR] at hLoc
  have hR : Located (fun q=>packedTape s (packPoint q)) st i := by
    intro q hq; have h:=Option.some.inj (hp.symm.trans hq); simpa [←h] using hpR
  have hb : st.turn<16 := by unfold normalizedGates at hN; rw [hN]; split <;> decide
  have hlo : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  have hll : lost (tapeBoard s) (dataProjection s st)=false := by simp [lost,tapeBoard]; omega
  have hLoc' : i<(dataProjection s st).pos.size := by simpa [dataProjection] using hi
  have hh:=hPhase
  have hfuel : (tapeBoard s).grid.size*8+1≤actualFuel s := by
    have hg : (actualPackA s).gates.length=4 := rfl
    simp [actualFuel,tapeBoard,actual_grid_size,packHeight,hg]; omega
  have hh':=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hh
  obtain ⟨t,ht,hproj,hother,hgate⟩:=actual_data_phase_result s i (actualFuel s) hs st _ d hR hi hb hlo hll hh'
  have hred : t.red=color x st.red := by
    have h:=congrArg State.red hproj
    exact h
  have hb' : t.turn<16 := phase_turn_bound _ _ _ _ _ _ _ hb ht
  have hN' : normalizedGates t := by
    unfold normalizedGates at hN ⊢
    have hGate : ∀ g,g<4→relativeGate t g=relativeGate (recolor (fixedView s st) t.red) g := by
      intro g hg
      rw [hgate g hg]
      unfold relativeGate recolor
      -- all four bits have the same phase in a normalized boundary
      rw [hN]
      have hh:g=0∨g=1∨g=2∨g=3 := by omega
      rcases hh with rfl|rfl|rfl|rfl <;> cases hr:st.red <;> cases ht:t.red <;> simp [hr,ht,fixedView]
      all_goals decide
    have hB : (recolor (fixedView s st) t.red).turn<16 := by simp [recolor]; split <;> decide
    exact gateVector_ext (actualPackA s) t _ hb' hB rfl hGate
  have hsize:=phase_size ht
  have hO':=owner_phase s hs st t _ _ _ _ hO ht
  have hview : fixedView s t=recolor (fixedView s st) (color x st.red) := by
    refine state_ext ?_ (by exact hred) ?_
    · apply Array.ext (by simp [fixedView,recolor])
      intro j hj hk
      have hj' : j<4 := by simpa [fixedView] using hj
      have hne : requiredIndex s j≠i := by
        intro he; have h:=hF j hj'; rw [he,hx] at h; exact Option.noConfusion h
      have hh:=hother (requiredIndex s j) hne
      rw [←fixedView_lookup s t j hj',←fixedView_lookup s st j hj'] at hh
      have hk' : j<(fixedView s st).pos.size := by simpa [fixedView] using hj'
      simpa [Array.getD,hj,hk,hk',recolor] using hh
    · unfold normalizedGates at hN'; simpa [fixedView,recolor,hred] using hN'
  have hLive' : living (dataProjection s t)=living (dataProjection s st) := by
    rw [hproj]
    exact living_move _ i _ _ hLoc' hLoc
  exact ⟨t,by simp [serial,hlo,hp,ht],hview,slot_pattern_next s f point color st t i x hP hx hproj,hO',hN',hsize,hLive'⟩

theorem comparison_data_tick (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (st : State) (i x : Nat) (hV:ringValid s f) (hF:ringFixedClear s f)
    (hP:comparePattern s f d i st) (hx:f i=some x)
    (hEven:evenColumns f) (hO:Owner s st) (hN:normalizedGates st)
    (hLive:4≤living (dataProjection s st)) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [i] st=some t ∧
      fixedView s t=recolor (fixedView s st) (compareColor d x st.red) ∧
      comparePattern s f d (i+1) t ∧ Owner s t ∧ normalizedGates t ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) :=
  slot_data_tick s hs f d (fun done x=>dataCell s x (compareRow d done x)) (compareColor d)
    st i x hF hP hx hO hN hLive (comparison_projected_phase s hs f d hd st i x hV hP hx hEven)

def slotColors (f : Nat→Option Nat) (color : Nat→Bool→Bool) (is : List Nat) (r : Bool) : Bool :=
  is.foldl (fun b i=>match f i with | none=>b | some x=>color x b) r

theorem slot_data_prefix (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (point : Bool→Nat→Nat) (color : Nat→Bool→Bool)
    (a count : Nat) (st : State) (hF:ringFixedClear s f)
    (hP:slotPattern s f point a st) (hO:Owner s st) (hN:normalizedGates st)
    (hLive:4≤living (dataProjection s st))
    (hPhase : ∀ st i x, slotPattern s f point i st → f i=some x →
      phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d =
        some (slotDataUpdate point color i x (dataProjection s st)))
    (hactive:∀ i,a≤i→i<a+count→∃ x,f i=some x) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range' a count) st=some t ∧
      fixedView s t=recolor (fixedView s st) (slotColors f color (List.range' a count) st.red) ∧
      slotPattern s f point (a+count) t ∧ Owner s t ∧ normalizedGates t ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
  induction count generalizing a st with
  | zero =>
    refine ⟨st,rfl,?_,by simpa using hP,hO,hN,rfl,rfl⟩
    refine state_ext rfl rfl ?_
    exact hN
  | succ n ih =>
    obtain ⟨x,hx⟩:=hactive a (by omega) (by omega)
    obtain ⟨u,hu,hFu,hPu,hOu,hNu,hsu,hLu⟩:=slot_data_tick s hs f d point color st a x hF hP hx hO hN hLive (hPhase st a x hP hx)
    obtain ⟨t,ht,hFt,hPt,hOt,hNt,hst,hLt⟩:=ih (a+1) u hPu hOu hNu (by rw [hLu]; exact hLive)
      (fun i hi hi' => hactive i (by omega) (by omega))
    have hh : a+(n+1)=a+1+n := by omega
    refine ⟨t,?_,?_,hh.symm ▸ hPt,hOt,hNt,hst.trans hsu,hLt.trans hLu⟩
    · rw [List.range'_succ]
      change serial (actualPackA s) (rotateDir d) (actualFuel s) ([a]++List.range' (a+1) n) st=some t
      rw [serial_split,hu]
      exact ht
    · have hr : u.red=color x st.red := congrArg State.red hFu
      rw [hFt,hFu,hr,List.range'_succ]
      simp [slotColors,hx,recolor]

def compareColors (f : Nat→Option Nat) (d : Dir) (is : List Nat) (r : Bool) : Bool :=
  slotColors f (compareColor d) is r

theorem comparison_data_prefix (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (a count : Nat) (st : State) (hV:ringValid s f) (hF:ringFixedClear s f)
    (hP:comparePattern s f d a st) (hEven:evenColumns f) (hO:Owner s st) (hN:normalizedGates st)
    (hLive:4≤living (dataProjection s st)) (hactive:∀ i,a≤i→i<a+count→∃ x,f i=some x) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range' a count) st=some t ∧
      fixedView s t=recolor (fixedView s st) (compareColors f d (List.range' a count) st.red) ∧
      comparePattern s f d (a+count) t ∧ Owner s t ∧ normalizedGates t ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) :=
  slot_data_prefix s hs f d (fun done x=>dataCell s x (compareRow d done x)) (compareColor d)
    a count st hF hP hO hN hLive (fun st i x hP hx=>comparison_projected_phase s hs f d hd st i x hV hP hx hEven) hactive

theorem slot_pattern_empty_step (s : Nat) (f : Nat→Option Nat) (point : Bool→Nat→Nat) (i : Nat) (st : State)
    (hP : slotPattern s f point i st) (hF : f i=none) : slotPattern s f point (i+1) st := by
  intro j; rw [hP j]
  by_cases he:j=i
  · subst j; simp [hF]
  · by_cases hj:j<i
    · simp [hj,show j<i+1 by omega]
    · simp [hj,show ¬j<i+1 by omega]

theorem slot_fixed_tick (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (j : Nat) (hj:j<4)
    (st v : State) (d : Dir) (point : Bool→Nat→Nat) (hF:ringFixedClear s f) (hP:slotPattern s f point (requiredIndex s j) st)
    (hO:Owner s st) (hb:st.turn<16) (hLive:4≤living (dataProjection s st))
    (h:fixedTick (fixedView s st) j d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [requiredIndex s j] st=some t ∧
      fixedView s t=v ∧ slotPattern s f point (requiredIndex s j+1) t ∧ Owner s t ∧
      t.turn<16 ∧ t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
  have hL : lost (actualPackA s) st=false := by have hh:=projection_le_live s st; simp [lost,actualPackA]; omega
  have hR : Located (fun q=>packPoint q∈fixedRoomAt j) st (requiredIndex s j) := by
    intro p hp
    have hdata:=hP (requiredIndex s j)
    rw [hF j hj,data_projection_lookup,hp] at hdata
    rcases hO _ p hp with h|⟨k,hk,hkR,he⟩
    · simp [projectedPos,h] at hdata
    · have hkj:=required_index_injective s j k hs hj hk he
      simpa [←hkj] using hkR
  obtain ⟨t,ht,hview,hO',hb',hD⟩:=fixed_tick_general s hs st v hO hb hL j hj hR d h
  have hP' : slotPattern s f point (requiredIndex s j) t := by intro i; rw [hD]; exact hP i
  have hP'' := slot_pattern_empty_step s f point (requiredIndex s j) t hP' (hF j hj)
  have hLive' : living (dataProjection s t)=living (dataProjection s st) := by simp only [living,hD]
  exact ⟨t,ht,hview,hP'',hO',hb',serial_size ht,hLive'⟩

theorem compare_fixed_tick (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (j : Nat) (hj:j<4)
    (st v : State) (d : Dir) (hF:ringFixedClear s f) (hP:comparePattern s f d (requiredIndex s j) st)
    (hO:Owner s st) (hb:st.turn<16) (hLive:4≤living (dataProjection s st))
    (h:fixedTick (fixedView s st) j d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [requiredIndex s j] st=some t ∧
      fixedView s t=v ∧ comparePattern s f d (requiredIndex s j+1) t ∧ Owner s t ∧
      t.turn<16 ∧ t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) :=
  slot_fixed_tick s hs f j hj st v d (fun done x=>dataCell s x (compareRow d done x)) hF hP hO hb hLive h

theorem comparison_passive_tick (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (st : State) (i x : Nat) (hV:ringValid s f) (hP:comparePattern s f d i st) (hx:f i=some x)
    (hxF:4<x) (hEven:evenColumns f) (hb:st.turn<16) (hLive:4≤living (dataProjection s st)) :
    serial (actualPackA s) (rotateDir d) (actualFuel s) [i] st=some st ∧
      comparePattern s f d (i+1) st := by
  have hLoc : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by
    rw [hP i,hx]; simp [compareRow,compareNear,show ¬x≤4 by omega]
  have hi : i<st.pos.size := by
    have hh := (Array.getElem?_eq_some_iff.mp (getD_some hLoc)).1
    simpa [dataProjection] using hh
  obtain ⟨p,hp,hpR,hdecode⟩ : ∃ p, st.pos.getD i none=some p ∧ packedTape s (packPoint p) ∧ dataDecode s p=dataCell s x 3 := by
    rw [data_projection_lookup] at hLoc
    cases he : st.pos.getD i none with
    | none => simp [he,projectedPos] at hLoc
    | some p =>
      by_cases hR : packedTape s (packPoint p)
      · exact ⟨p,rfl,hR,by simpa [he,projectedPos,hR] using hLoc⟩
      · simp [he,projectedPos,hR] at hLoc
  have hlo : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  have hxR:=hV.1 i x hx
  have he:=hEven i x hx
  have hi' : i<(dataProjection s st).pos.size := by simpa [dataProjection] using hi
  have hh:=comparison_far_same s x i hs (by omega) _ d hd hi' rfl hLoc
    (fun j q hj hq=>comparison_unique_column s hs f d i st hV hP i x hx j q hj hq)
  have hfuel : (tapeBoard s).grid.size*8+1≤actualFuel s := by
    have hg : (actualPackA s).gates.length=4 := rfl
    simp [actualFuel,tapeBoard,actual_grid_size,packHeight,hg]; omega
  have hh':=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hh
  have ht:=actual_data_same_from_project s hs st i p d hp hpR hb hLive hh'
  refine ⟨by simp [serial,hlo,hp,actualFuel,ht],?_⟩
  intro j
  rw [hP j]
  by_cases he:j=i
  · subst j; simp [hx,compareRow,compareNear,show ¬x≤4 by omega]
  · by_cases hj:j<i
    · simp [hj,show j<i+1 by omega]
    · simp [hj,show ¬j<i+1 by omega]

theorem actual_compare_serial_product (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (st v : State) (hV:ringValid s f) (hF:ringFixedClear s f) (hLayout:ringLayout s f)
    (hP:comparePattern s f d 0 st) (hEven:evenColumns f) (hO:Owner s st) (hN:normalizedGates st)
    (hsize:st.pos.size=s+4) (hLive:4≤living (dataProjection s st))
    (hSent:∃ x,f s=some x∧4<x)
    (h : fixedRound (recolor (fixedView s st) (compareColors f d (List.range' 0 (s-1)) st.red)) d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t ∧
      fixedView s t=v ∧ comparePattern s f d (s+4) t ∧ Owner s t ∧
      t.turn<16 ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨p,hpref,hFp,hPp,hOp,hNp,hsp,hLp⟩:=comparison_data_prefix s hs f d hd 0 (s-1) st hV hF hP hEven hO hN hLive
    (fun i _ hi=>hLayout.1 i (by omega))
  have hbp : p.turn<16 := by unfold normalizedGates at hNp; rw [hNp]; split <;> decide
  have hlp : 4≤living (dataProjection s p) := by rw [hLp]; exact hLive
  rw [←hFp] at h
  unfold fixedRound at h
  cases ha : fixedTick (fixedView s p) 2 d with
  | none=>simp [ha] at h
  | some a=>
    have hPp' : comparePattern s f d (requiredIndex s 2) p := by simpa [requiredIndex] using hPp
    obtain ⟨u1,h1,hv1,hP1,hO1,hb1,hs1,hL1⟩:=compare_fixed_tick s hs f 2 (by decide) p a d hF hPp' hOp hbp hlp ha
    obtain ⟨x,hx,hxF⟩:=hSent
    have hP1' : comparePattern s f d s u1 := by
      have hh : requiredIndex s 2+1=s := by simp [requiredIndex]; omega
      simpa [hh] using hP1
    obtain ⟨hsent,hPs⟩:=comparison_passive_tick s hs f d hd u1 s x hV hP1' hx hxF hEven hb1 (by rw [hL1,hLp]; exact hLive)
    simp only [ha,Option.bind_eq_bind,Option.some_bind] at h
    cases ha2 : fixedTick a 1 d with
    | none=>simp [ha2] at h
    | some b=>
      have hPq' : comparePattern s f d (requiredIndex s 1) u1 := by simpa [requiredIndex] using hPs
      obtain ⟨u2,h2,hv2,hP2,hO2,hb2,hs2,hL2⟩:=compare_fixed_tick s hs f 1 (by decide) u1 b d hF hPq' hO1 hb1
        (by rw [hL1,hLp]; exact hLive) (hv1.symm ▸ ha2)
      simp only [ha2,Option.bind_eq_bind,Option.some_bind] at h
      cases ha3 : fixedTick b 0 d with
      | none=>simp [ha3] at h
      | some c=>
        have hP2' : comparePattern s f d (requiredIndex s 0) u2 := by simpa [requiredIndex] using hP2
        obtain ⟨u3,h3,hv3,hP3,hO3,hb3,hs3,hL3⟩:=compare_fixed_tick s hs f 0 (by decide) u2 c d hF hP2' hO2 hb2
          (by rw [hL2,hL1,hLp]; exact hLive) (hv2.symm ▸ ha3)
        simp only [ha3,Option.bind_eq_bind,Option.some_bind] at h
        have hP3' : comparePattern s f d (requiredIndex s 3) u3 := by simpa [requiredIndex] using hP3
        obtain ⟨t,h4,hv4,hP4,hO4,hb4,hs4,hL4⟩:=compare_fixed_tick s hs f 3 (by decide) u3 v d hF hP3' hO3 hb3
          (by rw [hL3,hL2,hL1,hLp]; exact hLive) (hv3.symm ▸ h)
        have hfull : serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t := by
          rw [hsize,actual_serial_order s hs,serial_split]
          rw [show List.range (s-1)=List.range' 0 (s-1) by simp [List.range_eq_range'],hpref]
          change serial (actualPackA s) (rotateDir d) (actualFuel s) ([requiredIndex s 2]++[s]++[requiredIndex s 1]++[requiredIndex s 0]++[requiredIndex s 3]) p=some t
          rw [serial_split,serial_split,serial_split,serial_split,h1]
          simp only [Option.bind_eq_bind,Option.some_bind,hsent,h2,h3,h4]
        have hPe : comparePattern s f d (s+4) t := by simpa [requiredIndex] using hP4
        exact ⟨t,hfull,hv4,hPe,hO4,hb4,(serial_size hfull).trans hsize,hL4.trans (hL3.trans (hL2.trans (hL1.trans hLp)))⟩

theorem actual_compare_round (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.up∨d=.down)
    (st v : State) (hV:ringValid s f) (hF:ringFixedClear s f) (hLayout:ringLayout s f)
    (hP:comparePattern s f d 0 st) (hEven:evenColumns f) (hO:Owner s st) (hN:normalizedGates st)
    (hsize:st.pos.size=s+4) (hLive:4≤living (dataProjection s st)) (hSent:∃ x,f s=some x∧4<x)
    (hw:fixedControllerNotGoal (fixedView s st)=true)
    (h : fixedRound (recolor (fixedView s st) (compareColors f d (List.range' 0 (s-1)) st.red)) d=some v) :
    ∃ t, step (actualPackA s) st (rotateDir d)=(t,false) ∧ fixedView s t=v ∧ comparePattern s f d (s+4) t ∧
      Owner s t ∧ t.turn<16 ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨t,ht,hv,hP',hO',hb',hs',hL'⟩:=actual_compare_serial_product s hs f d hd st v hV hF hLayout hP hEven hO hN hsize hLive hSent h
  have hl : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  exact ⟨t,by unfold actualFuel at ht; simp [step,hl,view_not_won s hs st hO hw,ht],hv,hP',hO',hb',hs',hL'⟩

end Bobbies
