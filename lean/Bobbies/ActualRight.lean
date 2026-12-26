import Bobbies.ActualDown

namespace Bobbies

-- The horizontal ring argument is expressed with a column at each original
-- serial index. None records are the four independent fixed-room entities.
def stageColumn (s : Nat) (z : Stage) (i : Nat) : Option Nat :=
  if i<s-1 then some (2*((stageRing z).idxOf (s-1-i)+1))
  else if i=s then some (2*((stageRing z).idxOf 0+1)) else none

def ringShift (s : Nat) (d : Dir) (x : Nat) := if d=.down then x else shiftCol s d x

def ringMove (s : Nat) (d : Dir) (f : Nat→Option Nat) (i : Nat) : Option Nat := (f i).map (ringShift s d)

def ringPattern (s : Nat) (d : Dir) (f : Nat→Option Nat) (cut : Nat) (st : State) : Prop :=
  ∀ i, (dataProjection s st).pos.getD i none =
    (f i).map (fun x=>dataCell s (if i<cut then ringShift s d x else x) 3)

def ringValid (s : Nat) (f : Nat→Option Nat) : Prop :=
  (∀ i x, f i=some x → 1≤x ∧ x≤2*s+1) ∧
  (∀ i j x y, f i=some x → f j=some y → ringColumn s x=ringColumn s y → i=j) ∧
  (∀ i j x y, f i=some x → f j=some y → ringColumn s x%2=ringColumn s y%2)

theorem ring_move_valid (s : Nat) (d : Dir) (hd : d=.left∨d=.right) (hs : 4≤s) (f : Nat→Option Nat) (h : ringValid s f) :
    ringValid s (ringMove s d f) := by
  have hdn : d≠.down := by rcases hd with rfl|rfl <;> decide
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    obtain ⟨a,ha,he⟩:=Option.map_eq_some'.mp hx
    subst x
    simpa [ringShift,hdn] using shift_range s a (by omega) (h.1 i a ha) d
  · intro i j x y hx hy he
    obtain ⟨a,ha,rfl⟩:=Option.map_eq_some'.mp hx
    obtain ⟨b,hb,rfl⟩:=Option.map_eq_some'.mp hy
    exact h.2.1 i j a b ha hb (shift_proj_inj s a b (by omega) (h.1 i a ha) (h.1 j b hb) d hd (by simpa [ringShift,hdn] using he))
  · intro i j x y hx hy
    obtain ⟨a,ha,rfl⟩:=Option.map_eq_some'.mp hx
    obtain ⟨b,hb,rfl⟩:=Option.map_eq_some'.mp hy
    have h1:=shift_parity s a (by omega) (h.1 i a ha) d hd
    have h2:=shift_parity s b (by omega) (h.1 j b hb) d hd
    have h3:=h.2.2 i j a b ha hb
    change ringColumn s (shiftCol s d a)%2≠ringColumn s a%2 at h1
    change ringColumn s (shiftCol s d b)%2≠ringColumn s b%2 at h2
    simpa [ringShift,hdn] using (show ringColumn s (shiftCol s d a)%2=ringColumn s (shiftCol s d b)%2 by omega)

theorem stage_column_pattern (s : Nat) (d : Dir) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z) (hn : z≠.done) :
    ringPattern s d (stageColumn s z) 0 (encodedStage s z) := by
  intro i
  rw [stage_data_lookup s z hs hC hn]
  unfold stageColumn
  split <;> simp_all [slotCoord]

theorem stage_column_value (s : Nat) (hs : 4≤s) (z : Stage) (i x : Nat) (h : stageColumn s z i=some x) :
    ∃ v, v<s ∧ x=2*((stageRing z).idxOf v+1) ∧ (i<s-1 ∧ v=s-1-i ∨ i=s ∧ v=0) := by
  unfold stageColumn at h
  split at h
  · simp at h; exact ⟨_,by omega,h.symm,Or.inl ⟨by assumption,rfl⟩⟩
  · split at h
    · simp at h; exact ⟨0,by omega,h.symm,Or.inr ⟨by assumption,rfl⟩⟩
    · simp at h

theorem stage_column_valid (s : Nat) (z : Stage) (hs : 4≤s) (hC : StageConsistent (s-1) z) (hn : z≠.done) :
    ringValid s (stageColumn s z) := by
  have h := fun i x hx => stage_column_value s hs z i x hx
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    obtain ⟨v,hv,rfl,_⟩:=h i x hx
    have hi:=stage_slot_bound s z hC hn hs v hv
    omega
  · intro i j x y hx hy hxy
    obtain ⟨a,ha,rfl,hi⟩:=h i x hx
    obtain ⟨b,hb,rfl,hj⟩:=h j y hy
    have ha':=(stage_slot_bound s z hC hn hs a ha)
    have hb':=(stage_slot_bound s z hC hn hs b hb)
    have hcol : (stageRing z).idxOf a=(stageRing z).idxOf b := by
      unfold ringColumn at hxy
      split at hxy <;> split at hxy <;> omega
    have hab:=idx_of_member_injective a b _ (stage_slot_member s z hs hC hn a ha)
      (stage_slot_member s z hs hC hn b hb) hcol
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega
  · intro i j x y hx hy
    obtain ⟨a,ha,rfl,_⟩:=h i x hx
    obtain ⟨b,hb,rfl,_⟩:=h j y hy
    have ha':=stage_slot_bound s z hC hn hs a ha
    have hb':=stage_slot_bound s z hC hn hs b hb
    unfold ringColumn
    split <;> split <;> omega


theorem ring_pattern_interior (s : Nat) (d : Dir) (hs : 4≤s) (f : Nat→Option Nat) (cut : Nat)
    (st : State) (hV : ringValid s f) (hP : ringPattern s d f cut st) :
    interiorExterior s (dataProjection s st).pos := by
  intro q hq
  obtain ⟨j,hj⟩:=Array.mem_iff_getElem?.mp hq
  have hp : (dataProjection s st).pos.getD j none=some q := by simp [arrayD_as_q,hj]
  rw [hP] at hp
  obtain ⟨x,hx,rfl⟩:=Option.map_eq_some'.mp hp
  let y:=if j<cut then ringShift s d x else x
  have hy : 1≤y∧y≤2*s+1 := by
    unfold y; split
    · unfold ringShift; split
      · exact hV.1 j x hx
      · exact shift_range s x (by omega) (hV.1 j x hx) d
    · exact hV.1 j x hx
  have hw : y<dataWidth s := by unfold dataWidth; omega
  change dataCell s y 3 / dataWidth s=3 ∧ 1≤dataCell s y 3%dataWidth s ∧ dataCell s y 3%dataWidth s≤2*s+1
  rw [data_cell_row _ _ _ hw,data_cell_col _ _ _ hw]
  exact ⟨rfl,hy⟩

theorem ring_pattern_target (s : Nat) (d : Dir) (hd : d=.left∨d=.right) (hs : 4≤s) (f : Nat→Option Nat) (i x : Nat)
    (st : State) (hV : ringValid s f) (hP : ringPattern s d f i st) (hx : f i=some x) :
    some (dataCell s (ringShift s d x) 3)∉(dataProjection s st).pos := by
  have hdn : d≠.down := by rcases hd with rfl|rfl <;> decide
  intro h
  obtain ⟨j,hj⟩:=Array.mem_iff_getElem?.mp h
  have hpos : (dataProjection s st).pos.getD j none=some (dataCell s (ringShift s d x) 3) := by simp [arrayD_as_q,hj]
  rw [hP] at hpos
  obtain ⟨y,hy,he⟩:=Option.map_eq_some'.mp hpos
  by_cases hh : j<i
  · simp [hh,dataCell] at he
    have he' : ringColumn s (ringShift s d x)=ringColumn s (ringShift s d y) := by congr 1; omega
    have hc:=shift_proj_inj s x y (by omega) (hV.1 i x hx) (hV.1 j y hy) d hd (by simpa [ringShift,hdn] using he')
    have hji:=hV.2.1 i j x y hx hy hc
    omega
  · simp [hh,dataCell] at he
    have he' : ringShift s d x=y := by omega
    have hp:=shift_parity s x (by omega) (hV.1 i x hx) d hd
    change ringColumn s (shiftCol s d x)%2≠ringColumn s x%2 at hp
    simp only [ringShift,hdn,if_false] at he'
    rw [he'] at hp
    exact hp ((hV.2.2 i j x y hx hy).symm)

theorem projection_match_living (s : Nat) (d : Dir) (f : Nat→Option Nat) (cut cut' : Nat) (st u : State)
    (hsz : st.pos.size=u.pos.size)
    (hP : ringPattern s d f cut st) (hQ : ringPattern s d f cut' u) :
    living (dataProjection s st)=living (dataProjection s u) := by
  have hm : ((dataProjection s st).pos.map Option.isSome)=((dataProjection s u).pos.map Option.isSome) := by
    apply Array.ext (by simpa [dataProjection] using hsz)
    intro i hi hj
    have h1 : i<(dataProjection s st).pos.size := by simpa using hi
    have h2 : i<(dataProjection s u).pos.size := by simpa using hj
    have he := hP i
    have hef := hQ i
    have he1 := congrArg Option.isSome he
    have he2 := congrArg Option.isSome hef
    have hm : ((f i).map (fun x=>dataCell s (if i<cut then ringShift s d x else x) 3)).isSome=
      ((f i).map (fun x=>dataCell s (if i<cut' then ringShift s d x else x) 3)).isSome := by cases f i <;> rfl
    have hh:=he1.trans (hm.trans he2.symm)
    simpa [Array.getD,h1,h2] using hh
  have hh:=congrArg (fun a : Array Bool=>a.toList.countP id) hm
  simpa [living,←List.countP_eq_length_filter,List.countP_map,Function.comp_def] using hh

def ringFixedClear (s : Nat) (f : Nat→Option Nat) : Prop :=
  ∀ j, j<4 → f (requiredIndex s j)=none

theorem stage_ring_clear (s : Nat) (z : Stage) (hs : 4≤s) : ringFixedClear s (stageColumn s z) := by
  intro j hj
  have hh : j=0∨j=1∨j=2∨j=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> simp [stageColumn,requiredIndex] <;> omega

theorem ring_move_clear (s : Nat) (d : Dir) (f : Nat→Option Nat) (h : ringFixedClear s f) : ringFixedClear s (ringMove s d f) := by
  intro j hj; simp [ringMove,h j hj]

theorem ring_pattern_empty_step (s : Nat) (d : Dir) (f : Nat→Option Nat) (i : Nat) (st : State)
    (h : ringPattern s d f i st) (hi : f i=none) : ringPattern s d f (i+1) st := by
  intro j; rw [h j]
  by_cases he : j=i
  · subst j; simp [hi]
  · have hh : (j<i)=(j<i+1) := propext ⟨by omega,by omega⟩
    simp [hh]

set_option maxHeartbeats 400000 in
theorem right_data_tick (s : Nat) (d : Dir) (hd : d=.left∨d=.right∨d=.down) (hs : 4≤s) (f : Nat→Option Nat)
    (heven : d=.down → ∀ i x, f i=some x → x%2=0) (i x : Nat) (st : State)
    (hV : ringValid s f) (hF : ringFixedClear s f) (hP : ringPattern s d f i st) (hx : f i=some x)
    (hO : Owner s st) (hb : st.turn<16) (hLive : 4≤living (dataProjection s st)) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [i] st=some t ∧
      fixedView s t=fixedView s st ∧ ringPattern s d f (i+1) t ∧ Owner s t ∧ t.turn<16 ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
  have hLoc : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by rw [hP i,hx]; simp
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
  have hR : Located (fun q=>packedTape s (packPoint q)) st i := by
    intro q hq; have h:=Option.some.inj (hp.symm.trans hq); simpa [←h] using hpR
  have hlo : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  have hll : lost (tapeBoard s) (dataProjection s st)=false := by simp [lost,tapeBoard]; omega
  have hLoc' : i<(dataProjection s st).pos.size := by simpa [dataProjection] using hi
  have hxR:=hV.1 i x hx
  have hE:=ring_pattern_interior s d hs f i st hV hP
  by_cases hdn : d=.down
  · have hN : ∀ j, j≠i → (dataProjection s st).pos.getD j none≠some (dataCell s x 3) := by
      intro j hj he
      rw [hP j] at he
      obtain ⟨y,hy,hxy⟩:=Option.map_eq_some'.mp he
      simp [ringShift,hdn,dataCell] at hxy
      have hEq : ringColumn s x=ringColumn s y := by congr 1; omega
      exact hj ((hV.2.1 i j x y hx hy hEq).symm)
    have hphase:=actual_data_down_geometry s hs st i p x hp hpR hb hLive hxR (heven hdn i x hx) hdecode hE hN
    refine ⟨st,?_,rfl,?_,hO,hb,rfl,rfl⟩
    · subst d; simp [serial,hlo,hp,actualFuel,hphase]
    · intro j; rw [hP j]; simp [ringShift,hdn]
  have hd' : d=.left∨d=.right := hd.elim Or.inl (fun h=>h.elim Or.inr (fun h=>False.elim (hdn h)))
  have hFree:=ring_pattern_target s d hd' hs f i x st hV hP hx
  have hh:=horizontal_at_index s hs (dataProjection s st) i x d hd' hLoc' hxR rfl hLoc hE (by simpa [ringShift,hdn,shiftCol] using hFree)
  have hfuel : (tapeBoard s).grid.size*8+1≤actualFuel s := by
    have hg : (actualPackA s).gates.length=4 := rfl
    simp [actualFuel,tapeBoard,actual_grid_size,packHeight,hg]; omega
  have hh':=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hh
  obtain ⟨t,ht,hproj,hother,hgate⟩:=actual_data_phase_result s i (actualFuel s) hs st _ d hR hi hb hlo hll hh'
  have hred : t.red=st.red := by
    have h:=congrArg State.red hproj
    exact h
  have hb' : t.turn<16 := phase_turn_bound _ _ _ _ _ _ _ hb ht
  have hturn : t.turn=st.turn := gateVector_ext (actualPackA s) t st hb' hb hred hgate
  have hsize:=phase_size ht
  have hO':=owner_phase s hs st t _ _ _ _ hO ht
  have hPattern : ringPattern s d f (i+1) t := by
    intro j
    rw [hproj]
    by_cases he : j=i
    · subst j
      simp [arrayD_as_q,Array.set!,Array.getElem?_setIfInBounds,hLoc',hx,ringShift,hdn,shiftCol]
    · have hlt : (j<i)=(j<i+1) := propext ⟨by omega,by omega⟩
      simp only [arrayD_as_q,Array.set!,Array.getElem?_setIfInBounds,Ne.symm he,if_false]
      rw [←arrayD_as_q,hP j]
      by_cases hj : j<i
      · simp [hj,show j<i+1 by omega]
      · simp [hj,show ¬j<i+1 by omega]
  have hview : fixedView s t=fixedView s st := by
    refine state_ext ?_ (by exact hred) (by exact hturn)
    apply Array.ext (by simp [fixedView])
    intro j hj hk
    have hj' : j<4 := by simpa [fixedView] using hj
    have hne : requiredIndex s j≠i := by
      intro he; have h:=hF j hj'; rw [he,hx] at h; exact Option.noConfusion h
    have hh:=hother (requiredIndex s j) hne
    rw [←fixedView_lookup s t j hj',←fixedView_lookup s st j hj'] at hh
    simpa [Array.getD,hj,hk] using hh
  exact ⟨t,by simp [serial,hlo,hp,ht],hview,hPattern,hO',hb',hsize,
    projection_match_living s d f (i+1) i t st hsize hPattern hP⟩


theorem right_fixed_tick (s : Nat) (d : Dir) (hs : 4≤s) (f : Nat→Option Nat)
    (j : Nat) (hj : j<4) (st v : State) (hF : ringFixedClear s f)
    (hP : ringPattern s d f (requiredIndex s j) st)
    (hO : Owner s st) (hb : st.turn<16) (hLive : 4≤living (dataProjection s st))
    (h : fixedTick (fixedView s st) j d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) [requiredIndex s j] st=some t ∧
      fixedView s t=v ∧ ringPattern s d f (requiredIndex s j+1) t ∧ Owner s t ∧ t.turn<16 ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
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
  have hP' : ringPattern s d f (requiredIndex s j) t := by intro i; rw [hD]; exact hP i
  have hP'' := ring_pattern_empty_step s d f (requiredIndex s j) t hP' (hF j hj)
  have hLive' : living (dataProjection s t)=living (dataProjection s st) := by simp only [living,hD]
  exact ⟨t,ht,hview,hP'',hO',hb',serial_size ht,hLive'⟩

-- The data-only prefix keeps exact serial order even though each target is
-- proved free from the ring parity rather than assuming simultaneous moves.
theorem right_data_prefix (s : Nat) (d : Dir) (hd : d=.left∨d=.right∨d=.down) (hs : 4≤s) (f : Nat→Option Nat)
    (heven : d=.down → ∀ i x, f i=some x → x%2=0) (a count : Nat) (st : State)
    (hV : ringValid s f) (hF : ringFixedClear s f) (hP : ringPattern s d f a st)
    (hO : Owner s st) (hb : st.turn<16) (hLive : 4≤living (dataProjection s st))
    (hactive : ∀ i, a≤i → i<a+count → ∃ x,f i=some x) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range' a count) st=some t ∧
      fixedView s t=fixedView s st ∧ ringPattern s d f (a+count) t ∧ Owner s t ∧ t.turn<16 ∧
      t.pos.size=st.pos.size ∧ living (dataProjection s t)=living (dataProjection s st) := by
  induction count generalizing a st with
  | zero => exact ⟨st,rfl,rfl,by simpa using hP,hO,hb,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx⟩:=hactive a (by omega) (by omega)
    obtain ⟨u,hu,hFu,hPu,hOu,hbu,hsu,hLu⟩:=right_data_tick s d hd hs f heven a x st hV hF hP hx hO hb hLive
    obtain ⟨t,ht,hFt,hPt,hOt,hbt,hst,hLt⟩:=ih (a+1) u hPu hOu hbu (by rw [hLu]; exact hLive)
      (fun i hi hi' => hactive i (by omega) (by omega))
    have hh : a+(n+1)=a+1+n := by omega
    refine ⟨t,?_,hFt.trans hFu,hh.symm ▸ hPt,hOt,hbt,hst.trans hsu,hLt.trans hLu⟩
    rw [List.range'_succ]
    change serial (actualPackA s) (rotateDir d) (actualFuel s) ([a]++List.range' (a+1) n) st=some t
    rw [serial_split,hu]
    exact ht


def ringLayout (s : Nat) (f : Nat→Option Nat) : Prop :=
  (∀ i, i<s-1 → ∃ x,f i=some x) ∧ (∃ x,f s=some x) ∧
  ∀ i, s-1≤i → i≠s → f i=none

theorem stage_ring_layout (s : Nat) (z : Stage) (hs : 4≤s) : ringLayout s (stageColumn s z) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp [stageColumn,hi]
  · simp [stageColumn,show ¬s<s-1 by omega]
  · intro i hi he; simp [stageColumn,show ¬i<s-1 by omega,he]

theorem ring_move_layout (s : Nat) (d : Dir) (f : Nat→Option Nat) (h : ringLayout s f) : ringLayout s (ringMove s d f) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; obtain ⟨x,hx⟩:=h.1 i hi; exact ⟨ringShift s d x,by simp [ringMove,hx]⟩
  · obtain ⟨x,hx⟩:=h.2.1; exact ⟨ringShift s d x,by simp [ringMove,hx]⟩
  · intro i hi he; simp [ringMove,h.2.2 i hi he]

theorem ring_end_pattern (s : Nat) (d : Dir) (f : Nat→Option Nat) (st : State)
    (hL : ringLayout s f) (hP : ringPattern s d f (s+4) st) : ringPattern s d (ringMove s d f) 0 st := by
  intro i; rw [hP i]
  simp only [ringMove,Option.map_map,Function.comp_def,Nat.not_lt_zero,if_false]
  by_cases hi : i<s+4
  · simp [hi]
  · simp [hL.2.2 i (by omega) (by omega)]

theorem actual_ring_serial_product (s : Nat) (d : Dir) (hd : d=.left∨d=.right∨d=.down) (hs : 4≤s) (f : Nat→Option Nat)
    (heven : d=.down → ∀ i x, f i=some x → x%2=0) (st v : State)
    (hV : ringValid s f) (hF : ringFixedClear s f) (hLayout : ringLayout s f)
    (hP : ringPattern s d f 0 st) (hO : Owner s st) (hb : st.turn<16)
    (hsize : st.pos.size=s+4) (hLive : 4≤living (dataProjection s st))
    (h : fixedRound (fixedView s st) d=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t ∧
      fixedView s t=v ∧ ringPattern s d (ringMove s d f) 0 t ∧ Owner s t ∧ t.turn<16 ∧
      t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨p,hpref,hFp,hPp,hOp,hbp,hsp,hLp⟩:=right_data_prefix s d hd hs f heven 0 (s-1) st hV hF hP hO hb hLive
    (fun i _ hi=>hLayout.1 i (by omega))
  have hlp : 4≤living (dataProjection s p) := by rw [hLp]; exact hLive
  unfold fixedRound at h
  cases ha : fixedTick (fixedView s st) 2 d with
  | none => simp [ha] at h
  | some a =>
    have hPp' : ringPattern s d f (requiredIndex s 2) p := by simpa [requiredIndex] using hPp
    obtain ⟨u1,h1,hv1,hP1,hO1,hb1,hs1,hL1⟩:=right_fixed_tick s d hs f 2 (by decide) p a hF hPp' hOp hbp hlp (hFp.symm ▸ ha)
    obtain ⟨x,hx⟩:=hLayout.2.1
    have hP1' : ringPattern s d f s u1 := by
      have hh : requiredIndex s 2+1=s := by simp [requiredIndex]; omega
      simpa [hh] using hP1
    obtain ⟨q,hq,hFq,hPq,hOq,hbq,hsq,hLq⟩:=right_data_tick s d hd hs f heven s x u1 hV hF hP1' hx hO1 hb1 (by rw [hL1,hLp]; exact hLive)
    simp only [ha,Option.bind_eq_bind,Option.some_bind] at h
    cases ha2 : fixedTick a 1 d with
    | none => simp [ha2] at h
    | some b =>
      have hPq' : ringPattern s d f (requiredIndex s 1) q := by simpa [requiredIndex] using hPq
      obtain ⟨u2,h2,hv2,hP2,hO2,hb2,hs2,hL2⟩:=right_fixed_tick s d hs f 1 (by decide) q b hF hPq' hOq hbq
        (by rw [hLq,hL1,hLp]; exact hLive) ((hFq.trans hv1).symm ▸ ha2)
      simp only [ha2,Option.bind_eq_bind,Option.some_bind] at h
      cases ha3 : fixedTick b 0 d with
      | none => simp [ha3] at h
      | some c =>
        have hP2' : ringPattern s d f (requiredIndex s 0) u2 := by simpa [requiredIndex] using hP2
        obtain ⟨u3,h3,hv3,hP3,hO3,hb3,hs3,hL3⟩:=right_fixed_tick s d hs f 0 (by decide) u2 c hF hP2' hO2 hb2
          (by rw [hL2,hLq,hL1,hLp]; exact hLive) (hv2.symm ▸ ha3)
        simp only [ha3,Option.bind_eq_bind,Option.some_bind] at h
        have hP3' : ringPattern s d f (requiredIndex s 3) u3 := by simpa [requiredIndex] using hP3
        obtain ⟨t,h4,hv4,hP4,hO4,hb4,hs4,hL4⟩:=right_fixed_tick s d hs f 3 (by decide) u3 v hF hP3' hO3 hb3
          (by rw [hL3,hL2,hLq,hL1,hLp]; exact hLive) (hv3.symm ▸ h)
        have hfull : serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t := by
          rw [hsize,actual_serial_order s hs,serial_split]
          rw [show List.range (s-1)=List.range' 0 (s-1) by simp [List.range_eq_range'] ,hpref]
          change serial (actualPackA s) (rotateDir d) (actualFuel s) ([requiredIndex s 2]++[s]++[requiredIndex s 1]++[requiredIndex s 0]++[requiredIndex s 3]) p=some t
          rw [serial_split,serial_split,serial_split,serial_split,h1]
          simp only [Option.bind_eq_bind,Option.some_bind,hq,h2,h3,h4]
        have hPe : ringPattern s d f (s+4) t := by simpa [requiredIndex] using hP4
        exact ⟨t,hfull,hv4,ring_end_pattern s d f t hLayout hPe,hO4,hb4,(serial_size hfull).trans hsize,
          hL4.trans (hL3.trans (hL2.trans (hLq.trans (hL1.trans hLp))))⟩


theorem actual_ring_round (s : Nat) (d : Dir) (hd : d=.left∨d=.right∨d=.down) (hs : 4≤s) (f : Nat→Option Nat)
    (heven : d=.down → ∀ i x, f i=some x → x%2=0) (st v : State)
    (hV : ringValid s f) (hF : ringFixedClear s f) (hLayout : ringLayout s f)
    (hP : ringPattern s d f 0 st) (hO : Owner s st) (hb : st.turn<16)
    (hsize : st.pos.size=s+4) (hLive : 4≤living (dataProjection s st))
    (hw : fixedControllerNotGoal (fixedView s st)=true)
    (h : fixedRound (fixedView s st) d=some v) :
    ∃ t, step (actualPackA s) st (rotateDir d)=(t,false) ∧
      fixedView s t=v ∧ ringPattern s d (ringMove s d f) 0 t ∧ Owner s t ∧ t.turn<16 ∧ t.pos.size=s+4 ∧
      living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨t,ht,hv,hP',hO',hb',hs',hL'⟩:=actual_ring_serial_product s d hd hs f heven st v hV hF hLayout hP hO hb hsize hLive h
  have hl : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  exact ⟨t,by unfold actualFuel at ht; simp [step,hl,view_not_won s hs st hO hw,ht],hv,hP',hO',hb',hs',hL'⟩

def fixedBadRight (v : State) (j : Nat) : Bool :=
  fixedControllerNotGoal v && (match fixedRound v .right with
    | none => false
    | some w => fixedControllerNotGoal w && (match fixedRound w .right with
      | none => false
      | some u => (u.pos.getD j none).isNone))

theorem fixed_bad_right_cases (z : Stage) (hr : stageRed z=false)
    (hn : z≠.done) (hi : stagePos z≠1316) : fixedBadRight (stageFixed z) (fixedGuard z)=true := by
  cases z with
  | init _ => exact False.elim (hi rfl)
  | done => exact False.elim (hn rfl)
  | carry _ =>
    change fixedBadRight (fixedAt 981 (5,10) (1,16) (stageRed (Stage.carry _))) 2=true
    rw [hr]
    exact (show fixedBadRight (fixedAt 981 (5,10) (1,16) false) 2=true from by native_decide)
  | scan _ =>
    change fixedBadRight (fixedAt 996 (5,10) (1,16) (stageRed (Stage.scan _))) 2=true
    rw [hr]
    exact (show fixedBadRight (fixedAt 996 (5,10) (1,16) false) 2=true from by native_decide)
  | cmp _ =>
    change fixedBadRight (fixedAt 1006 (3,11) (3,16) (stageRed (Stage.cmp _))) 1=true
    rw [hr]
    exact (show fixedBadRight (fixedAt 1006 (3,11) (3,16) false) 1=true from by native_decide)
  | endTest _ =>
    change fixedBadRight (fixedAt 799 (5,10) (1,16) (stageRed (Stage.endTest _))) 2=true
    rw [hr]
    exact (show fixedBadRight (fixedAt 799 (5,10) (1,16) false) 2=true from by native_decide)
  | choose _ =>
    change fixedBadRight (fixedAt 812 (3,11) (3,16) (stageRed (Stage.choose _))) 1=true
    rw [hr]
    exact (show fixedBadRight (fixedAt 812 (3,11) (3,16) false) 1=true from by native_decide)

theorem wrong_right_all_sizes (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) (hn : z≠.done) (hi : stagePos z≠1316)
    (hr : stageRed z=false) : wrongBranchAudit (actualPackA s) s z=true := by
  let st:=encodedStage s z
  let f:=stageColumn s z
  have hV:=stage_column_valid s z hs hC hn
  have hF:=stage_ring_clear s z hs
  have hLayout:=stage_ring_layout s z hs
  have hP:=stage_column_pattern s .right z hs hC hn
  have hLive : 4≤living (dataProjection s st) := by rw [encoded_data_live s hs z hC hn]; exact hs
  have hu:=fixed_bad_right_cases z hr hn hi
  rw [←fixedView_encoded s z hs] at hu
  unfold fixedBadRight at hu
  have hw0 := (Bool.and_eq_true_iff.mp hu).1
  have hu' := (Bool.and_eq_true_iff.mp hu).2
  cases h1 : fixedRound (fixedView s st) .right with
  | none => simpa [st,h1] using hu'
  | some a =>
    change (match fixedRound (fixedView s st) .right with | none=>false | some w=>fixedControllerNotGoal w &&
      (match fixedRound w .right with | none=>false | some u=>(u.pos.getD (fixedGuard z) none).isNone))=true at hu'
    rw [h1] at hu'
    have hw1 := (Bool.and_eq_true_iff.mp hu').1
    have hu'' := (Bool.and_eq_true_iff.mp hu').2
    cases h2 : fixedRound a .right with
    | none => simp [h2] at hu''
    | some b =>
      rw [h2] at hu''
      obtain ⟨t,hstep1,hv1,hP1,hO1,hb1,hs1,hL1⟩:=actual_ring_round s .right (Or.inr (Or.inl rfl)) hs f (by intro h; contradiction) st a hV hF hLayout hP
        (encoded_owner s z hs hC hn) (encoded_turn s z) (encoded_size s hs z) hLive hw0 h1
      obtain ⟨u,hstep2,hv2,hP2,hO2,hb2,hs2,hL2⟩:=actual_ring_round s .right (Or.inr (Or.inl rfl)) hs (ringMove s .right f) (by intro h; contradiction) t b
        (ring_move_valid s .right (Or.inr rfl) hs f hV) (ring_move_clear s .right f hF) (ring_move_layout s .right f hLayout) hP1 hO1 hb1 hs1
        (by rw [hL1]; exact hLive) (hv1.symm ▸ hw1) (hv1.symm ▸ h2)
      have hguard : fixedGuard z<4 := by cases z <;> simp [fixedGuard]
      have hj : guardIndexFor s z=requiredIndex s (fixedGuard z) := by cases z <;> rfl
      have hdead : (u.pos.getD (guardIndexFor s z) none).isNone=true := by
        rw [hj,←fixedView_lookup s u (fixedGuard z) hguard,hv2]
        exact hu''
      have hwrong : wrongBranchDir z=.right := by simp [wrongBranchDir,hr]
      have hdef : wrongBranchAudit (actualPackA s) s z =
          (committedRun (actualPackA s) st ([wrongBranchDir z,wrongBranchDir z].map rotateDir)).any
            (fun a=>(a.pos.getD (guardIndexFor s z) none).isNone) := by
        cases z <;> first | exact False.elim (hi rfl) | exact False.elim (hn rfl) | rfl
      rw [hdef,hwrong]
      simpa [committedRun,hstep1,hstep2,arrayD_as_q] using hdead

-- All wrong first-branch choices are now excluded in the original game at
-- arbitrary size, independently of any assumptions on the correct words.
theorem wrong_branch_all_sizes (s : Nat) (z : Stage) (hs : 4≤s)
    (hC : StageConsistent (s-1) z) : wrongBranchAudit (actualPackA s) s z=true := by
  by_cases hn : z=.done
  · subst z; rfl
  by_cases hi : stagePos z=1316
  · cases z <;> simp [stagePos,wrongBranchAudit] at hi ⊢
  cases hr : stageRed z with
  | false => exact wrong_right_all_sizes s z hs hC hn hi hr
  | true => exact wrong_down_all_sizes s z hs hC hn hi hr


-- This is the only remaining condition for the original rule minimum:
-- execution of the prescribed local word itself reaches its next encoded
-- decision state (or the final all-goals win). Initialization and every
-- erroneous branch have now been proved unconditionally.
def CorrectWordBridge (s : Nat) : Prop :=
  ∀ z, StageConsistent (s-1) z →
    match stageStep z with
    | none => True
    | some (w,t) => ∃ u, committedRun (actualPackA s) (encodedStage s z) (w.map rotateDir)=some u ∧
      match t with
      | .done => won (actualPackA s) u=true
      | _ => u=encodedStage s t

theorem bridge_from_correct_words (s : Nat) (hs : 4≤s) (h : CorrectWordBridge s) : StageBridge s := by
  refine ⟨encoded_initial s hs,?_⟩
  intro z hz
  have hw:=wrong_branch_all_sizes s z hs hz
  have hC:=h z hz
  unfold checkStageOn
  cases he : stageStep z with
  | none => rfl
  | some p =>
    obtain ⟨w,t⟩:=p
    rw [he] at hC
    obtain ⟨u,hu,ht⟩:=hC
    dsimp only
    rw [hu,hw]
    cases t <;> simp_all

theorem exact_actual_under_correct_words (s : Nat) (hs : 4≤s) (h : CorrectWordBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_local_bridge s hs (bridge_from_correct_words s hs h)

end Bobbies
