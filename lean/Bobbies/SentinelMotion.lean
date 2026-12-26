import Bobbies.CompareEndpoint
namespace Bobbies

theorem sentinel_button_tile (s : Nat) (hs:4≤s) (st : State) :
    (tapeBoard s).tile st (dataCell s 1 4)=if st.red then 'R' else 'r' := by
  have hw:1<dataWidth s := by unfold dataWidth; omega
  have hg:=data_cell_grid s 1 4 hw (by decide)
  unfold Board.tile
  rw [hg]
  have hgates : (tapeBoard s).gates=[] := rfl
  rw [hgates]
  cases hr:st.red <;> simp [tapeChar,rot,hr,show 2*s+1≠1 by omega,show 2*s+2≠1 by omega,show 2*s≠0 by omega]

theorem sentinel_down_one (s i k : Nat) (hs:4≤s) (st : State)
    (hp:st.pos.getD i none=some (dataCell s 1 3)) (hf:some (dataCell s 1 4)∉st.pos)
    (ht:st.turn=0) :
    phase (tapeBoard s) i (k+1) [] st .down=some ⟨st.pos.set! i (some (dataCell s 1 4)),false,0⟩ := by
  have hw:1<dataWidth s := by unfold dataWidth; omega
  have hn : (tapeBoard s).neighbor (dataCell s 1 3) .down=some (dataCell s 1 4) := by rw [data_neighbor s 1 3 hw (by decide) .down]; rfl
  have hfloor:=far_floor_tile s 1 (by omega) st
  have hbutton:=sentinel_button_tile s hs st
  have hocc : st.pos.contains (some (dataCell s 1 4))=false := by simpa [Array.contains_iff_mem] using hf
  have hg : (tapeBoard s).gates=[] := rfl
  simp only [phase,List.contains_nil,if_false,micro,hp,hn,hfloor,hbutton,hocc,hg,
    Option.bind_eq_bind,Option.some_bind,List.idxOf_nil,List.length_nil,Nat.not_lt_zero,ht]
  cases hr:st.red <;> simp [hr,permits,belt]
  all_goals rfl

theorem sentinel_down_three (s i k : Nat) (hs:4≤s) (st : State)
    (hp:st.pos.getD i none=some (dataCell s 3 3)) :
    phase (tapeBoard s) i (k+1) [] st .down=some st := by
  have hw:3<dataWidth s := by unfold dataWidth; omega
  have hn : (tapeBoard s).neighbor (dataCell s 3 3) .down=some (dataCell s 3 4) := by rw [data_neighbor s 3 3 hw (by decide) .down]; rfl
  have ht : (tapeBoard s).tile st (dataCell s 3 4)='#' := by
    have hg:=data_cell_grid s 3 4 hw (by decide)
    unfold Board.tile
    rw [hg]
    have hgates : (tapeBoard s).gates=[] := rfl
    rw [hgates]
    simp [tapeChar,show 2*s+1≠3 by omega,show 2*s+2≠3 by omega,show 2*s≠1 by omega,show 3≠2*s+1 by omega]
  simp [phase,micro,hp,hn,ht]

theorem sentinel_floor_right (s x i k : Nat) (hs:4≤s) (hx:1≤x∧x<2*s+1) (st : State)
    (hp:st.pos.getD i none=some (dataCell s x 3)) (hf:some (dataCell s (x+1) 3)∉st.pos)
    (ht:st.turn=0) :
    phase (tapeBoard s) i (k+1) [] st .right=some {st with pos:=st.pos.set! i (some (dataCell s (x+1) 3))} := by
  have hw:x<dataWidth s := by unfold dataWidth; omega
  have hw':x+1<dataWidth s := by unfold dataWidth; omega
  have hn := data_neighbor s x 3 hw (by decide) .right
  simp [hw'] at hn
  have hfloor:=far_floor_tile s x (by omega) st
  have hfloor':=(far_floor_tile s (x+1) (by omega) st)
  have hocc : st.pos.contains (some (dataCell s (x+1) 3))=false := by simpa [Array.contains_iff_mem] using hf
  have hg : (tapeBoard s).gates=[] := rfl
  simp only [phase,List.contains_nil,if_false,micro,hp,hn,hfloor,hfloor',hocc,hg,
    Option.bind_eq_bind,Option.some_bind,List.idxOf_nil,List.length_nil,Nat.not_lt_zero,ht]
  rfl

def sentReturnLocal (r : Bool) : State := ⟨#[some 25],r,0⟩
def sentReturnOut (r : Bool) : State := ⟨#[some 20],r,0⟩

theorem sent_return_local_audit (r : Bool) :
    windowBoundAudit 0 3 3 [] (sentReturnLocal r) .right=true ∧
    phase windowBoard 0 3 [] (sentReturnLocal r) .right=some (sentReturnOut r) := by
  cases r <;> native_decide

theorem sent_local_embed (s : Nat) (r : Bool) :
    relabel (widen windowBoard.width (tapeBoard s).width) (sentReturnLocal r)=oneData s 1 4 r ∧
    relabel (widen windowBoard.width (tapeBoard s).width) (sentReturnOut r)=oneData s 2 3 r := by
  constructor <;> simp [sentReturnLocal,sentReturnOut,relabel,widen,oneData,dataCell,dataWidth,window_width,tapeBoard,Nat.mul_comm]

theorem sentinel_return_one (s i : Nat) (hs:4≤s) (st : State)
    (hp:st.pos.getD i none=some (dataCell s 1 4)) (ht:st.turn=0)
    (hExt:∀ j q,j≠i→st.pos.getD j none=some q→3≤q%dataWidth s) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st .right=
      some {st with pos:=st.pos.set! i (some (dataCell s 2 3))} := by
  have hi:i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hp)).1
  let u:=focusSwap st i
  have hui:i<u.pos.size := by rwa [focus_size]
  have hu0:0<u.pos.size := by omega
  have hui' : focusSwap u i=st := focus_involution st i hi
  have hfirst : u.pos.getD 0 none=some (dataCell s 1 4) := by
    rw [←focus_lookup u i hui,hui']; exact hp
  let extra:=u.pos.toList.tail.toArray
  have hpos : u.pos=#[some (dataCell s 1 4)]++extra := by
    apply Array.toList_inj.mp
    cases hlist:u.pos.toList with
    | nil =>
      have hzero:=congrArg List.length hlist
      have hz:u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hzero
      omega
    | cons a l =>
      have ha:a=some (dataCell s 1 4) := by
        have hget:u.pos[0]?=some (some (dataCell s 1 4)):=getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [extra,hlist,ha]
  have hstate:u=augment (oneData s 1 4 st.red) extra := state_ext hpos rfl ht
  have he : ∀ q,some q∈extra→3≤q%(tapeBoard s).width := by
    intro q hq
    obtain ⟨j,hj,hq'⟩:=focus_extra_origin st i q hi hq
    exact hExt j q hj hq'
  have ha:=sent_return_local_audit st.red
  have hL : lost windowBoard (sentReturnLocal st.red)=false := by cases hr:st.red <;> native_decide
  have hphase:=actual_window_extra_phase s hs 0 3 3 extra [] (sentReturnLocal st.red) .right (by simp [sentReturnLocal])
    hL he ha.1
  rw [ha.2] at hphase
  change phase (tapeBoard s) 0 3 [] (augment (relabel (widen windowBoard.width (tapeBoard s).width) (sentReturnLocal st.red)) extra) .right=
    some (augment (relabel (widen windowBoard.width (tapeBoard s).width) (sentReturnOut st.red)) extra) at hphase
  rw [(sent_local_embed s st.red).1,(sent_local_embed s st.red).2,←hstate] at hphase
  have hfuel : 3≤(tapeBoard s).grid.size*8+1 := by simp [tapeBoard]; omega
  have hh:=phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hphase
  have hF:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) .right [] hui
  rw [hui',hh] at hF
  have hU : augment (oneData s 2 3 st.red) extra={u with pos:=u.pos.set! 0 (some (dataCell s 2 3))} := by
    refine state_ext ?_ rfl ?_
    · rw [hpos]; simp [augment,oneData,Array.set!,Array.setIfInBounds_append]
    · exact ht.symm
  rw [hU] at hF
  have hp' : (focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s 2 3))} i).pos=st.pos.set! i (some (dataCell s 2 3)) := by
    rw [←focus_write u i hui, hui']
  have heq : focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s 2 3))} i={st with pos:=st.pos.set! i (some (dataCell s 2 3))} := state_ext hp' rfl rfl
  change phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st .right=some (focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s 2 3))} i) at hF
  rw [heq] at hF
  exact hF


def oddRing (s : Nat) (f : Nat→Option Nat) : Prop :=
  ∀ i x,f i=some x→1≤x∧x≤2*s-1∧x%2=1

def sentPoint (s : Nat) (d : Dir) (done : Bool) (x : Nat) : Nat :=
  if d=.down then dataCell s x (if done ∧ x=1 then 4 else 3)
  else if done then dataCell s (x+1) 3 else dataCell s x (if x=1 then 4 else 3)

def sentColor (d : Dir) (x : Nat) (r : Bool) : Bool :=
  if d=.down ∧ x=1 then false else r

theorem sent_point_column (s x : Nat) (hx:1≤x∧x≤2*s-1) (d : Dir) (hd:d=.down∨d=.right) (done : Bool) :
    sentPoint s d done x%dataWidth s=if d=.right ∧ done=true then x+1 else x := by
  by_cases h:d=.down
  · simp [sentPoint,h,data_cell_col s x _ (by unfold dataWidth; omega),show Dir.down≠Dir.right by decide]
  · by_cases h':done=true
    · subst done
      cases d <;> simp_all [sentPoint,data_cell_col s (x+1) 3 (by unfold dataWidth; omega)]
    · have he:done=false := Bool.eq_false_iff.mpr h'
      subst done
      simp [sentPoint,h,data_cell_col s x _ (by unfold dataWidth; omega)]

-- Both D and the return R preserve column separation for all passive
-- records, even while the unique button rabbit is on row 4.
theorem sentinel_exterior (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.down∨d=.right)
    (st : State) (i x : Nat) (hV:ringValid s f) (hOdd:oddRing s f)
    (hP:slotPattern s f (sentPoint s d) i st) (hx:f i=some x)
    (j q : Nat) (hji:j≠i) (hq:(dataProjection s st).pos.getD j none=some q) :
    q%dataWidth s≠x ∧ (d=.right→q%dataWidth s≠x+1) ∧ (x=1→3≤q%dataWidth s) := by
  rw [hP j] at hq
  obtain ⟨y,hy,rfl⟩:=Option.map_eq_some'.mp hq
  have hxR:=hOdd i x hx
  have hyR:=hOdd j y hy
  have hxy:x≠y := by
    intro he; subst y
    exact hji (hV.2.1 j i x x hy hx rfl)
  rw [sent_point_column s y ⟨hyR.1,hyR.2.1⟩ d hd (decide (j<i))]
  split <;> omega

theorem sentinel_target_free (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.down∨d=.right)
    (st : State) (i x : Nat) (hV:ringValid s f) (hOdd:oddRing s f)
    (hP:slotPattern s f (sentPoint s d) i st) (hx:f i=some x)
    (hmove:d=.right∨x=1) :
    some (sentPoint s d true x)∉(dataProjection s st).pos := by
  intro hm
  obtain ⟨j,hj⟩:=Array.mem_iff_getElem?.mp hm
  have hq : (dataProjection s st).pos.getD j none=some (sentPoint s d true x) := by simp [arrayD_as_q,hj]
  by_cases he:j=i
  · subst j; rw [hP i,hx] at hq; simp at hq
    rcases hd with rfl|rfl
    · simp at hmove; subst x
      simp [sentPoint,dataCell] at hq
      have hh:=data_width_pos s
      omega
    · by_cases hx1:x=1
      · subst x
        simp [sentPoint,dataCell] at hq
        have hh:=data_width_pos s
        have hh':dataWidth s=2*s+3:=rfl
        omega
      · simp [sentPoint,hx1,dataCell] at hq
  · have hc:=sentinel_exterior s hs f d hd st i x hV hOdd hP hx j _ he hq
    have hxR:=hOdd i x hx
    rw [sent_point_column s x ⟨hxR.1,hxR.2.1⟩ d hd true] at hc
    rcases hd with rfl|rfl <;> simp_all

theorem sentinel_projected_phase (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir) (hd:d=.down∨d=.right)
    (hV:ringValid s f) (hOdd:oddRing s f) (st : State) (i x : Nat)
    (hP:slotPattern s f (sentPoint s d) i st) (hx:f i=some x) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d=
      some (slotDataUpdate (sentPoint s d) (sentColor d) i x (dataProjection s st)) := by
  have hxR:=hOdd i x hx
  have hpos : (dataProjection s st).pos.getD i none=some (sentPoint s d false x) := by rw [hP i,hx]; simp
  have hi:i<(dataProjection s st).pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpos)).1
  rcases hd with rfl|rfl
  · by_cases h:x=1
    · subst x
      have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s 1 3) := by simpa [sentPoint] using hpos
      have hfree : some (dataCell s 1 4)∉(dataProjection s st).pos := by
        simpa [sentPoint] using sentinel_target_free s hs f .down (Or.inl rfl) st i 1 hV hOdd hP hx (Or.inr rfl)
      have he:=sentinel_down_one s i ((tapeBoard s).grid.size*8) hs _ hpos' hfree rfl
      simpa [slotDataUpdate,sentPoint,sentColor] using he
    · have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by simpa [sentPoint] using hpos
      have hsame : phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) .down=some (dataProjection s st) := by
        by_cases h3:x=3
        · subst x; exact sentinel_down_three s i ((tapeBoard s).grid.size*8) hs _ hpos'
        · exact comparison_far_same s x i hs (by omega) _ .down (Or.inr rfl) hi rfl hpos'
            (fun j q hj hq=>(sentinel_exterior s hs f .down (Or.inl rfl) st i x hV hOdd hP hx j q hj hq).1)
      rw [hsame]
      congr
      refine state_ext ?_ ?_ rfl
      · have ha : ((dataProjection s st).pos.set! i (some (dataCell s x 3)))=(dataProjection s st).pos := by
          apply Array.ext (by simp [Array.set!])
          intro j hj hk
          by_cases he:j=i
          · subst j; simpa [Array.set!,Array.getD,hi] using hpos'.symm
          · simp [Array.set!,Array.getElem_setIfInBounds_ne hk (Ne.symm he)]
        simpa only [slotDataUpdate,sentPoint,if_pos rfl,h, and_false,if_false] using ha.symm
      · simp [slotDataUpdate,sentColor,h]
  · by_cases h:x=1
    · subst x
      have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s 1 4) := by simpa [sentPoint] using hpos
      have hret:=sentinel_return_one s i hs _ hpos' rfl
        (fun j q hj hq=>(sentinel_exterior s hs f .right (Or.inr rfl) st i 1 hV hOdd hP hx j q hj hq).2.2 rfl)
      simpa [slotDataUpdate,sentPoint,sentColor] using hret
    · have hpos' : (dataProjection s st).pos.getD i none=some (dataCell s x 3) := by simpa [sentPoint,h] using hpos
      have hfree : some (dataCell s (x+1) 3)∉(dataProjection s st).pos := by
        simpa [sentPoint] using sentinel_target_free s hs f .right (Or.inr rfl) st i x hV hOdd hP hx (Or.inl rfl)
      have he:=sentinel_floor_right s x i ((tapeBoard s).grid.size*8) hs (by omega) _ hpos' hfree rfl
      simpa [slotDataUpdate,sentPoint,sentColor] using he

end Bobbies
