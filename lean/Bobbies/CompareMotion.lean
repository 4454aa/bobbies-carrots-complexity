import Bobbies.PairFrame
namespace Bobbies

def buttonValue (x : Nat) : Bool := x==2

theorem comparison_button_tile (s x : Nat) (hs : 4≤s) (hx : x=2∨x=4) (st : State) :
    (tapeBoard s).tile st (dataCell s x 2)=if st.red=buttonValue x then 'r' else 'R' := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hg:=data_cell_grid s x 2 hw (by decide)
  unfold Board.tile
  rw [hg]
  have hgates : (tapeBoard s).gates=[] := rfl
  rw [hgates]
  rcases hx with rfl|rfl <;> cases hr:st.red <;> simp [tapeChar,rot,buttonValue,hr,show 2*s≠2 by omega,show 2*s+1≠2 by omega,show 2*s≠4 by omega,show 2*s+1≠4 by omega,show 2*s≠1 by omega,show 2*s≠3 by omega,show 4≠2*s by omega,show 2≠2*s by omega]

theorem comparison_data_up (s x i k : Nat) (hs : 4≤s) (hx : x=2∨x=4) (st : State)
    (hp : st.pos.getD i none=some (dataCell s x 3)) (hf : some (dataCell s x 2)∉st.pos)
    (ht:st.turn=0) :
    phase (tapeBoard s) i (k+1) [] st .up =
      some ⟨st.pos.set! i (some (dataCell s x 2)),buttonValue x,0⟩ := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hn : (tapeBoard s).neighbor (dataCell s x 3) .up=some (dataCell s x 2) := by rw [data_neighbor s x 3 hw (by decide) .up]; rfl
  have hfloor:=far_floor_tile s x (by omega) st
  have hbutton:=comparison_button_tile s x hs hx st
  have hocc : st.pos.contains (some (dataCell s x 2))=false := by simpa [Array.contains_iff_mem] using hf
  have hg : (tapeBoard s).gates=[] := rfl
  simp only [phase,List.contains_nil,if_false,micro,hp,hn,hfloor,hbutton,hocc,hg,
    Option.bind_eq_bind,Option.some_bind,List.idxOf_nil,List.length_nil,Nat.not_lt_zero,ht]
  cases hr:st.red <;> rcases hx with rfl|rfl <;> simp [buttonValue,hr,permits,belt,Nat.xor_zero]
  all_goals rfl

theorem comparison_data_down (s x i k : Nat) (hs : 4≤s) (hx : x=2∨x=4) (st : State)
    (hp : st.pos.getD i none=some (dataCell s x 2)) (hf : some (dataCell s x 3)∉st.pos)
    (ht:st.turn=0) :
    phase (tapeBoard s) i (k+1) [] st .down =
      some {st with pos:=st.pos.set! i (some (dataCell s x 3))} := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hn : (tapeBoard s).neighbor (dataCell s x 2) .down=some (dataCell s x 3) := by rw [data_neighbor s x 2 hw (by decide) .down]; rfl
  have hfloor:=far_floor_tile s x (by omega) st
  have hbutton:=comparison_button_tile s x hs hx st
  have hocc : st.pos.contains (some (dataCell s x 3))=false := by simpa [Array.contains_iff_mem] using hf
  have hg : (tapeBoard s).gates=[] := rfl
  simp only [phase,List.contains_nil,if_false,micro,hp,hn,hfloor,hbutton,hocc,hg,
    Option.bind_eq_bind,Option.some_bind,List.idxOf_nil,List.length_nil,Nat.not_lt_zero,ht]
  cases hr:st.red <;> rcases hx with rfl|rfl <;> simp [buttonValue,hr,permits,belt,Nat.xor_zero]
  all_goals rfl

-- The exterior need not remain on row 3 near the active window; it is
-- sufficient that no passive rabbit occupies this far rabbit's column.
theorem comparison_far_same (s x i : Nat) (hs:4≤s) (hx:5≤x∧x≤2*s) (st : State) (d : Dir)
    (hd:d=.up∨d=.down) (hi:i<st.pos.size) (ht:st.turn=0)
    (hp:st.pos.getD i none=some (dataCell s x 3))
    (hn:∀ j q,j≠i→st.pos.getD j none=some q→q%dataWidth s≠x) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st d=some st := by
  let u:=focusSwap st i
  have hui:i<u.pos.size := by rwa [focus_size]
  have hu0:0<u.pos.size := by omega
  have hui' : focusSwap u i=st := focus_involution st i hi
  have hfirst : u.pos.getD 0 none=some (dataCell s x 3) := by
    rw [←focus_lookup u i hui,hui']; exact hp
  let extra:=u.pos.toList.tail.toArray
  have hpos : u.pos=#[some (dataCell s x 3)]++extra := by
    apply Array.toList_inj.mp
    cases hlist:u.pos.toList with
    | nil =>
      have hzero:=congrArg List.length hlist
      have hz:u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hzero
      omega
    | cons a l =>
      have ha:a=some (dataCell s x 3) := by
        have hget:u.pos[0]?=some (some (dataCell s x 3)):=getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [extra,hlist,ha]
  have hstate:u=augment (oneData s x 3 st.red) extra := state_ext hpos rfl ht
  have hfree : ∀ y,some (dataCell s x y)∉extra := by
    intro y hm
    obtain ⟨j,hj,hq⟩:=focus_extra_origin st i _ hi hm
    have hh:=hn j _ hj hq
    rw [data_cell_col _ _ _ (by unfold dataWidth; omega)] at hh
    exact hh rfl
  have hFar : FarStep s (x:Int) d (x:Int) := by rcases hd with rfl|rfl <;> simp [FarStep] <;> omega
  have hC : farClear s x d extra := by rcases hd with rfl|rfl <;> simp [farClear,hfree]
  have he:=actual_far_extra_step s x x d st.red extra hFar hC
  rw [←hstate] at he
  have hF:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) d [] hui
  rw [hui',he] at hF
  simpa [hui'] using hF
end Bobbies
