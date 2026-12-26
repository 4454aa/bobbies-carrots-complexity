import Bobbies.SentinelPlan
import Bobbies.SwapLocal
namespace Bobbies
set_option maxHeartbeats 700000

def swapFarCol (k x : Nat) := if k=0∨k=1∨k=4 then x else x-1
def swapPoint (s k : Nat) (done : Bool) (x : Nat) :=
  let t:=if done then k+1 else k
  if x=3 then widen windowBoard.width (tapeBoard s).width (swapLoc t true)
  else if x=5 then widen windowBoard.width (tapeBoard s).width (swapLoc t false)
  else dataCell s (swapFarCol t x) 3

def swapColor (k x : Nat) (r : Bool) := if x=3 then swapBit k true r else if x=5 then swapBit k false r else r

theorem swap_local_shape (k : Fin 7) (left otherDone r : Bool) :
    (swapLocalBefore k.val left otherDone r).pos.size=2 ∧ lost windowBoard (swapLocalBefore k.val left otherDone r)=false := by
  revert k left otherDone r; native_decide

theorem swap_near_point (s : Nat) (k : Fin 7) (left done : Bool) :
    swapPoint s k.val done (if left then 3 else 5)=widen windowBoard.width (tapeBoard s).width (swapLoc (if done then k.val+1 else k.val) left) := by
  cases left <;> cases done <;> simp [swapPoint]

theorem swap_far_exterior (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (k : Fin 7) (cut : Nat) (st : State)
    (hP:slotPattern s f (swapPoint s k.val) cut st)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1)
    (i j : Nat) (hi:f i=some 3) (hj:f j=some 5) (hV:ringValid s f)
    (a q : Nat) (hai:a≠i) (haj:a≠j) (hq:(dataProjection s st).pos.getD a none=some q) :
    6≤q%(tapeBoard s).width := by
  rw [hP a] at hq
  obtain ⟨x,hx,rfl⟩:=Option.map_eq_some'.mp hq
  rcases hFar a x hx with rfl|rfl|h
  · exact False.elim (hai (hV.2.1 a i 3 3 hx hi rfl))
  · exact False.elim (haj (hV.2.1 a j 5 5 hx hj rfl))
  · simp only [swapPoint,show x≠3 by omega,show x≠5 by omega,if_false]
    have he:∀ t,6≤swapFarCol t x ∧ swapFarCol t x<dataWidth s := by
      intro t; unfold swapFarCol dataWidth; split <;> omega
    have hh:=he (if decide (a<cut) then k.val+1 else k.val)
    change 6≤dataCell s _ 3%dataWidth s
    rw [data_cell_col s _ 3 hh.2]; exact hh.1

-- Local swap phase: the physical active pair is selected by record identity,
-- not by its order in the input array; all remaining records are outside
-- the certified first six columns.
theorem actual_swap_near_phase (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (k : Fin 7)
    (st : State) (i j : Nat) (left : Bool)
    (hP:slotPattern s f (swapPoint s k.val) i st)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1)
    (hi:f i=some (if left then 3 else 5)) (hj:f j=some (if left then 5 else 3))
    (hV:ringValid s f) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) swapDirs[k.val]! =
      some (slotDataUpdate (swapPoint s k.val) (swapColor k.val) i (if left then 3 else 5) (dataProjection s st)) := by
  let u:=dataProjection s st
  let l:=swapLocalBefore k.val left (decide (j<i)) u.red
  let v:=swapLocalAfter k.val left (decide (j<i)) u.red
  have hne:i≠j := by intro hn; subst j; cases left <;> simp_all
  have hpi : u.pos.getD i none=some (swapPoint s k.val false (if left then 3 else 5)) := by rw [hP i,hi]; simp
  have hpj : u.pos.getD j none=some (swapPoint s k.val (decide (j<i)) (if !left then 3 else 5)) := by rw [hP j,hj]; cases left <;> rfl
  have hii:i<u.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpi)).1
  have hjj:j<u.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hpj)).1
  have h0:u.pos.getD i none=(relabel (widen windowBoard.width (tapeBoard s).width) l).pos.getD 0 none := by
    rw [hpi,swap_near_point]; rfl
  have h1:u.pos.getD j none=(relabel (widen windowBoard.width (tapeBoard s).width) l).pos.getD 1 none := by
    rw [hpj,swap_near_point]; rfl
  have he : ∀ a q,a≠i→a≠j→u.pos.getD a none=some q→6≤q%(tapeBoard s).width := by
    intro a q ha hb hq
    cases left
    · exact swap_far_exterior s hs f k i st hP hFar j i hj hi hV a q hb ha hq
    · exact swap_far_exterior s hs f k i st hP hFar i j hi hj hV a q ha hb hq
  have hS:=swap_local_shape k left (decide (j<i)) u.red
  have hM:=swap_local_micro k left (decide (j<i)) u.red
  obtain ⟨t,ht,hRel⟩:=actual_local_pair_at_indices s hs i j 6 16 u l v swapDirs[k.val]! hii hjj hne hS.1 hS.2 h0 h1 rfl rfl he hM.1 hM.2
  have hfuel:16≤(tapeBoard s).grid.size*8+1 := by simp [tapeBoard]; omega
  rw [phase_fuel_mono _ _ _ _ _ _ _ _ hfuel ht]
  have hsz:=phase_size ht
  have hti:i<t.pos.size := by omega
  have htj:j<t.pos.size := by omega
  have hnew : t.pos.getD i none=some (swapPoint s k.val true (if left then 3 else 5)) := by
    have hh:=congrArg (fun z : State=>z.pos.getD 0 none) hRel
    change (pairFocus t i j).pos.getD 0 none=(augment (relabel (widen windowBoard.width (tapeBoard s).width) v) (pairExtra u i j)).pos.getD 0 none at hh
    rw [pairFocus_lookup t i j 0 hti htj hne,pairIndex_zero i j hne] at hh
    rw [swap_near_point]
    have hget : (augment (relabel (widen windowBoard.width (tapeBoard s).width) v) (pairExtra u i j)).pos.getD 0 none=some (widen windowBoard.width (tapeBoard s).width (swapLoc (k.val+1) left)) := by
      simp [augment,relabel,v,swapLocalAfter,Array.getD]
    exact hh.trans hget
  have hred:t.red=swapColor k.val (if left then 3 else 5) u.red := by
    have hh:=congrArg State.red hRel
    cases left <;> simpa [pairFocus,restSwap,focusSwap,augment,relabel,v,swapLocalAfter,swapColor] using hh
  congr
  apply state_ext
  · apply Array.ext (by simp [slotDataUpdate,Array.set!,hsz,u])
    intro a ha hb
    by_cases h:a=i
    · subst a; simpa [slotDataUpdate,Array.set!,Array.getD,hti,hii] using hnew
    · have hh:=phase_other_index (tapeBoard s) u t i a 16 [] swapDirs[k.val]! (Ne.symm h) ht
      have ha' : a<u.pos.size := by omega
      simp only [Array.getD,ha,ha',if_true] at hh
      change t.pos[a]= (u.pos.set! i (some (swapPoint s k.val true (if left then 3 else 5))))[a]
      simpa [Array.set!,Array.getElem_setIfInBounds_ne,Ne.symm h,ha'] using hh
  · exact hred
  · have hh:=congrArg State.turn hRel
    exact hh

-- One physical far-floor phase with an arbitrary list of passive records.
-- The hypotheses only constrain cells touched by that phase.
theorem swap_far_focus (s x y i : Nat) (st : State) (d : Dir)
    (hp:st.pos.getD i none=some (dataCell s x 3)) (ht:st.turn=0)
    (hFar:FarStep s (x:Int) d (y:Int))
    (hfree : ∀ j q,j≠i→st.pos.getD j none=some q→
      q%dataWidth s≠y ∧ (d=.up∨d=.down→q%dataWidth s≠x)) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st d=
      some {st with pos:=st.pos.set! i (some (dataCell s y 3))} := by
  have hi:i<st.pos.size := (Array.getElem?_eq_some_iff.mp (getD_some hp)).1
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
      have hz:=congrArg List.length hlist
      have hz' : u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hz
      omega
    | cons a l =>
      have ha:a=some (dataCell s x 3) := by
        have hget:u.pos[0]?=some (some (dataCell s x 3)):=getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [extra,hlist,ha]
  have hstate:u=augment (oneData s x 3 st.red) extra := state_ext hpos rfl ht
  have hbounds : x<dataWidth s ∧ y<dataWidth s := by cases d <;> simp [FarStep,dataWidth] at * <;> omega
  have hclear : ∀ a b,a<dataWidth s→(a=y∨a=x∧(d=.up∨d=.down))→some (dataCell s a b)∉extra := by
    intro a b ha hb hm
    obtain ⟨j,hj,hq⟩:=focus_extra_origin st i _ hi hm
    have hh:=hfree j _ hj hq
    rw [data_cell_col _ _ _ ha] at hh
    rcases hb with rfl|⟨rfl,h⟩
    · exact hh.1 rfl
    · exact hh.2 h rfl
  have hc:farClear s x d extra := by
    cases d <;> simp [FarStep] at hFar
    · exact ⟨hclear x 2 hbounds.1 (Or.inr ⟨rfl,Or.inl rfl⟩),hclear x 3 hbounds.1 (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
    · exact hclear x 4 hbounds.1 (Or.inr ⟨rfl,Or.inr rfl⟩)
    · have he:y=x-1:=by omega
      simp only [farClear,←he]; exact hclear y 3 hbounds.2 (Or.inl rfl)
    · have he:y=x+1:=by omega
      simp only [farClear,←he]; exact hclear y 3 hbounds.2 (Or.inl rfl)
  have he:=actual_far_extra_step s x y d st.red extra hFar hc
  rw [←hstate] at he
  have hF:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) d [] hui
  rw [hui',he] at hF
  have hU : augment (oneData s y 3 st.red) extra={u with pos:=u.pos.set! 0 (some (dataCell s y 3))} := by
    refine state_ext ?_ rfl ?_
    · rw [hpos]; simp [augment,oneData,Array.set!,Array.setIfInBounds_append]
    · exact ht.symm
  rw [hU] at hF
  have hp' : (focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s y 3))} i).pos=st.pos.set! i (some (dataCell s y 3)) := by
    rw [←focus_write u i hui, hui']
  have heq : focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s y 3))} i={st with pos:=st.pos.set! i (some (dataCell s y 3))} := state_ext hp' rfl rfl
  change phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st d=some (focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s y 3))} i) at hF
  rw [heq] at hF
  exact hF

theorem swap_far_step (s x : Nat) (k : Fin 7) (hx:7≤x∧x≤2*s+1∧x%2=1) :
    FarStep s (swapFarCol k.val x:Int) swapDirs[k.val]! (swapFarCol (k.val+1) x:Int) := by
  obtain ⟨k,hk⟩:=k
  have h:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [swapFarCol,swapDirs,FarStep] <;> omega

theorem swap_point_far_column (s k x : Nat) (done : Bool) (hx:7≤x∧x≤2*s+1) :
    swapPoint s k done x%dataWidth s=swapFarCol (if done then k+1 else k) x := by
  simp only [swapPoint,show x≠3 by omega,show x≠5 by omega,if_false]
  rw [data_cell_col]; cases done <;> simp only [Bool.false_eq_true,if_false,if_true,swapFarCol,dataWidth] <;> split <;> omega

theorem swap_point_near_column (s : Nat) (hs:4≤s) (k : Fin 7) (done left : Bool) :
    swapPoint s k.val done (if left then 3 else 5)%dataWidth s<6 := by
  rw [swap_near_point]
  change widen 6 (dataWidth s) _%dataWidth s<6
  rw [widen_column (by decide : 0<6) (by unfold dataWidth; omega)]
  exact Nat.mod_lt _ (by decide)

theorem swap_far_disjoint (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (k : Fin 7) (st : State) (i x : Nat)
    (hP:slotPattern s f (swapPoint s k.val) i st)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1)
    (hV:ringValid s f) (hx:f i=some x) (h:7≤x∧x≤2*s+1∧x%2=1)
    (j q : Nat) (hne:j≠i) (hq:(dataProjection s st).pos.getD j none=some q) :
    q%dataWidth s≠swapFarCol k.val x ∧ q%dataWidth s≠swapFarCol (k.val+1) x := by
  rw [hP j] at hq
  obtain ⟨y,hy,rfl⟩:=Option.map_eq_some'.mp hq
  rcases hFar j y hy with rfl|rfl|hy'
  · have hc:=swap_point_near_column s hs k (decide (j<i)) true
    change swapPoint s k.val (decide (j<i)) 3%dataWidth s<6 at hc
    unfold swapFarCol; split <;> split <;> omega
  · have hc:=swap_point_near_column s hs k (decide (j<i)) false
    change swapPoint s k.val (decide (j<i)) 5%dataWidth s<6 at hc
    unfold swapFarCol; split <;> split <;> omega
  · rw [swap_point_far_column s k.val y (decide (j<i)) ⟨hy'.1,hy'.2.1⟩]
    have hxy:x≠y := by intro he; subst y; exact hne (hV.2.1 j i x x hy hx rfl)
    have hh:∀ t,swapFarCol t y=y∨swapFarCol t y=y-1 := by intro t; unfold swapFarCol; split <;> simp
    rcases hh (if decide (j<i) then k.val+1 else k.val) with he|he <;> rw [he] <;> unfold swapFarCol <;> split <;> split <;> omega

theorem actual_swap_far_phase (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (k : Fin 7) (st : State) (i x : Nat)
    (hP:slotPattern s f (swapPoint s k.val) i st)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1)
    (hV:ringValid s f) (hx:f i=some x) (h:7≤x∧x≤2*s+1∧x%2=1) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) swapDirs[k.val]! =
      some (slotDataUpdate (swapPoint s k.val) (swapColor k.val) i x (dataProjection s st)) := by
  have hp:(dataProjection s st).pos.getD i none=some (dataCell s (swapFarCol k.val x) 3) := by
    rw [hP i,hx]; simp [swapPoint,show x≠3 by omega,show x≠5 by omega]
  have hh:=swap_far_focus s (swapFarCol k.val x) (swapFarCol (k.val+1) x) i (dataProjection s st) swapDirs[k.val]! hp rfl
    (swap_far_step s x k h) (fun j q hji hq=>let he:=swap_far_disjoint s hs f k st i x hP hFar hV hx h j q hji hq; ⟨he.2,fun _=>he.1⟩)
  simpa [slotDataUpdate,swapPoint,swapColor,show x≠3 by omega,show x≠5 by omega] using hh

theorem actual_swap_projected_phase (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (k : Fin 7)
    (st : State) (i x : Nat) (hP:slotPattern s f (swapPoint s k.val) i st)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1)
    (hV:ringValid s f) (h3:∃ j,f j=some 3) (h5:∃ j,f j=some 5) (hx:f i=some x) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) swapDirs[k.val]! =
      some (slotDataUpdate (swapPoint s k.val) (swapColor k.val) i x (dataProjection s st)) := by
  have hFar':∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1 := by
    intro j y hy; rcases hFar j y hy with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)
  rcases hFar i x hx with rfl|rfl|h
  · obtain ⟨j,hj⟩:=h5
    exact actual_swap_near_phase s hs f k st i j true hP hFar' hx hj hV
  · obtain ⟨j,hj⟩:=h3
    exact actual_swap_near_phase s hs f k st i j false hP hFar' hx hj hV
  · exact actual_swap_far_phase s hs f k st i x hP hFar hV hx h
end Bobbies
