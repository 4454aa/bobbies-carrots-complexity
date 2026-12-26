import Bobbies.SentinelMotion
import Bobbies.SlotRound
set_option maxRecDepth 1024
set_option maxHeartbeats 0
namespace Bobbies

theorem odd_ring_left (s : Nat) (f : Nat→Option Nat) (hV:ringValid s f) (hE:evenColumns f) :
    oddRing s (ringMove s .left f) := by
  intro i x hx
  obtain ⟨a,ha,rfl⟩:=Option.map_eq_some'.mp hx
  have hr:=hV.1 i a ha
  have he:=hE i a ha
  simp [ringShift,shiftCol,physicalLeft,show a≠1 by omega]
  omega

theorem sent_start_pattern (s : Nat) (f : Nat→Option Nat) (st : State)
    (hP:ringPattern s .left f 0 st) : slotPattern s f (sentPoint s .down) 0 st := by
  intro i
  rw [hP i]
  simp [sentPoint]

theorem sent_switch_pattern (s : Nat) (f : Nat→Option Nat) (st : State)
    (hL:ringLayout s f) (hP:slotPattern s f (sentPoint s .down) (s+4) st) :
    slotPattern s f (sentPoint s .right) 0 st := by
  intro i; rw [hP i]
  by_cases hi:i<s+4
  · simp [sentPoint,hi]
  · simp [hL.2.2 i (by omega) (by omega)]

theorem sent_end_pattern (s : Nat) (f : Nat→Option Nat) (st : State) (hV:ringValid s f)
    (hL:ringLayout s f) (hE:evenColumns f)
    (hP:slotPattern s (ringMove s .left f) (sentPoint s .right) (s+4) st) :
    ringPattern s .right f 0 st := by
  intro i; rw [hP i]
  by_cases hi:i<s+4
  · cases he:f i with
    | none=>simp [ringMove,he]
    | some a=>
      have hr:=hV.1 i a he
      have hh:=hE i a he
      have hn:a≠1 := by omega
      simp [ringMove,ringShift,shiftCol,physicalLeft,he,hn,sentPoint,hi,show a-1+1=a by omega]
  · simp [hL.2.2 i (by omega) (by omega),ringMove]

theorem ring_move_rl_even (s : Nat) (f : Nat→Option Nat) (hV:ringValid s f) (hE:evenColumns f) :
    ringMove s .left (ringMove s .right f)=f := by
  funext i
  cases he:f i with
  | none=>simp [ringMove,he]
  | some a=>
    have hr:=hV.1 i a he
    have hh:=hE i a he
    simp only [ringMove,he,Option.map_some]
    change some (ringShift s .left (ringShift s .right a))=some a
    rw [mixedRL_col s a (by omega)]

theorem sent_colors_right (f : Nat→Option Nat) (is : List Nat) (r : Bool) :
    slotColors f (sentColor .right) is r=r := by
  induction is generalizing r with
  | nil=>rfl
  | cons i is ih=>
    change slotColors f (sentColor .right) is (match f i with | none=>r | some x=>sentColor .right x r)=r
    rw [ih]
    cases h:f i <;> simp [h,sentColor]

def sentStart (c : Nat) (b : Bool) : State := ⟨#[some c,some 1991,some 1936,some 1998],b,if b then 15 else 0⟩
def sentStartOK (c : Nat) (b : Bool) : Prop := c=1344∨c=1127∧b=false∨c=405∧b=true
def sentL (c : Nat) (b : Bool) : State := (fixedRound (sentStart c b) .left).getD (sentStart c b)
def sentRefD (c : Nat) (b q : Bool) : State := (fixedTick (recolor (sentL c b) q) 2 .down).getD (sentL c b)
def sentD (c : Nat) (b r : Bool) : State :=
  (splitFixedRound (recolor (sentL c b) false) .down (sentColor .down) (if r then 3 else 1)).getD (sentL c b)
def sentRefR (c : Nat) (b r : Bool) : State := (fixedTick (recolor (sentD c b r) r) 2 .right).getD (sentD c b r)
def sentR (c : Nat) (b r : Bool) : State :=
  (splitFixedRound (recolor (sentD c b r) r) .right (sentColor .right) 1).getD (sentD c b r)
def sentRR (c : Nat) (b r : Bool) : State := (fixedRound (sentR c b r) .right).getD (sentR c b r)
def sentFinal (c : Nat) (b r : Bool) : State := (fixedRound (sentRR c b r) .left).getD (sentRR c b r)

theorem sent_fixed_bridge (c : Nat) (b : Bool) (hc:sentStartOK c b) (r q : Bool) :
    fixedControllerNotGoal (sentStart c b)=true ∧
    fixedRound (sentStart c b) .left=some (sentL c b) ∧
    normalizedGates (sentL c b) ∧ fixedControllerNotGoal (sentL c b)=true ∧
    fixedTick (recolor (sentL c b) q) 2 .down=some (sentRefD c b q) ∧ normalizedGates (sentRefD c b q) ∧
    splitFixedRound (recolor (sentL c b) q) .down (sentColor .down) (if r then 3 else 1)=some (sentD c b r) ∧
    (sentD c b r).red=r ∧ normalizedGates (sentD c b r) ∧ fixedControllerNotGoal (sentD c b r)=true ∧
    fixedTick (recolor (sentD c b r) r) 2 .right=some (sentRefR c b r) ∧ normalizedGates (sentRefR c b r) ∧
    splitFixedRound (recolor (sentD c b r) r) .right (sentColor .right) 1=some (sentR c b r) ∧
    fixedControllerNotGoal (sentR c b r)=true ∧
    normalizedGates (sentR c b r) ∧ fixedRound (sentR c b r) .right=some (sentRR c b r) ∧
    normalizedGates (sentRR c b r) ∧ fixedControllerNotGoal (sentRR c b r)=true ∧
    fixedRound (sentRR c b r) .left=some (sentFinal c b r) ∧
    atomicFixed .sentinel r (sentStart c b)=some (sentFinal c b r) := by
  unfold sentStartOK at hc
  unfold normalizedGates
  rcases hc with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases r <;> cases q
  all_goals try cases b
  all_goals native_decide

theorem sentSplitD (c : Nat) (b : Bool) (hc:sentStartOK c b) (q : Bool) (x : Nat) :
    splitFixedRound (recolor (sentL c b) q) .down (sentColor .down) x=some (sentD c b (x != 1)) := by
  have h:=sent_fixed_bridge c b hc (x != 1) q
  have hh:=h.2.2.2.2.2.2.1
  by_cases he:x=1
  · subst x; simpa using hh
  · have hneq : (x != 1)=true := by simp [he]
    rw [hneq] at hh ⊢
    simpa [splitFixedRound,sentColor,he] using hh

theorem sentSplitR (c : Nat) (b r : Bool) (hc:sentStartOK c b) (x : Nat) :
    splitFixedRound (recolor (sentD c b r) r) .right (sentColor .right) x=some (sentR c b r) := by
  have h:=sent_fixed_bridge c b hc r false
  simpa [splitFixedRound,sentColor] using h.2.2.2.2.2.2.2.2.2.2.2.2.1


theorem normalized_of_view (s : Nat) (st v : State) (h : fixedView s st=v) (hn : normalizedGates v) :
    normalizedGates st := by
  have ht : (fixedView s st).turn=v.turn := congrArg State.turn h
  have hr : (fixedView s st).red=v.red := congrArg State.red h
  unfold normalizedGates at hn ⊢
  change (fixedView s st).turn=if (fixedView s st).red then 15 else 0
  rw [ht,hr]; exact hn

theorem normalized_bound (st : State) (h:normalizedGates st) : st.turn<16 := by
  unfold normalizedGates at h; rw [h]; split <;> decide

theorem sentinel_column_flag (s : Nat) (hs:4≤s) (xs : List Nat) (v : State) (hV:BoundaryValid s (xs,v)) :
    ∃ k, ringMove s .left (boundaryColumn s xs) s=some k ∧ (k != 1)=(xs.headD 0 != 0) := by
  have h0 := hV.2.2.1 0 (by omega)
  have hi:=List.idxOf_lt_length h0
  have hlen:=hV.1
  simp only [Prod.fst] at hi hlen
  have hx : columnOf xs 0≠1 := by unfold columnOf; omega
  refine ⟨columnOf xs 0-1,?_,?_⟩
  · simp [ringMove,boundaryColumn,show ¬s<s-1 by omega,ringShift,shiftCol,physicalLeft,hx]
  · cases xs with
    | nil=>simp at h0
    | cons a as=>
      by_cases h:a=0
      · subst a; simp [columnOf]
      · have hneq:(a==0)=false := by simp [h]
        have hi' : (a::as).idxOf 0=as.idxOf 0+1 := by simp [List.idxOf_cons,hneq]
        have h1 : columnOf (a::as) 0-1≠1 := by unfold columnOf; rw [hi']; omega
        apply Bool.eq_iff_iff.mpr
        simp [bne_iff_ne,h,h1]

attribute [irreducible] sentL sentRefD sentD sentRefR sentR sentRR sentFinal

theorem actual_sentinel_boundary (s : Nat) (hs:4≤s) (xs : List Nat) (c : Nat) (b r : Bool)
    (hc:sentStartOK c b) (y : BoundaryState) (hX:BoundaryValid s (xs,sentStart c b)) (hY:BoundaryValid s y)
    (hr:r=(xs.headD 0 != 0))
    (hM:modelAtom r .sentinel (xs,sentStart c b)=some y) :
    committedRun (actualPackA s) (encodeBoundary s (xs,sentStart c b)) ((letters "LDRRL").map rotateDir)=some (encodeBoundary s y) := by
  let x : BoundaryState:=(xs,sentStart c b)
  let st:=encodeBoundary s x
  let f:=boundaryColumn s xs
  let fL:=ringMove s .left f
  let fR:=ringMove s .right f
  have hV:=boundary_column_valid s hs x hX
  have hF:=boundary_clear s hs xs
  have hLayout:=boundary_layout s xs
  have hE:=boundary_even s hs xs
  have hO:=boundary_owner s hs x hX
  have hP:=boundary_data s hs x hX
  have hP0:=ring_pattern_zero_change s .right .left f st hP
  have hview:=boundary_view s hs x hX.2.2.2.1
  have hsize:=boundary_size s hs x
  have hLive:4≤living (dataProjection s st) := by rw [boundary_live s hs x hX]; exact hs
  have hN:normalizedGates st := rfl
  obtain ⟨hW0,hLstep,hNL,hWL,hRefD,hNRefD,hDstep,hrD,hND,hWD,hRefR,hNRefR,hRstep,hWR,hNR,hRRstep,hNRR,hWRR,hFstep,hModel⟩:=sent_fixed_bridge c b hc r false
  have hV_L:=ring_move_valid s .left (Or.inl rfl) hs f hV
  have hF_L:=ring_move_clear s .left f hF
  have hLayout_L:=ring_move_layout s .left f hLayout
  have hOdd:=odd_ring_left s f hV hE
  obtain ⟨sent,hSent,hFlag⟩:=sentinel_column_flag s hs xs (sentStart c b) hX
  have hSentFlag : (sent != 1)=r := hFlag.trans hr.symm
  obtain ⟨u,hu,hVu,hPu,hOu,hbu,hsu,hLu⟩:=actual_ring_round s .left (Or.inl rfl) hs f (by intro h; cases h)
    st (sentL c b) hV hF hLayout hP0 hO (normalized_bound st hN) hsize hLive
    (by rw [show fixedView s st=sentStart c b from hview]; exact hW0)
    (by rw [show fixedView s st=sentStart c b from hview]; exact hLstep)
  have hNu:=normalized_of_view s u _ hVu hNL
  have hPD:=sent_start_pattern s fL u hPu
  let q:=slotColors fL (sentColor .down) (List.range' 0 (s-1)) u.red
  obtain ⟨_,_,_,_,hRefDq,hNRefDq,_,_⟩:=sent_fixed_bridge c b hc r q
  have hNormD : ∀ a,fixedTick (recolor (fixedView s u) q) 2 .down=some a→normalizedGates a := by
    intro a ha
    rw [hVu,hRefDq] at ha
    have he:=Option.some.inj ha
    rw [←he]; exact hNRefDq
  have hfixedD : splitFixedRound (recolor (fixedView s u) q) .down (sentColor .down) sent=some (sentD c b r) := by
    rw [hVu]
    have hh:=sentSplitD c b hc q sent
    rw [hSentFlag] at hh; exact hh
  obtain ⟨v,hv,hVv,hPv,hOv,hbv,hsv,hLv⟩:=actual_slot_round s hs fL .down (sentPoint s .down) (sentColor .down)
    u (sentD c b r) sent hF_L hLayout_L hPD hOu hNu hsu (by rw [hLu]; exact hLive) hSent
    (fun st i x hP hx=>sentinel_projected_phase s hs fL .down (Or.inl rfl) hV_L hOdd st i x hP hx)
    hNormD (by rw [hVu]; exact hWL) hfixedD
  have hNv:=normalized_of_view s v _ hVv hND
  have hPR:=sent_switch_pattern s fL v hLayout_L hPv
  have hvr : (fixedView s v).red=(sentD c b r).red := congrArg State.red hVv
  have hvr' : v.red=r := hvr.trans hrD
  have hNormR : ∀ a,fixedTick (recolor (fixedView s v) (slotColors fL (sentColor .right) (List.range' 0 (s-1)) v.red)) 2 .right=some a→normalizedGates a := by
    intro a ha; rw [hVv,sent_colors_right,hvr',hRefR] at ha
    have he:=Option.some.inj ha; rw [←he]; exact hNRefR
  have hfixedR : splitFixedRound (recolor (fixedView s v) (slotColors fL (sentColor .right) (List.range' 0 (s-1)) v.red)) .right (sentColor .right) sent=some (sentR c b r) := by
    rw [hVv,sent_colors_right,hvr']; exact sentSplitR c b r hc sent
  obtain ⟨p,hp,hVp,hPp,hOp,hbp,hsp,hLp⟩:=actual_slot_round s hs fL .right (sentPoint s .right) (sentColor .right)
    v (sentR c b r) sent hF_L hLayout_L hPR hOv hNv hsv (by rw [hLv,hLu]; exact hLive) hSent
    (fun st i x hP hx=>sentinel_projected_phase s hs fL .right (Or.inr rfl) hV_L hOdd st i x hP hx)
    hNormR (by rw [hVv]; exact hWD) hfixedR
  have hPf:=sent_end_pattern s f p hV hLayout hE hPp
  obtain ⟨z,hz,hVz,hPz,hOz,hbz,hsz,hLz⟩:=actual_ring_round s .right (Or.inr (Or.inl rfl)) hs f (by intro h; cases h)
    p (sentRR c b r) hV hF hLayout hPf hOp hbp hsp (by rw [hLp,hLv,hLu]; exact hLive)
    (by rw [hVp]; exact hWR)
    (by rw [hVp]; exact hRRstep)
  obtain ⟨t,ht,hVt,hPt,hOt,hbt,hst,hLt⟩:=actual_ring_round s .left (Or.inl rfl) hs fR (by intro h; cases h)
    z (sentFinal c b r) (ring_move_valid s .right (Or.inr rfl) hs f hV) (ring_move_clear s .right f hF)
    (ring_move_layout s .right f hLayout) (ring_pattern_zero_change s .right .left fR z hPz) hOz hbz hsz
    (by rw [hLz,hLp,hLv,hLu]; exact hLive)
    (by rw [hVz]; exact hWRR)
    (by rw [hVz]; exact hFstep)
  have hYeq : y=(xs,sentFinal c b r) := by
    simp only [modelAtom,atomFixedRed,atomRing,hModel,Option.map_some] at hM
    exact (Option.some.inj hM).symm
  subst y
  have hPt' : ringPattern s .right f 0 t := by
    have hh:=ring_move_rl_even s f hV hE
    change ringPattern s .left (ringMove s .left (ringMove s .right f)) 0 t at hPt
    rw [hh] at hPt
    exact ring_pattern_zero_change s .left .right f t hPt
  let y' : BoundaryState:=(xs,sentFinal c b r)
  change BoundaryValid s y' at hY
  have hYp:=boundary_data s hs y' hY
  have hD : (dataProjection s t).pos=(dataProjection s (encodeBoundary s y')).pos := by
    apply Array.ext (by simp [dataProjection,hst,boundary_size s hs])
    intro i hi hj
    have hh:=(hPt' i).trans (hYp i).symm
    simpa [Array.getD,hi,hj] using hh
  have hYsz : y'.2.pos.size=4 := hY.2.2.2.1
  have hyView : fixedView s (encodeBoundary s y')=y'.2 := boundary_view s hs y' hYsz
  have hYY : fixedView s t=y'.2 := by rw [hVt]
  have hF' : fixedView s t=fixedView s (encodeBoundary s y') := hYY.trans hyView.symm
  have hsize' : t.pos.size=(encodeBoundary s y').pos.size := hst.trans (boundary_size s hs y').symm
  have heq : t=encodeBoundary s y' := actual_view_ext s hs t _ hOt (boundary_owner s hs y' hY) hsize' hD hF'
  change committedRun (actualPackA s) st ([.left,.down,.right,.right,.left].map rotateDir)=some _
  simp only [List.map_cons,List.map_nil,committedRun,hu,hv,hp,hz,ht,heq,Bool.false_eq_true,if_false]
  rfl

end Bobbies
