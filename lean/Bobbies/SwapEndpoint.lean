import Bobbies.SwapMotion
import Bobbies.SwapFixed
namespace Bobbies
set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem slot_colors_force (f : Nat→Option Nat) (color : Nat→Bool→Bool) (is : List Nat) (r b : Bool)
    (h : ∀ x q, color x q=q ∨ color x q=b)
    (hforce : ∃ i, i∈is ∧ ∃ x, f i=some x ∧ ∀ q, color x q=b) :
    slotColors f color is r=b := by
  induction is generalizing r with
  | nil => simp at hforce
  | cons a as ih =>
    obtain ⟨i,hi,x,hx,hc⟩:=hforce
    simp only [List.mem_cons] at hi
    change slotColors f color as (match f a with | none=>r | some x=>color x r)=b
    rcases hi with rfl|hi
    · rw [hx]
      change slotColors f color as (color x r)=b
      rw [hc]
      clear ih hx hc x
      induction as with
      | nil=>rfl
      | cons j js ij =>
        change slotColors f color js (match f j with | none=>b | some x=>color x b)=b
        cases he:f j with
        | none=>exact ij
        | some y=>have hh : color y b=b := by rcases h y b with hh|hh <;> exact hh
                  change slotColors f color js (color y b)=b
                  rw [hh]; exact ij
    · exact ih _ ⟨i,hi,x,hx,hc⟩

theorem slot_colors_id (f : Nat→Option Nat) (color : Nat→Bool→Bool) (is : List Nat) (r : Bool)
    (h:∀ x q,color x q=q) : slotColors f color is r=r := by
  induction is generalizing r with
  | nil=>rfl
  | cons a as ih=>change slotColors f color as (match f a with | none=>r | some x=>color x r)=r
                  rw [ih]; cases he:f a <;> simp [h]

theorem swap_colors (f : Nat→Option Nat) (is : List Nat) (r : Bool) (k : Fin 7)
    (h3:∃ i,i∈is∧f i=some 3) (h5:∃ i,i∈is∧f i=some 5) :
    slotColors f (swapColor k.val) is r=swapRoundBit k.val r := by
  obtain ⟨k,hk⟩:=k
  have hh:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change _=true
    apply slot_colors_force _ _ _ _ _ (fun x q=>by cases q <;> by_cases h:x=3 <;> by_cases h':x=5 <;> simp [swapColor,swapBit,h,h'])
    obtain ⟨i,hi,hx⟩:=h3; exact ⟨i,hi,3,hx,by intro q; cases q <;> rfl⟩
  · change _=r
    apply slot_colors_id; intro x q; simp [swapColor,swapBit]
  · change _=false
    apply slot_colors_force _ _ _ _ _ (fun x q=>by cases q <;> by_cases h:x=3 <;> by_cases h':x=5 <;> simp [swapColor,swapBit,h,h'])
    obtain ⟨i,hi,hx⟩:=h5; exact ⟨i,hi,5,hx,by intro q; cases q <;> rfl⟩
  · change _=r
    apply slot_colors_id; intro x q; simp [swapColor,swapBit]
  · change _=true
    apply slot_colors_force _ _ _ _ _ (fun x q=>by cases q <;> by_cases h:x=3 <;> by_cases h':x=5 <;> simp [swapColor,swapBit,h,h'])
    obtain ⟨i,hi,hx⟩:=h5; exact ⟨i,hi,5,hx,by intro q; cases q <;> rfl⟩
  · change _=false
    apply slot_colors_force _ _ _ _ _ (fun x q=>by cases q <;> by_cases h:x=3 <;> by_cases h':x=5 <;> simp [swapColor,swapBit,h,h'])
    obtain ⟨i,hi,hx⟩:=h3; exact ⟨i,hi,3,hx,by intro q; cases q <;> rfl⟩
  · change _=r
    apply slot_colors_id; intro x q; simp [swapColor,swapBit]

theorem swap_color_far (k : Nat) (sent : Nat) (hs:7≤sent) (q:Bool) : swapColor k sent q=q := by
  simp [swapColor,show sent≠3 by omega,show sent≠5 by omega]

theorem split_fixed_swap (v : State) (d : Dir) (k sent : Nat) (hs:7≤sent)
    (hn:∀ a,fixedTick v 2 d=some a→normalizedGates a) :
    splitFixedRound v d (swapColor k) sent=fixedRound v d := by
  unfold splitFixedRound fixedRound
  cases he:fixedTick v 2 d with
  | none=>rfl
  | some a=>
    have ha:=hn a he
    have hEq : recolor a (swapColor k sent a.red)=a := by rw [swap_color_far k sent hs]; exact state_ext rfl rfl ha.symm
    simp [hEq]

theorem swap_slot_switch (s : Nat) (f : Nat→Option Nat) (k : Fin 7) (st : State)
    (hL:ringLayout s f) (hP:slotPattern s f (swapPoint s k.val) (s+4) st) :
    slotPattern s f (swapPoint s (k.val+1)) 0 st := by
  intro i; rw [hP i]
  by_cases hi:i<s+4
  · simp [swapPoint,hi]
  · simp [hL.2.2 i (by omega) (by omega)]

attribute [local irreducible] swapFixed

theorem swap_run_prefix (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (c sent : Nat)
    (hc:c=1590∨c=251) (hV:ringValid s f) (hF:ringFixedClear s f) (hL:ringLayout s f)
    (hFar:∀ i x,f i=some x→x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1)
    (h3:∃ i,i∈List.range' 0 (s-1)∧f i=some 3)
    (h5:∃ i,i∈List.range' 0 (s-1)∧f i=some 5)
    (hSent:f s=some sent) (hSentFar:7≤sent)
    (k : Nat) (hk:k≤7) (st : State) (hP:slotPattern s f (swapPoint s 0) 0 st)
    (hO:Owner s st) (hN:normalizedGates st) (hsize:st.pos.size=s+4)
    (hLive:4≤living (dataProjection s st)) (hView:fixedView s st=swapFixed c 0) :
    ∃ t, committedRun (actualPackA s) st ((swapDirs.toList.take k).map rotateDir)=some t ∧
      fixedView s t=swapFixed c k ∧ slotPattern s f (swapPoint s k) 0 t ∧
      Owner s t ∧ normalizedGates t ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  induction k with
  | zero=>exact ⟨st,rfl,hView,hP,hO,hN,hsize,rfl⟩
  | succ k ih=>
    have hkk:k<7:=by omega
    let K : Fin 7:=⟨k,hkk⟩
    obtain ⟨u,hu,hVu,hPu,hOu,hNu,hsu,hLu⟩:=ih (by omega)
    obtain ⟨hw,hn,hNorm,hFR,hn'⟩:=swap_fixed_each c hc K
    have hr:u.red=(swapFixed c k).red:=by have hh:=congrArg State.red hVu; exact hh
    have hcolor:=swap_colors f (List.range' 0 (s-1)) u.red K h3 h5
    have hNorm' : ∀ a,fixedTick (recolor (fixedView s u) (slotColors f (swapColor k) (List.range' 0 (s-1)) u.red)) 2 swapDirs[k]! =some a→normalizedGates a := by
      intro a ha; rw [hcolor,hVu,hr] at ha; exact hNorm a ha
    have hsplit : splitFixedRound (recolor (fixedView s u) (slotColors f (swapColor k) (List.range' 0 (s-1)) u.red)) swapDirs[k]! (swapColor k) sent=some (swapFixed c (k+1)) := by
      rw [split_fixed_swap _ _ _ _ hSentFar hNorm',hcolor,hVu,hr]
      exact hFR
    obtain ⟨t,ht,hVt,hPt,hOt,hbt,hst,hLt⟩:=actual_slot_round s hs f swapDirs[k]! (swapPoint s k) (swapColor k)
      u (swapFixed c (k+1)) sent hF hL hPu hOu hNu hsu (by rw [hLu]; exact hLive) hSent
      (fun st i x hp hx=>actual_swap_projected_phase s hs f K st i x hp hFar hV
        (by obtain ⟨j,_,hj⟩:=h3; exact ⟨j,hj⟩) (by obtain ⟨j,_,hj⟩:=h5; exact ⟨j,hj⟩) hx)
      hNorm' (by rw [hVu]; exact hw) hsplit
    have hmove : committedRun (actualPackA s) u [rotateDir swapDirs[k]!]=some t := by simp [committedRun,ht]
    have htake:swapDirs.toList.take (k+1)=swapDirs.toList.take k++[swapDirs[k]!] := by
      have hk':k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6:=by omega
      rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    refine ⟨t,?_,hVt,swap_slot_switch s f K t hL hPt,hOt,normalized_of_view s t _ hVt hn',hst,hLt.trans hLu⟩
    rw [htake,List.map_append,committed_append,hu]; exact hmove

end Bobbies

namespace Bobbies
theorem swap_start_point (s x : Nat) (hx : x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1) :
    swapPoint s 0 false x=dataCell s x 3 := by
  rcases hx with rfl|rfl|hx
  · rfl
  · rfl
  · simp [swapPoint,swapFarCol,show x≠3 by omega,show x≠5 by omega]

theorem swap_end_point (s x : Nat) (hx : x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1) :
    swapPoint s 7 false x=dataCell s (if x=3 then 4 else if x=5 then 2 else x-1) 3 := by
  rcases hx with rfl|rfl|hx
  · rfl
  · rfl
  · simp [swapPoint,swapFarCol,show x≠3 by omega,show x≠5 by omega]

theorem actual_swap_boundary (s : Nat) (hs:4≤s) (a b : Nat) (tail : List Nat) (c : Nat)
    (hc:c=1590∨c=251) (y : BoundaryState) (r : Bool)
    (hX:BoundaryValid s (a::b::tail,swapStart c)) (hY:BoundaryValid s y)
    (ha0:0<a) (hb0:0<b) (haS:a<s) (hbS:b<s)
    (hM:modelAtom r .swap (a::b::tail,swapStart c)=some y) :
    committedRun (actualPackA s) (encodeBoundary s (a::b::tail,swapStart c)) ((atomWord .swap).map rotateDir)=some (encodeBoundary s y) := by
  let xs:=a::b::tail
  let x : BoundaryState:=(xs,swapStart c)
  let st:=encodeBoundary s x
  let f:=boundaryColumn s xs
  let fR:=ringMove s .right f
  have hV:=boundary_column_valid s hs x hX
  have hF:=boundary_clear s hs xs
  have hLayout:=boundary_layout s xs
  have hE:=boundary_even s hs xs
  have hO:=boundary_owner s hs x hX
  have hP:=boundary_data s hs x hX
  have hview:=boundary_view s hs x hX.2.2.2.1
  have hsize:=boundary_size s hs x
  have hLive:4≤living (dataProjection s st) := by rw [boundary_live s hs x hX]; exact hs
  have hN:normalizedGates st := rfl
  have hV_R:=ring_move_valid s .right (Or.inr rfl) hs f hV
  have hF_R:=ring_move_clear s .right f hF
  have hLayout_R:=ring_move_layout s .right f hLayout
  have hab:a≠b:=by have h:=hX.2.1; simp [xs] at h; exact h.1.1
  have hia:xs.idxOf a=0:=by simp [xs]
  have hib:xs.idxOf b=1:=by simp [xs,List.idxOf_cons,show (a==b)=false by simp [hab]]
  let l:=s-1-a
  let j:=s-1-b
  have hl:l<s-1:=by unfold l; omega
  have hj:j<s-1:=by unfold j; omega
  have hL:f l=some 2:=by
    have hh:s-1-l=a:=by unfold l; omega
    simp [f,boundaryColumn,hl,hh,columnOf,hia]
  have hR:f j=some 4:=by
    have hh:s-1-j=b:=by unfold j; omega
    simp [f,boundaryColumn,hj,hh,columnOf,hib]
  have hFar : ∀ i x,fR i=some x→x=3∨x=5∨7≤x∧x≤2*s+1∧x%2=1 := by
    intro i v hv
    obtain ⟨w,hw,rfl⟩:=Option.map_eq_some'.mp hv
    have hh:=hV.1 i w hw
    have he:=hE i w hw
    simp [ringShift,shiftCol,physicalRight,show w≠2*s+1 by omega]
    omega
  have h3:∃ i,i∈List.range' 0 (s-1)∧fR i=some 3 := ⟨l,by simp; omega,by simp [fR,ringMove,hL,ringShift,shiftCol,physicalRight]; omega⟩
  have h5:∃ i,i∈List.range' 0 (s-1)∧fR i=some 5 := ⟨j,by simp; omega,by simp [fR,ringMove,hR,ringShift,shiftCol,physicalRight]; omega⟩
  obtain ⟨sent,hSent⟩:=hLayout_R.2.1
  have hSentFar:7≤sent:=by
    rcases hFar s sent hSent with h|h|h
    · obtain ⟨i,hi,hx⟩:=h3
      have he:=hV_R.2.1 i s 3 sent hx hSent (congrArg (ringColumn s) h.symm)
      simp at hi; omega
    · obtain ⟨i,hi,hx⟩:=h5
      have he:=hV_R.2.1 i s 5 sent hx hSent (congrArg (ringColumn s) h.symm)
      simp at hi; omega
    · exact h.1
  obtain ⟨hw,hFst,hn⟩:=swap_fixed_first c hc
  obtain ⟨u,hu,hVu,hPu,hOu,hbu,hsu,hLu⟩:=actual_ring_round s .right (Or.inr (Or.inl rfl)) hs f (by intro h; cases h)
    st (swapFixed c 0) hV hF hLayout hP hO (normalized_bound st hN) hsize hLive
    (by rw [show fixedView s st=swapStart c from hview]; exact hw)
    (by rw [show fixedView s st=swapStart c from hview]; exact hFst)
  have hP0:slotPattern s fR (swapPoint s 0) 0 u := by
    intro i; rw [hPu i]
    change (fR i).map (fun x=>dataCell s x 3)=(fR i).map (swapPoint s 0 false)
    cases he:fR i with
    | none=>simp [he]
    | some v=>simp [he,swap_start_point s v (hFar i v he)]
  obtain ⟨t,ht,hVt,hPt,hOt,hNt,hst,hLt⟩:=swap_run_prefix s hs fR c sent hc hV_R hF_R hLayout_R hFar h3 h5 hSent hSentFar 7 (by decide) u hP0 hOu
    (normalized_of_view s u _ hVu hn) hsu (by rw [hLu]; exact hLive) hVu
  have hmodel:=swap_fixed_last c hc
  have hYeq : y=(b::a::tail,swapFixed c 7) := by
    simp only [modelAtom,atomFixedRed,atomRing,frontSwap,hmodel,Option.map_some] at hM
    exact (Option.some.inj hM).symm
  subst y
  let y' : BoundaryState:=(b::a::tail,swapFixed c 7)
  have hYp:=boundary_data s hs y' hY
  have hCol : ∀ v, columnOf (b::a::tail) v=if columnOf xs v=2 then 4 else if columnOf xs v=4 then 2 else columnOf xs v := by
    intro v
    by_cases ha:v=a
    · subst v; simp [columnOf,xs,List.idxOf_cons,beq_eq_false_iff_ne.mpr hab,beq_eq_false_iff_ne.mpr (Ne.symm hab)]
    by_cases hb:v=b
    · subst v; simp [columnOf,xs,List.idxOf_cons,beq_eq_false_iff_ne.mpr hab,beq_eq_false_iff_ne.mpr (Ne.symm hab)]
    · simp [columnOf,xs,List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm ha),beq_eq_false_iff_ne.mpr (Ne.symm hb)]; split <;> first | omega | (split <;> omega)
  have hD : (dataProjection s t).pos=(dataProjection s (encodeBoundary s y')).pos := by
    apply Array.ext (by simp [dataProjection,hst,boundary_size s hs])
    intro i hi hj'
    have hh:=hPt i
    have hh':=hYp i
    have hix : ∀ v,v<s→swapPoint s 7 false (ringShift s .right (columnOf xs v)) = dataCell s (columnOf (b::a::tail) v) 3 := by
      intro v hv
      have hvM := hX.2.2.1 v hv
      have hidx : xs.idxOf v<xs.length := List.idxOf_lt_length hvM
      have hlen:xs.length=s:=hX.1
      have hbnd:2≤columnOf xs v ∧ columnOf xs v≤2*s ∧ columnOf xs v%2=0 := by
        unfold columnOf; omega
      have hs' : ringShift s .right (columnOf xs v)=columnOf xs v+1 := by
        simp [ringShift,shiftCol,physicalRight,show columnOf xs v≠2*s+1 by omega]
      rw [hs',swap_end_point s _ (by omega),hCol]
      split <;> split <;> simp_all <;> omega
    have heq : (dataProjection s t).pos.getD i none=(dataProjection s (encodeBoundary s y')).pos.getD i none := by
      rw [hh,hh']
      simp only [Nat.not_lt_zero,decide_false,if_false]
      change (ringMove s .right (boundaryColumn s xs) i).map (swapPoint s 7 false) =
        (boundaryColumn s (b::a::tail) i).map (fun v=>dataCell s v 3)
      unfold ringMove boundaryColumn
      split
      · simpa using congrArg some (hix (s-1-i) (by omega))
      · split
        · simpa using congrArg some (hix 0 (by omega))
        · rfl
    simpa [Array.getD,hi,hj'] using heq
  have hySz : y'.2.pos.size=4 := hY.2.2.2.1
  have hyView : fixedView s (encodeBoundary s y')=y'.2:=boundary_view s hs y' hySz
  have hYY : fixedView s t=y'.2 := by rw [hVt]
  have hF' : fixedView s t=fixedView s (encodeBoundary s y'):=hYY.trans hyView.symm
  have heq:t=encodeBoundary s y':=actual_view_ext s hs t _ hOt (boundary_owner s hs y' hY) (hst.trans (boundary_size s hs y').symm) hD hF'
  change committedRun (actualPackA s) st (([Dir.right]++swapDirs.toList.take 7).map rotateDir)=some _
  rw [List.map_append,committed_append]
  have hu' : committedRun (actualPackA s) st [rotateDir Dir.right]=some u := by simp [committedRun,hu]
  change (committedRun (actualPackA s) st [rotateDir Dir.right]).bind (fun z=>committedRun (actualPackA s) z ((swapDirs.toList.take 7).map rotateDir))=some _
  rw [hu',Option.some_bind,ht,heq]

end Bobbies
