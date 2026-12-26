import Bobbies.CompareProduct
namespace Bobbies

-- Fixed records have exactly one interposed data label: the sentinel.
-- The ordinary prefix may change the shared red bit; the reference guard
-- executes next, then the sentinel, then the three remaining fixed records.
def splitFixedRound (v : State) (d : Dir) (color : Nat→Bool→Bool) (sent : Nat) : Option State := do
  let a ← fixedTick v 2 d
  let b ← fixedTick (recolor a (color sent a.red)) 1 d
  let c ← fixedTick b 0 d
  fixedTick c 3 d

theorem actual_slot_serial_product (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir)
    (point : Bool→Nat→Nat) (color : Nat→Bool→Bool) (st v : State) (sent : Nat)
    (hF:ringFixedClear s f) (hLayout:ringLayout s f)
    (hP:slotPattern s f point 0 st) (hO:Owner s st) (hN:normalizedGates st)
    (hsize:st.pos.size=s+4) (hLive:4≤living (dataProjection s st)) (hSent:f s=some sent)
    (hPhase : ∀ st i x, slotPattern s f point i st → f i=some x →
      phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d =
        some (slotDataUpdate point color i x (dataProjection s st)))
    (hNorm : ∀ a, fixedTick (recolor (fixedView s st) (slotColors f color (List.range' 0 (s-1)) st.red)) 2 d=some a →
      normalizedGates a)
    (h : splitFixedRound (recolor (fixedView s st) (slotColors f color (List.range' 0 (s-1)) st.red)) d color sent=some v) :
    ∃ t, serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t ∧
      fixedView s t=v ∧ slotPattern s f point (s+4) t ∧ Owner s t ∧
      t.turn<16 ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨p,hpref,hFp,hPp,hOp,hNp,hsp,hLp⟩:=slot_data_prefix s hs f d point color 0 (s-1) st hF hP hO hN hLive hPhase
    (fun i _ hi=>hLayout.1 i (by omega))
  have hbp : p.turn<16 := by unfold normalizedGates at hNp; rw [hNp]; split <;> decide
  have hlp : 4≤living (dataProjection s p) := by rw [hLp]; exact hLive
  rw [←hFp] at h
  unfold splitFixedRound at h
  cases ha : fixedTick (fixedView s p) 2 d with
  | none=>simp [ha] at h
  | some a=>
    have hPp' : slotPattern s f point (requiredIndex s 2) p := by simpa [requiredIndex] using hPp
    obtain ⟨u1,h1,hv1,hP1,hO1,hb1,hs1,hL1⟩:=slot_fixed_tick s hs f 2 (by decide) p a d point hF hPp' hOp hbp hlp ha
    have hNu1 : normalizedGates u1 := by
      have hn:=hNorm a (by rw [←hFp]; exact ha)
      have ht : (fixedView s u1).turn=a.turn := congrArg State.turn hv1
      have hr : (fixedView s u1).red=a.red := congrArg State.red hv1
      change (fixedView s u1).turn=if (fixedView s u1).red then 15 else 0
      rw [ht,hr]; exact hn
    have hP1' : slotPattern s f point s u1 := by
      have hh : requiredIndex s 2+1=s := by simp [requiredIndex]; omega
      simpa [hh] using hP1
    obtain ⟨q,hq,hFq,hPq,hOq,hNq,hsq,hLq⟩:=slot_data_tick s hs f d point color u1 s sent hF hP1' hSent hO1 hNu1
      (by rw [hL1,hLp]; exact hLive) (hPhase u1 s sent hP1' hSent)
    have hbq : q.turn<16 := by unfold normalizedGates at hNq; rw [hNq]; split <;> decide
    have hred : (fixedView s u1).red=a.red := congrArg State.red hv1
    have hFq' : fixedView s q=recolor a (color sent a.red) := by
      rw [hFq,show u1.red=a.red from hred,hv1]
    simp only [ha,Option.bind_eq_bind,Option.some_bind] at h
    cases ha2 : fixedTick (recolor a (color sent a.red)) 1 d with
    | none=>simp [ha2] at h
    | some b=>
      have hPq' : slotPattern s f point (requiredIndex s 1) q := by simpa [requiredIndex] using hPq
      obtain ⟨u2,h2,hv2,hP2,hO2,hb2,hs2,hL2⟩:=slot_fixed_tick s hs f 1 (by decide) q b d point hF hPq' hOq hbq
        (by rw [hLq,hL1,hLp]; exact hLive) (hFq'.symm ▸ ha2)
      simp only [ha2,Option.bind_eq_bind,Option.some_bind] at h
      cases ha3 : fixedTick b 0 d with
      | none=>simp [ha3] at h
      | some c=>
        have hP2' : slotPattern s f point (requiredIndex s 0) u2 := by simpa [requiredIndex] using hP2
        obtain ⟨u3,h3,hv3,hP3,hO3,hb3,hs3,hL3⟩:=slot_fixed_tick s hs f 0 (by decide) u2 c d point hF hP2' hO2 hb2
          (by rw [hL2,hLq,hL1,hLp]; exact hLive) (hv2.symm ▸ ha3)
        simp only [ha3,Option.bind_eq_bind,Option.some_bind] at h
        have hP3' : slotPattern s f point (requiredIndex s 3) u3 := by simpa [requiredIndex] using hP3
        obtain ⟨t,h4,hv4,hP4,hO4,hb4,hs4,hL4⟩:=slot_fixed_tick s hs f 3 (by decide) u3 v d point hF hP3' hO3 hb3
          (by rw [hL3,hL2,hLq,hL1,hLp]; exact hLive) (hv3.symm ▸ h)
        have hfull : serial (actualPackA s) (rotateDir d) (actualFuel s) (List.range st.pos.size) st=some t := by
          rw [hsize,actual_serial_order s hs,serial_split]
          rw [show List.range (s-1)=List.range' 0 (s-1) by simp [List.range_eq_range'],hpref]
          change serial (actualPackA s) (rotateDir d) (actualFuel s) ([requiredIndex s 2]++[s]++[requiredIndex s 1]++[requiredIndex s 0]++[requiredIndex s 3]) p=some t
          rw [serial_split,serial_split,serial_split,serial_split,h1]
          simp only [Option.bind_eq_bind,Option.some_bind,hq,h2,h3,h4]
        have hPe : slotPattern s f point (s+4) t := by simpa [requiredIndex] using hP4
        exact ⟨t,hfull,hv4,hPe,hO4,hb4,(serial_size hfull).trans hsize,hL4.trans (hL3.trans (hL2.trans (hLq.trans (hL1.trans hLp))))⟩

theorem actual_slot_round (s : Nat) (hs:4≤s) (f : Nat→Option Nat) (d : Dir)
    (point : Bool→Nat→Nat) (color : Nat→Bool→Bool) (st v : State) (sent : Nat)
    (hF:ringFixedClear s f) (hLayout:ringLayout s f)
    (hP:slotPattern s f point 0 st) (hO:Owner s st) (hN:normalizedGates st)
    (hsize:st.pos.size=s+4) (hLive:4≤living (dataProjection s st)) (hSent:f s=some sent)
    (hPhase : ∀ st i x, slotPattern s f point i st → f i=some x →
      phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] (dataProjection s st) d =
        some (slotDataUpdate point color i x (dataProjection s st)))
    (hNorm : ∀ a, fixedTick (recolor (fixedView s st) (slotColors f color (List.range' 0 (s-1)) st.red)) 2 d=some a →
      normalizedGates a)
    (hw:fixedControllerNotGoal (fixedView s st)=true)
    (h : splitFixedRound (recolor (fixedView s st) (slotColors f color (List.range' 0 (s-1)) st.red)) d color sent=some v) :
    ∃ t, step (actualPackA s) st (rotateDir d)=(t,false) ∧ fixedView s t=v ∧ slotPattern s f point (s+4) t ∧
      Owner s t ∧ t.turn<16 ∧ t.pos.size=s+4 ∧ living (dataProjection s t)=living (dataProjection s st) := by
  obtain ⟨t,ht,hv,hP',hO',hb',hs',hL'⟩:=actual_slot_serial_product s hs f d point color st v sent
    hF hLayout hP hO hN hsize hLive hSent hPhase hNorm h
  have hl : lost (actualPackA s) st=false := by have h:=projection_le_live s st; simp [lost,actualPackA]; omega
  exact ⟨t,by unfold actualFuel at ht; simp [step,hl,view_not_won s hs st hO hw,ht],hv,hP',hO',hb',hs',hL'⟩

end Bobbies
