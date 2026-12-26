import Bobbies.TapeGeometry

namespace Bobbies
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The left comparison window is pinned; the reference guard is moved
-- with the far end of the data tape. The split is the wall column x=6.
def gap (s : Nat) := 2*s-3
def wideWidth (s : Nat) := 15+gap s
def insertCol (s x : Nat) : Nat := if x<6 then x else x+gap s
def sentinelEmbed (s p : Nat) : Nat := insertCol s (p%15)+wideWidth s*(p/15)

theorem col_lt (s x : Nat) (h : x<15) : insertCol s x<wideWidth s := by
  unfold insertCol wideWidth
  split <;> omega

theorem col_inj (s x y : Nat) (h : insertCol s x=insertCol s y) : x=y := by
  unfold insertCol at h
  split at h <;> split at h <;> omega

theorem embed_col (s p : Nat) : sentinelEmbed s p % wideWidth s = insertCol s (p%15) := by
  simp [sentinelEmbed,Nat.mod_eq_of_lt (col_lt s _ (Nat.mod_lt _ (by decide)))]

theorem embed_row (s p : Nat) : sentinelEmbed s p / wideWidth s = p/15 := by
  have hp : 0<wideWidth s := by unfold wideWidth; omega
  simp [sentinelEmbed,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (col_lt s _ (Nat.mod_lt _ (by decide)))]

theorem sentinel_injective (s : Nat) :
    ∀ p q, sentinelEmbed s p=sentinelEmbed s q → p=q := by
  intro p q h
  have hc:=congrArg (·%wideWidth s) h
  have hr:=congrArg (·/wideWidth s) h
  simp only [embed_col,embed_row] at hc hr
  have hp:=Nat.mod_add_div p 15
  have hq:=Nat.mod_add_div q 15
  have he:=col_inj s _ _ hc
  omega

def sentinelWide (s : Nat) : Board :=
  let w:=wideWidth s
  ⟨w,10,Array.ofFn (n:=w*10) (fun i =>
    let x:=i.val%w
    let y:=i.val/w
    if x<2*s+3 then tapeChar s x y
    else sentinelChart.grid.getD ((x-gap s)+15*y) '#'),
    sentinelChart.gates.map (sentinelEmbed s), sentinelChart.goals.map (sentinelEmbed s)⟩

theorem sentinel_near_char :
    (List.range 150).all (fun p =>
      if p%15<6 then sentinelChart.grid.getD p '#' == tapeChar 4 (p%15) (p/15)
      else true)=true := by native_decide

theorem sentinel_lookup (s p : Nat) (hp : p<wideWidth s*10) :
    (sentinelWide s).grid.getD p '#' =
       (if p%wideWidth s<2*s+3 then tapeChar s (p%wideWidth s) (p/wideWidth s)
        else sentinelChart.grid.getD ((p%wideWidth s-gap s)+15*(p/wideWidth s)) '#') := by
  simp [sentinelWide,Array.getD,hp]

theorem sentinel_grid (s : Nat) (hs : 4≤s) (p : Nat) (hp : p<150) :
    (sentinelWide s).grid.getD (sentinelEmbed s p) '#' = sentinelChart.grid.getD p '#' := by
  have hrow : p/15<10 := by omega
  have hcol := col_lt s (p%15) (Nat.mod_lt _ (by decide))
  have ht := Nat.mul_le_mul_left (wideWidth s) (show p/15+1≤10 by omega)
  simp only [Nat.mul_succ] at ht
  have hv : sentinelEmbed s p<wideWidth s*10 := by unfold sentinelEmbed; omega
  rw [sentinel_lookup _ _ hv,embed_col,embed_row]
  by_cases h : p%15<6
  · have hl : insertCol s (p%15)=p%15 := by simp [insertCol,h]
    have hlt : p%15<2*s+3 := by omega
    rw [hl,if_pos hlt,tape_char_near s _ _ hs h]
    have ha:=List.all_eq_true.mp sentinel_near_char p (List.mem_range.mpr hp)
    rw [if_pos h] at ha
    exact (beq_iff_eq.mp ha).symm
  · have hl : insertCol s (p%15)=p%15+gap s := by simp [insertCol,h]
    have hn : ¬p%15+gap s<2*s+3 := by unfold gap; omega
    rw [hl,if_neg hn,Nat.add_sub_cancel]
    rw [Nat.mod_add_div]

theorem idx_of_embed (f : Nat→Nat) (hf : ∀ x y, f x=f y → x=y) (xs : List Nat) (p : Nat) :
    (xs.map f).idxOf (f p)=xs.idxOf p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.idxOf_cons]
    by_cases h : x=p
    · subst x; simp
    · have hn : f x≠f p := fun he=>h (hf _ _ he)
      have h1 : (f x==f p)=false := by simpa using hn
      have h2 : (x==p)=false := by simpa using h
      simp [h1,h2,ih]

theorem sentinel_tile (s p : Nat) (hs : 4≤s) (hp : p<150) (st : State) :
    (sentinelWide s).tile (relabel (sentinelEmbed s) st) (sentinelEmbed s p) =
      sentinelChart.tile st p := by
  have h:=sentinel_grid s hs p hp
  have hi:=idx_of_embed (sentinelEmbed s) (sentinel_injective s) sentinelChart.gates p
  unfold Board.tile
  rw [h]
  have hgate : (sentinelWide s).gates = sentinelChart.gates.map (sentinelEmbed s) := rfl
  rw [hgate,hi,List.length_map]
  rfl

theorem sentinel_valid (s p : Nat) (hp : p<150) :
    sentinelEmbed s p < (sentinelWide s).grid.size := by
  have hrow : p/15<10 := by omega
  have hcol := col_lt s (p%15) (Nat.mod_lt _ (by decide))
  have ht := Nat.mul_le_mul_left (wideWidth s) (show p/15+1≤10 by omega)
  simp only [Nat.mul_succ] at ht
  have hv : sentinelEmbed s p<wideWidth s*10 := by unfold sentinelEmbed; omega
  simpa [sentinelWide] using hv

theorem sentinel_neighbor (s p : Nat) (hp : p<150) (d : Dir)
    (hL : d=.left → p%15≠6) (hR : d=.right → p%15≠5) :
    (sentinelWide s).neighbor (sentinelEmbed s p) d =
      (sentinelChart.neighbor p d).map (sentinelEmbed s) := by
  have hv:=sentinel_valid s p hp
  have hw : 0<wideWidth s := by unfold wideWidth; omega
  have hsize : sentinelChart.grid.size=150 := by decide
  have hwidth : sentinelChart.width=15 := by decide
  have hheight : sentinelChart.height=10 := by decide
  have hwidth' : (sentinelWide s).width=wideWidth s := rfl
  have hheight' : (sentinelWide s).height=10 := rfl
  unfold Board.neighbor
  simp only [hsize,hwidth,hheight,hwidth',hheight',embed_col,embed_row,
    Nat.not_le.mpr hp,Nat.not_le.mpr hv,if_false]
  cases d
  · by_cases hy : p/15>0
    · simp only [hy,if_true,Option.map,sentinelEmbed,Option.some.injEq]
      have hge : 15≤p := by omega
      have hm : (p-15)%15=p%15 := (Nat.mod_eq_sub_mod hge).symm
      have hd : (p-15)/15=p/15-1 := by omega
      rw [hm,hd,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hh:=Nat.le_mul_of_pos_right (wideWidth s) hy
      omega
    · simp [hy]
  · by_cases hy : p/15+1<10
    · simp only [hy,if_true,Option.map,sentinelEmbed,Option.some.injEq]
      have hd : (p+15)/15=p/15+1 := by omega
      rw [Nat.add_mod_right,hd,Nat.mul_succ]
      omega
    · simp [hy]
  · have hc : p%15≠6 := hL rfl
    have hleft : insertCol s (p%15)>0 ↔ p%15>0 := by
      unfold insertCol; split <;> omega
    by_cases hx : p%15>0
    · simp only [hleft.mpr hx,hx,if_true,Option.map,sentinelEmbed,Option.some.injEq]
      have hm : (p-1)%15=p%15-1 := by omega
      have hd : (p-1)/15=p/15 := by omega
      rw [hm,hd]
      unfold insertCol
      split <;> split <;> omega
    · simp [hx,show ¬insertCol s (p%15)>0 from fun h => hx (hleft.mp h)]
  · have hc : p%15≠5 := hR rfl
    have hright : insertCol s (p%15)+1<wideWidth s ↔ p%15+1<15 := by
      unfold insertCol wideWidth; split <;> omega
    by_cases hx : p%15+1<15
    · simp only [hright.mpr hx,hx,if_true,Option.map,sentinelEmbed,Option.some.injEq]
      have hm : (p+1)%15=p%15+1 := by omega
      have hd : (p+1)/15=p/15 := by omega
      rw [hm,hd]
      unfold insertCol
      split <;> split <;> omega
    · simp [hx,show ¬insertCol s (p%15)+1<wideWidth s from fun h => hx (hright.mp h)]

-- Every read belongs either to the near data chart or the reference
-- guard. A far exterior record lies in the inserted open interval.
def sentinelProbe (st : State) (i : Nat) (d : Dir) (bound : Nat) : Bool :=
  (st.pos.getD i none).all (fun p =>
    p<150 && (d != .left || p%15 != 6) && (d != .right || p%15 != 5) &&
    (sentinelChart.neighbor p d).all (fun q =>
      if p%15<6 then q%15<6 && q%15<bound else 6≤q%15))

theorem sentinel_neighbor_valid :
    (List.range 150).all (fun p => dirs.all (fun d =>
      (sentinelChart.neighbor p d).all (fun q => q<150))) = true := by native_decide

theorem sentinel_probe_embedding (s : Nat) (hs : 4≤s) (st : State) (i : Nat) (d : Dir)
    (bound : Nat) (h : sentinelProbe st i d bound=true) :
    ProbeEmbedding sentinelChart (sentinelWide s) (sentinelEmbed s) st i d := by
  intro p hp
  simp only [sentinelProbe,hp,Option.all_some,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨hp',hl⟩,hr⟩,_⟩:=h
  refine ⟨sentinel_neighbor s p hp' d ?_ ?_,sentinel_tile s p hs hp' st,?_,?_⟩
  · intro he
    subst d
    simpa [show (Dir.left != Dir.left)=false from rfl] using hl
  · intro he
    subst d
    simpa [show (Dir.right != Dir.right)=false from rfl] using hr
  · change (sentinelChart.gates.map (sentinelEmbed s)).idxOf (sentinelEmbed s p)=_
    exact idx_of_embed _ (sentinel_injective s) _ _
  · intro q hq
    have hd : d∈dirs := by cases d <;> simp [dirs]
    have hh:=List.all_eq_true.mp (List.all_eq_true.mp sentinel_neighbor_valid p (List.mem_range.mpr hp')) d hd
    have hq' : q<150 := by simpa [hq] using hh
    exact sentinel_tile s q hs hq' st

theorem sentinel_probe_clear (s : Nat) (hs : 4≤s) (st : State) (i : Nat) (d : Dir)
    (bound : Nat) (h : sentinelProbe st i d bound=true) (extra : Array (Option Nat))
    (hout : ∀ q, some q∈extra → bound≤q%wideWidth s ∧ q%wideWidth s<2*s+3) :
    clearProbe (sentinelWide s) (relabel (sentinelEmbed s) st) i d extra := by
  intro p q hp hq hm
  have hfar:=hout q hm
  rw [relabel_lookup] at hp
  cases he : st.pos.getD i none with
  | none => simp [he] at hp
  | some p' =>
    simp [he,Option.map] at hp
    subst p
    have hb:=sentinel_probe_embedding s hs st i d bound h p' he
    rw [hb.1] at hq
    cases hf : sentinelChart.neighbor p' d with
    | none => simp [hf] at hq
    | some q' =>
      simp [hf,Option.map] at hq
      subst q
      rw [embed_col] at hfar
      simp only [sentinelProbe,he,Option.all_some,Bool.and_eq_true,hf,decide_eq_true_eq] at h
      have hh:=h.2
      by_cases hc : p'%15<6
      · simp only [if_pos hc,Bool.and_eq_true,decide_eq_true_eq] at hh
        rw [show insertCol s (q'%15)=q'%15 by simp [insertCol,hh.1]] at hfar
        omega
      · simp only [if_neg hc,decide_eq_true_eq] at hh
        rw [show insertCol s (q'%15)=q'%15+gap s by simp [insertCol,show ¬q'%15<6 by omega]] at hfar
        unfold gap at hfar
        omega

def sentinelPhaseAudit (i bound : Nat) : Nat → List Mark → State → Dir → Bool
  | 0,_,_,_ => true
  | k+1,seen,st,d =>
    if seen.contains (mark st i d) then true else
      sentinelProbe st i d bound &&
      match micro sentinelChart st i d with
      | some (t,some e) =>
        if lost sentinelChart t then true else sentinelPhaseAudit i bound k (mark st i d::seen) t e
      | _ => true

theorem actual_sentinel_extra_phase (s : Nat) (hs : 4≤s) (i bound k : Nat)
    (extra : Array (Option Nat)) (seen : List Mark) (st : State) (d : Dir)
    (hi : i<st.pos.size) (hl : lost sentinelChart st=false)
    (hout : ∀ q, some q∈extra → bound≤q%wideWidth s ∧ q%wideWidth s<2*s+3)
    (h : sentinelPhaseAudit i bound k seen st d=true) :
    let b:=sentinelWide s
    let f:=sentinelEmbed s
    phase b i k (seen.map (relabelMark f)) (augment (relabel f st) extra) d =
      (phase sentinelChart i k seen st d).map (fun t => augment (relabel f t) extra) := by
  let b:=sentinelWide s
  let f:=sentinelEmbed s
  have hf := sentinel_injective s
  have hg : b.gates.length=sentinelChart.gates.length := by simp [b,sentinelWide]
  have hgoal : b.goals.size=sentinelChart.goals.size := by simp [b,sentinelWide]
  induction k generalizing seen st d with
  | zero => rfl
  | succ k ih =>
    have him : i<(relabel f st).pos.size := by simpa [relabel] using hi
    change phase b i (k+1) (seen.map (relabelMark f)) (augment (relabel f st) extra) d =
      (phase sentinelChart i (k+1) seen st d).map (fun t => augment (relabel f t) extra)
    simp only [phase,mark_augment _ _ _ him,mark_embedding,mark_contains f hf]
    simp only [sentinelPhaseAudit] at h
    split
    · rfl
    · rename_i hc
      rw [if_neg hc] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hprobe,hnext⟩:=h
      have hclear:=sentinel_probe_clear s hs st i d bound hprobe extra hout
      rw [micro_frame _ _ _ _ _ him hclear,
          micro_embedding _ _ _ _ _ _ hf hg (sentinel_probe_embedding s hs st i d bound hprobe)]
      cases he : micro sentinelChart st i d with
      | none => rfl
      | some pair =>
        obtain ⟨t,op⟩:=pair
        cases op with
        | none => rfl
        | some e =>
          have hsize:=micro_size he
          have hli:=living_micro_continue hi he
          have hlu : lost sentinelChart t=false := by simpa [lost,hli] using hl
          have hla : lost b (augment (relabel f t) extra)=false := by
            have hge : ¬living t<sentinelChart.goals.size := by simpa [lost] using hlu
            simp [lost,living_augment,living_relabel,hgoal]; omega
          change (if lost b (augment (relabel f t) extra) then some (augment (relabel f t) extra) else
            phase b i k (relabelMark f (mark st i d)::seen.map (relabelMark f)) (augment (relabel f t) extra) e) =
            (if lost sentinelChart t then some t else phase sentinelChart i k (mark st i d::seen) t e).map
              (fun u => augment (relabel f u) extra)
          simp only [hla,hlu,Bool.false_eq_true,if_false]
          simp only [he,hlu,Bool.false_eq_true,if_false] at hnext
          exact ih _ _ _ (by omega) hlu hnext

def sentinelAuditRound (d : Dir) (bound : Nat) : List Nat → State → Option State
  | [],st => some st
  | i::is,st => do
    let k:=sentinelChart.grid.size*8*2^sentinelChart.gates.length+1
    if !lost sentinelChart st && (st.pos.getD i none).isSome && sentinelPhaseAudit i bound k [] st d then
      let t ← phase sentinelChart i k [] st d
      sentinelAuditRound d bound is t
    else none

def sentinelAuditWord : List (Dir×Nat) → State → Option State
  | [],st => some st
  | (d,bound)::ds,st => do
    let t ← sentinelAuditRound d bound [0,1,2] st
    sentinelAuditWord ds t

-- Four configurations encode whether the sentinel occupies the left or
-- right comparison slot, or neither (two possible ordinary record orders).
-- The reference guard is executed at exactly its prescribed priority.
theorem actual_sentinel_probe_certificate :
    (List.range 4).all (fun c => [false,true].all (fun bit =>
      let st:=sentinelState c bit
      decide (sentinelAuditWord (annotated "LDRRL" [5,5,5,6,6]) st =
        some (action sentinelChart st "LDRRL")))) = true := by native_decide

theorem augment_empty (st : State) : augment st #[]=st := by cases st; simp [augment]

theorem sentinel_round_lift (s : Nat) (hs : 4≤s) (d : Dir) (bound : Nat)
    (is : List Nat) (st t : State)
    (h : sentinelAuditRound d bound is st=some t) :
    let b:=sentinelWide s
    let f:=sentinelEmbed s
    serial b d (b.grid.size*8*2^b.gates.length+1) is (relabel f st)=some (relabel f t) := by
  let b:=sentinelWide s
  let f:=sentinelEmbed s
  have hgoal : b.goals.size=sentinelChart.goals.size := by simp [b,sentinelWide]
  have hg : b.gates.length=sentinelChart.gates.length := by simp [b,sentinelWide]
  have hfuel : sentinelChart.grid.size*8*2^sentinelChart.gates.length+1≤b.grid.size*8*2^b.gates.length+1 := by
    have hgs : b.grid.size=wideWidth s*10 := by simp [b,sentinelWide]
    rw [hgs,hg]
    have hh : sentinelChart.grid.size≤wideWidth s*10 := by change 150≤wideWidth s*10; unfold wideWidth; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)) 1
  induction is generalizing st t with
  | nil =>
    simp [sentinelAuditRound] at h
    subst t
    rfl
  | cons i is ih =>
    simp only [sentinelAuditRound] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hl,hi⟩,hprobe⟩:=hc
      have hnot : lost sentinelChart st=false := by simpa using hl
      have hnot' : lost b (relabel f st)=false := by simpa [lost,living_relabel,hgoal] using hnot
      have hidx : i<st.pos.size := by
        by_cases hh : i<st.pos.size
        · exact hh
        · have hn : st.pos.size≤i := by omega
          have hh : st.pos.getD i none=none := by
            simp [Array.getD,hh]
          simp [hh] at hi
      have hi' : ((relabel f st).pos.getD i none).isNone=false := by
        rw [relabel_lookup]
        cases he : st.pos.getD i none <;> simp_all
      change serial b d (b.grid.size*8*2^b.gates.length+1) (i::is) (relabel f st)=some (relabel f t)
      simp only [serial,hnot',hi',Bool.false_eq_true,if_false]
      have hphase:=actual_sentinel_extra_phase s hs i bound
        (sentinelChart.grid.size*8*2^sentinelChart.gates.length+1) #[] [] st d hidx hnot
        (by simp) hprobe
      dsimp only at hphase
      simp only [augment_empty,List.map_nil] at hphase
      cases he : phase sentinelChart i (sentinelChart.grid.size*8*2^sentinelChart.gates.length+1) [] st d with
      | none => simp [he] at h
      | some u =>
        rw [he] at hphase
        have hp : phase b i (sentinelChart.grid.size*8*2^sentinelChart.gates.length+1) [] (relabel f st) d = some (relabel f u) := hphase
        rw [phase_fuel_mono _ _ _ _ _ _ _ _ hfuel hp]
        exact ih u t (by simpa [he] using h)
    · simp at h

def sentinelSerialWord (s : Nat) : List (Dir×Nat) → State → Option State
  | [],st => some st
  | (d,_)::ds,st => do
    let b:=sentinelWide s
    let t ← serial b d (b.grid.size*8*2^b.gates.length+1) [0,1,2] st
    sentinelSerialWord s ds t

theorem sentinel_word_lift (s : Nat) (hs : 4≤s)
    (w : List (Dir×Nat)) (st t : State) (h : sentinelAuditWord w st=some t) :
    sentinelSerialWord s w (relabel (sentinelEmbed s) st)=some (relabel (sentinelEmbed s) t) := by
  induction w generalizing st t with
  | nil =>
    simp [sentinelAuditWord] at h
    subst t
    rfl
  | cons p ps ih =>
    obtain ⟨d,bound⟩:=p
    simp only [sentinelAuditWord] at h
    cases he : sentinelAuditRound d bound [0,1,2] st with
    | none => simp [he] at h
    | some u =>
      have hs' := sentinel_round_lift s hs d bound [0,1,2] st u he
      simp only [sentinelSerialWord,hs',Option.bind_eq_bind,Option.some_bind]
      exact ih u t (by simpa [he] using h)

theorem actual_wide_sentinel (s c : Nat) (hs : 4≤s) (hc : c<4) (bit : Bool) :
    let st:=sentinelState c bit
    sentinelSerialWord s (annotated "LDRRL" [5,5,5,6,6]) (relabel (sentinelEmbed s) st) =
      some (relabel (sentinelEmbed s) (action sentinelChart st "LDRRL")) := by
  have hb : bit∈[false,true] := by cases bit <;> decide
  have he:=List.all_eq_true.mp (List.all_eq_true.mp actual_sentinel_probe_certificate c (List.mem_range.mpr hc)) bit hb
  have hword := of_decide_eq_true he
  exact sentinel_word_lift s hs _ _ _ hword

end Bobbies
