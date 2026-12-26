import Bobbies.FarGeometry

namespace Bobbies

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def plainChar (s : Nat) (p : Cell) : Char :=
  let a:=tapeChar s p.1 p.2
  if a='@' then ' ' else a

def cellState (s : Nat) (p : Cell) (bit : Bool) := oneData s p.1 p.2 bit
def cellAddr (s : Nat) (p : Cell) := dataCell s p.1 p.2
def beltDir (s : Nat) (p : Cell) := (belt (plainChar s p)).getD .up

def neutralTile (c : Char) : Prop := c=' ' ∨ c='>' ∨ c='<' ∨ c='^' ∨ c='v'

theorem plain_tile (s : Nat) (p : Cell) (st : State)
    (hx : p.1<dataWidth s) (hy : p.2<10) (h : neutralTile (plainChar s p)) :
    (tapeBoard s).tile st (cellAddr s p)=plainChar s p := by
  have hg : (tapeBoard s).gates=[] := rfl
  unfold plainChar at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i he
    rw [show (if tapeChar s p.1 p.2='@' then ' ' else tapeChar s p.1 p.2)=' ' by simp [he]]
    have hh:=data_cell_grid s p.1 p.2 hx hy
    simp [Board.tile,cellAddr,hh,he,hg]
  · rename_i he
    rw [if_neg he]
    have hh:=data_cell_grid s p.1 p.2 hx hy
    rcases h with h|h|h|h|h <;> simp [Board.tile,cellAddr,hh,h,hg]

theorem neutral_permits (a : Char) (d : Dir) (h : neutralTile a) : permits a d=true := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem neutral_normal (a : Char) (h : neutralTile a) :
    a≠'#' ∧ a≠'.' ∧ a≠'X' ∧ a≠'R' := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

-- Every conveyor edge is one real microstep along its own outgoing arrow.
theorem conveyor_geometry (s : Nat) (hs : 4≤s) (p q : Cell) (h : Conveyor s p q) :
    p.1<dataWidth s ∧ p.2<10 ∧ q.1<dataWidth s ∧ q.2<10 ∧ p≠q ∧
    neutralTile (plainChar s p) ∧ neutralTile (plainChar s q) ∧
    (belt (plainChar s p)).isSome=true ∧
    (tapeBoard s).neighbor (cellAddr s p) (beltDir s p)=some (cellAddr s q) := by
  cases h with
  | leftUp y hy =>
    have hw : 0<dataWidth s := data_width_pos s
    have ha : plainChar s (0,y+1)='^' := by
      have hy0 : y+1≠0 := by omega
      have hy1 : y+1=1 ∨ y+1=2 ∨ y+1=3 := by omega
      rcases hy1 with he|he|he <;> simp [plainChar,tapeChar,he]
    have hc : plainChar s (0,y)=if y=0 then '>' else '^' := by
      have he : y=0 ∨ y=1 ∨ y=2 := by omega
      rcases he with h|h|h <;> simp [plainChar,tapeChar,h,show 0<2*s by omega]
    have hne : (0,y+1)≠(0,y) := by simp
    refine ⟨hw,by omega,hw,by omega,hne,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s 0 (y+1) hw (by omega) .up]
  | top x hx =>
    have hw : x<dataWidth s := by unfold dataWidth; omega
    have hq : x+1<dataWidth s := by unfold dataWidth; omega
    have ha : plainChar s (x,0)='>' := by simp [plainChar,tapeChar,hx]
    have hc : plainChar s (x+1,0)=if x+1<2*s then '>' else 'v' := by
      by_cases h : x+1<2*s
      · simp [plainChar,tapeChar,h]
      · have he : x+1=2*s := by omega
        simp [plainChar,tapeChar,h,he]
    refine ⟨hw,by omega,hq,by omega,by simp,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s x 0 hw (by decide) .right,hq]
  | topDown y hy =>
    have hw : 2*s<dataWidth s := by unfold dataWidth; omega
    have hx : 0<2*s := by omega
    have ha : plainChar s (2*s,y)='v' := by
      have hy' : y=0 ∨ y=1 ∨ y=2 := by omega
      rcases hy' with he|he|he <;> simp [plainChar,tapeChar,he,show 2*s≠0 by omega]
    have hc : plainChar s (2*s,y+1)=if y+1=3 then ' ' else 'v' := by
      have hy' : y+1=1 ∨ y+1=2 ∨ y+1=3 := by omega
      rcases hy' with he|he|he <;> simp [plainChar,tapeChar,he,show 2*s≠0 by omega,Nat.mul_mod_right]
    refine ⟨hw,by omega,hw,by omega,by simp,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s (2*s) y hw (by omega) .down,show y+1<10 by omega]
  | rightDown y h1 h2 =>
    have hw : 2*s+2<dataWidth s := by unfold dataWidth; omega
    have hx : 0<2*s+2 := by omega
    have ha : plainChar s (2*s+2,y)='v' := by
      have hy : y=3 ∨ y=4 ∨ y=5 := by omega
      rcases hy with he|he|he <;> simp [plainChar,tapeChar,he,show 2*s≠0 by omega]
    have hc : plainChar s (2*s+2,y+1)=if y+1=6 then '<' else 'v' := by
      have hy : y+1=4 ∨ y+1=5 ∨ y+1=6 := by omega
      rcases hy with he|he|he <;> simp [plainChar,tapeChar,he,hx,show 2*s+2≠2 by omega,show 3≤2*s+2 by omega]
    refine ⟨hw,by omega,hw,by omega,by simp,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s (2*s+2) y hw (by omega) .down,show y+1<10 by omega]
  | bottom x hx1 hx2 =>
    have hw : x+1<dataWidth s := by unfold dataWidth; omega
    have hq : x<dataWidth s := by omega
    have ha : plainChar s (x+1,6)='<' := by
      simp [plainChar,tapeChar,show x+1≠2 by omega,show 3≤x+1 by omega,show x+1≤2*s+2 by omega]
    have hc : plainChar s (x,6)=if x=2 then '^' else '<' := by
      by_cases he : x=2
      · simp [plainChar,tapeChar,he]
      · simp [plainChar,tapeChar,he,show 3≤x by omega,show x≤2*s+2 by omega]
    refine ⟨hw,by omega,hq,by omega,by simp,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s (x+1) 6 hw (by decide) .left]
  | bottomUp y hy1 hy2 =>
    have hw : 2<dataWidth s := by unfold dataWidth; omega
    have hne : 2≠2*s+1 ∧ 2≠2*s+2 := by omega
    have ha : plainChar s (2,y+1)='^' := by
      have hy : y+1=4 ∨ y+1=5 ∨ y+1=6 := by omega
      rcases hy with he|he|he <;> simp [plainChar,tapeChar,he,hne.1,hne.2]
    have hc : plainChar s (2,y)=if y=3 then ' ' else '^' := by
      have hy : y=3 ∨ y=4 ∨ y=5 := by omega
      rcases hy with he|he|he <;> simp [plainChar,tapeChar,he,hne.1,hne.2,show 2≤2*s+1 by omega]
    refine ⟨hw,by omega,hw,by omega,by simp,by simp [neutralTile,ha],?_,by simp [ha,belt],?_⟩
    · rw [hc]; split <;> simp [neutralTile]
    · simp [beltDir,ha,belt,cellAddr,data_neighbor s 2 (y+1) hw (by omega) .up]

theorem conveyor_micro (s : Nat) (hs : 4≤s) (p q : Cell) (h : Conveyor s p q) (bit : Bool) :
    micro (tapeBoard s) (cellState s p bit) 0 (beltDir s p) =
      some (cellState s q bit,belt (plainChar s q)) := by
  obtain ⟨hp,hy,hq,hz,hne,ha,hc,_,hn⟩:=conveyor_geometry s hs p q h
  have hneq : cellAddr s p≠cellAddr s q := by
    intro he
    have h1:=congrArg (·%dataWidth s) he
    have h2:=congrArg (·/dataWidth s) he
    simp only [cellAddr,data_cell_col _ _ _ hp,data_cell_col _ _ _ hq] at h1
    simp only [cellAddr,data_cell_row _ _ _ hp,data_cell_row _ _ _ hq] at h2
    exact hne (Prod.ext h1 h2)
  exact one_data_micro hn hneq (plain_tile s p _ hp hy ha) (plain_tile s q _ hq hz hc)
    ⟨neutral_permits _ _ ha,neutral_permits _ _ hc⟩ (neutral_normal _ hc)

def beltRank (s : Nat) (p : Cell) : Nat :=
  let x:=p.1; let y:=p.2
  if x=0 ∧ y≤3 then 3-y
  else if y=0 then 3+x
  else if x=2*s ∧ y≤3 then 3+2*s+y
  else if x=2*s+2 ∧ 3≤y then y-3
  else if y=6 then 3+2*s+2-x
  else if x=2 ∧ 3≤y then 3+2*s+(6-y)
  else 0

theorem conveyor_rank (s : Nat) (hs : 4≤s) (p q : Cell) (h : Conveyor s p q) :
    beltRank s q=beltRank s p+1 := by
  cases h with
  | leftUp y hy =>
    simp [beltRank,show y≤3 by omega,show y+1≤3 by omega]
    omega
  | top x hx =>
    by_cases h : x=0 <;> simp [beltRank,h,show x+1≠0 by omega] <;> omega
  | topDown y hy =>
    have hx : 2*s≠0 := by omega
    by_cases h : y=0
    · simp [beltRank,h,hx]
    · simp [beltRank,h,hx,show y≤3 by omega,show y+1≤3 by omega]
      omega
  | rightDown y h1 h2 =>
    simp [beltRank,show 2*s+2≠0 by omega,show y≠0 by omega,show y+1≠0 by omega,
      show 3≤y+1 by omega,h1]
    omega
  | bottom x hx1 hx2 =>
    have hq : x≠2*s+2 := by omega
    have hp : x+1≠0 := by omega
    have hq0 : x≠0 := by omega
    by_cases h : x+1=2*s+2
    · simp [beltRank,h,hq,hp,hq0]
      omega
    · simp [beltRank,h,hq,hp,hq0]
      omega
  | bottomUp y h1 h2 =>
    have hx : 2≠2*s := by omega
    have hx' : 2≠2*s+2 := by omega
    have hy' : y≠0 := by omega
    have hy6 : y≠6 := by omega
    by_cases h : y+1=6
    · simp [beltRank,h,hx,hx',hy',hy6,h1]
      omega
    · simp [beltRank,h,hx,hx',hy',hy6,h1,show 3≤y+1 by omega]
      omega

-- List of actual consecutive cells of an existing Ride.
inductive Travel (s : Nat) : Cell→List Cell→Cell→Prop
  | nil p : Travel s p [] p
  | cons : Conveyor s p q → Travel s q xs r → Travel s p (q::xs) r

theorem Travel.snoc (h : Travel s p xs q) (e : Conveyor s q r) : Travel s p (xs++[r]) r := by
  induction h with
  | nil => exact .cons e (.nil _)
  | cons a _ ih => exact .cons a (ih e)

theorem Ride.travel (h : Ride s p q) : ∃ xs, Travel s p xs q := by
  induction h with
  | refl => exact ⟨[],.nil _⟩
  | snoc _ e ih =>
    obtain ⟨xs,h⟩:=ih
    exact ⟨_,h.snoc e⟩

theorem Travel.rank_length (hs : 4≤s) (h : Travel s p xs q) :
    beltRank s q=beltRank s p+xs.length := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    rw [conveyor_rank _ hs _ _ a] at ih
    simp only [List.length_cons]
    omega

def markRank (s : Nat) (m : Mark) : Nat :=
  m.1.elim 0 (fun p => beltRank s (p%dataWidth s,p/dataWidth s))

theorem cell_mark_rank (s : Nat) (p : Cell) (bit : Bool) (d : Dir)
    (hx : p.1<dataWidth s) : markRank s (mark (cellState s p bit) 0 d)=beltRank s p := by
  change beltRank s (dataCell s p.1 p.2%dataWidth s,dataCell s p.1 p.2/dataWidth s)=_
  rw [data_cell_col _ _ _ hx,data_cell_row _ _ _ hx]

local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

theorem Travel.start_belt (hs : 4≤s) (h : Travel s p xs q) (hne : xs≠[]) :
    belt (plainChar s p)=some (beltDir s p) := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons e _ =>
    have hb:=(conveyor_geometry s hs _ _ e).2.2.2.2.2.2.2.1
    unfold beltDir
    cases he : belt (plainChar s p) <;> simp_all

theorem Travel.end_nil (h : Travel s p [] q) : p=q := by cases h; rfl

-- The rank is strictly increasing on each real belt microstep. Consequently
-- the visited-state check cannot falsely roll back a long return path.
def interiorMark (s : Nat) (m : Mark) : Prop :=
  ∃ p, m.1=some p ∧ p/dataWidth s=3 ∧ 1≤p%dataWidth s ∧ p%dataWidth s≤2*s+1

theorem Travel.physical_phase (hs : 4≤s) (h : Travel s p xs q) (hne : xs≠[])
    (hgoal : belt (plainChar s q)=none) (K : Nat) (hK : xs.length≤K)
    (bit : Bool) (seen : List Mark)
    (hseen : ∀ m∈seen, markRank s m<beltRank s p ∨ interiorMark s m) :
    phase (tapeBoard s) 0 K seen (cellState s p bit) (beltDir s p)=some (cellState s q bit) := by
  induction h generalizing K seen with
  | nil => exact False.elim (hne rfl)
  | @cons p r xs q e ht ih =>
    cases K with
    | zero => simp at hK
    | succ K =>
      have hg:=conveyor_geometry s hs _ _ e
      have hmark : mark (cellState s p bit) 0 (beltDir s p) ∉ seen := by
        intro hm
        have hh:=hseen _ hm
        rcases hh with hh|⟨a,ha,hy,hx,hx'⟩
        · rw [cell_mark_rank s p bit _ hg.1] at hh; omega
        · have he : a=cellAddr s p := by simpa [mark,cellState,oneData,cellAddr] using ha.symm
          subst a
          simp only [cellAddr,data_cell_col _ _ _ hg.1,data_cell_row _ _ _ hg.1] at hy hx hx'
          exact conveyor_clear e ⟨hy,hx,hx'⟩
      have hmark' : seen.contains (mark (cellState s p bit) 0 (beltDir s p))=false := by simpa [List.contains_iff_mem] using hmark
      simp only [phase,hmark',Bool.false_eq_true,if_false,conveyor_micro s hs _ _ e bit]
      by_cases hxs : xs=[]
      · subst xs
        have he:=ht.end_nil
        subst q
        rw [hgoal]
      · have hb:=ht.start_belt hs hxs
        rw [hb]
        change (if lost (tapeBoard s) (cellState s r bit) then some (cellState s r bit) else
          phase (tapeBoard s) 0 K (mark (cellState s p bit) 0 (beltDir s p)::seen)
            (cellState s r bit) (beltDir s r))=some (cellState s q bit)
        have hl : lost (tapeBoard s) (cellState s r bit)=false := one_data_not_lost _ _ _ _
        rw [hl]
        simp only [Bool.false_eq_true,if_false]
        apply ih hxs hgoal K (by simpa using hK) _
        intro m hm
        have hr:=conveyor_rank s hs _ _ e
        rcases List.mem_cons.mp hm with he|he
        · left; rw [he,cell_mark_rank s p bit _ hg.1,hr]; omega
        · rcases hseen _ he with hh|hh
          · left; omega
          · exact Or.inr hh

theorem wrap_start_left (s : Nat) (hs : 4≤s) (bit : Bool) :
    micro (tapeBoard s) (oneData s 1 3 bit) 0 .left =
      some (oneData s 0 3 bit,some .up) := by
  have hw : 1<dataWidth s := by unfold dataWidth; omega
  have hq : 0<dataWidth s := data_width_pos _
  have ht : (tapeBoard s).tile (oneData s 1 3 bit) (dataCell s 0 3)='^' := by
    have h := plain_tile s (0,3) (oneData s 1 3 bit) hq (by decide) (by simp [neutralTile,plainChar,tapeChar])
    simpa [cellAddr,plainChar,tapeChar] using h
  refine one_data_micro
    (d:=.left) (a:=' ') (c:='^') (x':=0) (y':=3)
    (by simp [data_neighbor s 1 3 hw (by decide) .left]) ?_
    (far_floor_tile _ _ (by omega) _) ht (by decide) (by decide)
  unfold dataCell; omega

theorem wrap_start_right (s : Nat) (hs : 4≤s) (bit : Bool) :
    micro (tapeBoard s) (oneData s (2*s+1) 3 bit) 0 .right =
      some (oneData s (2*s+2) 3 bit,some .down) := by
  have hw : 2*s+1<dataWidth s := by unfold dataWidth; omega
  have hq : 2*s+2<dataWidth s := by unfold dataWidth; omega
  have hpos : 2*s+2≠0 := by omega
  have ht : (tapeBoard s).tile (oneData s (2*s+1) 3 bit) (dataCell s (2*s+2) 3)='v' := by
    have h := plain_tile s (2*s+2,3) (oneData s (2*s+1) 3 bit) hq (by omega)
      (by simp [neutralTile,plainChar,tapeChar,hpos])
    simpa [cellAddr,plainChar,tapeChar,hpos] using h
  refine one_data_micro
    (d:=.right) (a:=' ') (c:='v') (x':=2*s+2) (y':=3)
    (by simp [data_neighbor s (2*s+1) 3 hw (by decide) .right,hq]) ?_
    (far_floor_tile _ _ (by omega) _) ht (by decide) (by decide)
  unfold dataCell; omega

theorem actual_left_wrap (s : Nat) (hs : 4≤s) (bit : Bool) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (oneData s 1 3 bit) .left=some (oneData s (2*s) 3 bit) := by
  obtain ⟨xs,ht⟩:=(left_wrap s).travel
  have hne : xs≠[] := by
    intro he
    rw [he] at ht
    have h:=ht.end_nil
    simp at h
    omega
  have hgoal : belt (plainChar s (2*s,3))=none := by simp [plainChar,tapeChar,show 2*s≠0 by omega,Nat.mul_mod_right,belt]
  have hr:=ht.rank_length hs
  have hlen : xs.length≤(tapeBoard s).grid.size*8 := by
    simp [beltRank,tapeBoard,show 2*s≠0 by omega] at hr ⊢
    omega
  have hdir : beltDir s (0,3)=.up := by simp [beltDir,plainChar,tapeChar,belt]
  have hw : 1<dataWidth s := by unfold dataWidth; omega
  have hseen : ∀ m∈[mark (oneData s 1 3 bit) 0 .left], markRank s m<beltRank s (0,3) ∨ interiorMark s m := by
    intro m hm
    have he:=List.mem_singleton.mp hm
    subst m
    right
    exact ⟨dataCell s 1 3,rfl,data_cell_row _ _ _ hw,by rw [data_cell_col _ _ _ hw]; omega,by rw [data_cell_col _ _ _ hw]; omega⟩
  have hp:=ht.physical_phase hs hne hgoal _ hlen bit _ hseen
  change phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8) [mark (oneData s 1 3 bit) 0 .left]
    (oneData s 0 3 bit) (beltDir s (0,3))=some (oneData s (2*s) 3 bit) at hp
  rw [hdir] at hp
  simpa [phase,wrap_start_left s hs bit,one_data_not_lost] using hp

theorem actual_right_wrap (s : Nat) (hs : 4≤s) (bit : Bool) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (oneData s (2*s+1) 3 bit) .right=some (oneData s 2 3 bit) := by
  obtain ⟨xs,ht⟩:=(right_wrap s).travel
  have hne : xs≠[] := by
    intro he
    rw [he] at ht
    have h:=ht.end_nil
    simp at h
    omega
  have hgoal : belt (plainChar s (2,3))=none := by simp [plainChar,tapeChar,show 2≠2*s+2 by omega,show 2≤2*s+1 by omega,belt]
  have hr:=ht.rank_length hs
  have hlen : xs.length≤(tapeBoard s).grid.size*8 := by
    simp [beltRank,tapeBoard,show 2*s+2≠0 by omega,show 2≠2*s by omega,show 2≠2*s+2 by omega] at hr ⊢
    omega
  have hdir : beltDir s (2*s+2,3)=.down := by simp [beltDir,plainChar,tapeChar,show 2*s+2≠0 by omega,belt]
  have hw : 2*s+1<dataWidth s := by unfold dataWidth; omega
  have hseen : ∀ m∈[mark (oneData s (2*s+1) 3 bit) 0 .right], markRank s m<beltRank s (2*s+2,3) ∨ interiorMark s m := by
    intro m hm
    have he:=List.mem_singleton.mp hm
    subst m
    right
    exact ⟨dataCell s (2*s+1) 3,rfl,data_cell_row _ _ _ hw,by rw [data_cell_col _ _ _ hw]; omega,by rw [data_cell_col _ _ _ hw]; omega⟩
  have hp:=ht.physical_phase hs hne hgoal _ hlen bit _ hseen
  change phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8) [mark (oneData s (2*s+1) 3 bit) 0 .right]
    (oneData s (2*s+2) 3 bit) (beltDir s (2*s+2,3))=some (oneData s 2 3 bit) at hp
  rw [hdir] at hp
  simpa [phase,wrap_start_right s hs bit,one_data_not_lost] using hp

def interiorExterior (s : Nat) (extra : Array (Option Nat)) : Prop :=
  ∀ p, some p∈extra → p/dataWidth s=3 ∧ 1≤p%dataWidth s ∧ p%dataWidth s≤2*s+1

theorem exterior_source_clear (s : Nat) (hs : 4≤s) (p q : Cell) (e : Conveyor s p q)
    (extra : Array (Option Nat)) (he : interiorExterior s extra) : some (cellAddr s p)∉extra := by
  intro h
  have hp:=(conveyor_geometry s hs _ _ e).1
  obtain ⟨hy,h1,h2⟩:=he _ h
  simp only [cellAddr,data_cell_col _ _ _ hp,data_cell_row _ _ _ hp] at hy h1 h2
  exact conveyor_clear e ⟨hy,h1,h2⟩

theorem Travel.start_clear (hs : 4≤s) (h : Travel s p xs q) (hne : xs≠[])
    (extra : Array (Option Nat)) (he : interiorExterior s extra) : some (cellAddr s p)∉extra := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons e _ => exact exterior_source_clear s hs _ _ e extra he

theorem cell_not_lost_extra (s : Nat) (p : Cell) (bit : Bool) (extra : Array (Option Nat)) :
    lost (tapeBoard s) (augment (cellState s p bit) extra)=false := by
  unfold lost
  rw [living_augment,show living (cellState s p bit)=1 by rfl,show (tapeBoard s).goals.size=1 by rfl]
  simp

theorem Travel.frame_safe (hs : 4≤s) (h : Travel s p xs q) (hne : xs≠[])
    (hgoal : belt (plainChar s q)=none) (K : Nat) (hK : xs.length≤K)
    (bit : Bool) (seen : List Mark) (extra : Array (Option Nat))
    (he : interiorExterior s extra) (hend : some (cellAddr s q)∉extra) :
    phaseSafe (tapeBoard s) 0 extra K seen (cellState s p bit) (beltDir s p) := by
  induction h generalizing K seen with
  | nil => exact False.elim (hne rfl)
  | @cons p r xs q e ht ih =>
    cases K with
    | zero => simp at hK
    | succ K =>
      have hg:=conveyor_geometry s hs _ _ e
      have hi : 0<(cellState s p bit).pos.size := by simp [cellState,oneData]
      simp only [phaseSafe,hi,true_and]
      split
      · trivial
      · have hclear : some (cellAddr s r)∉extra := by
          by_cases hx : xs=[]
          · subst xs; rw [ht.end_nil]; exact hend
          · exact ht.start_clear hs hx extra he
        refine ⟨one_probe_clear hg.2.2.2.2.2.2.2.2 hclear,?_⟩
        rw [conveyor_micro s hs _ _ e bit]
        by_cases hxs : xs=[]
        · subst xs
          have hq := ht.end_nil
          subst q
          rw [hgoal]
          trivial
        · rw [ht.start_belt hs hxs]
          have hl : lost (tapeBoard s) (cellState s r bit)=false := one_data_not_lost _ _ _ _
          simp only [hl,cell_not_lost_extra,Bool.false_eq_true,if_false,true_and]
          exact ih hxs hgoal K (by simpa using hK) _ hend

theorem wrap_left_extra_safe (s : Nat) (hs : 4≤s) (bit : Bool) (extra : Array (Option Nat))
    (he : interiorExterior s extra) (hend : some (dataCell s (2*s) 3)∉extra) :
    phaseSafe (tapeBoard s) 0 extra ((tapeBoard s).grid.size*8+1) []
      (oneData s 1 3 bit) .left := by
  have hbase : 0<(oneData s 1 3 bit).pos.size := by simp [oneData]
  simp only [phaseSafe,hbase,true_and,List.contains_nil,if_false,wrap_start_left s hs bit]
  have hw : 1<dataWidth s := by unfold dataWidth; omega
  have hw0 : 0<dataWidth s := data_width_pos s
  have hclear : some (dataCell s 0 3)∉extra := by
    intro h
    have h1 := (he _ h).2.1
    rw [data_cell_col _ _ _ hw0] at h1
    omega
  refine ⟨one_probe_clear (by simp [data_neighbor s 1 3 hw (by decide) .left]) hclear,?_⟩
  have hl : lost (tapeBoard s) (oneData s 0 3 bit)=false := one_data_not_lost _ _ _ _
  have hl' : lost (tapeBoard s) (augment (oneData s 0 3 bit) extra)=false := cell_not_lost_extra s (0,3) bit extra
  simp only [hl,hl',Bool.false_eq_true,if_false,true_and]
  obtain ⟨xs,ht⟩:=(left_wrap s).travel
  have hne : xs≠[] := by
    intro he; rw [he] at ht; have h:=ht.end_nil; simp at h; omega
  have hgoal : belt (plainChar s (2*s,3))=none := by simp [plainChar,tapeChar,show 2*s≠0 by omega,Nat.mul_mod_right,belt]
  have hr:=ht.rank_length hs
  have hlen : xs.length≤(tapeBoard s).grid.size*8 := by
    simp [beltRank,tapeBoard,show 2*s≠0 by omega] at hr ⊢; omega
  have hdir : beltDir s (0,3)=.up := by simp [beltDir,plainChar,tapeChar,belt]
  have h:=ht.frame_safe hs hne hgoal _ hlen bit [mark (oneData s 1 3 bit) 0 .left] extra he hend
  rw [hdir] at h
  exact h

theorem wrap_right_extra_safe (s : Nat) (hs : 4≤s) (bit : Bool) (extra : Array (Option Nat))
    (he : interiorExterior s extra) (hend : some (dataCell s 2 3)∉extra) :
    phaseSafe (tapeBoard s) 0 extra ((tapeBoard s).grid.size*8+1) []
      (oneData s (2*s+1) 3 bit) .right := by
  have hbase : 0<(oneData s (2*s+1) 3 bit).pos.size := by simp [oneData]
  simp only [phaseSafe,hbase,true_and,List.contains_nil,if_false,wrap_start_right s hs bit]
  have hw : 2*s+1<dataWidth s := by unfold dataWidth; omega
  have hw0 : 2*s+2<dataWidth s := by unfold dataWidth; omega
  have hclear : some (dataCell s (2*s+2) 3)∉extra := by
    intro h
    have h1 := (he _ h).2.2
    rw [data_cell_col _ _ _ hw0] at h1
    omega
  refine ⟨one_probe_clear (by simp [data_neighbor s (2*s+1) 3 hw (by decide) .right,hw0]) hclear,?_⟩
  have hl : lost (tapeBoard s) (oneData s (2*s+2) 3 bit)=false := one_data_not_lost _ _ _ _
  have hl' : lost (tapeBoard s) (augment (oneData s (2*s+2) 3 bit) extra)=false :=
    cell_not_lost_extra s (2*s+2,3) bit extra
  simp only [hl,hl',Bool.false_eq_true,if_false,true_and]
  obtain ⟨xs,ht⟩:=(right_wrap s).travel
  have hne : xs≠[] := by
    intro he; rw [he] at ht; have h:=ht.end_nil; simp at h; omega
  have hgoal : belt (plainChar s (2,3))=none := by simp [plainChar,tapeChar,show 2≠2*s+2 by omega,show 2≤2*s+1 by omega,belt]
  have hr:=ht.rank_length hs
  have hlen : xs.length≤(tapeBoard s).grid.size*8 := by
    simp [beltRank,tapeBoard,show 2*s+2≠0 by omega,show 2≠2*s by omega,show 2≠2*s+2 by omega] at hr ⊢; omega
  have hdir : beltDir s (2*s+2,3)=.down := by simp [beltDir,plainChar,tapeChar,show 2*s+2≠0 by omega,belt]
  have h:=ht.frame_safe hs hne hgoal _ hlen bit [mark (oneData s (2*s+1) 3 bit) 0 .right] extra he hend
  rw [hdir] at h
  exact h

theorem actual_left_wrap_extra (s : Nat) (hs : 4≤s) (bit : Bool) (extra : Array (Option Nat))
    (he : interiorExterior s extra) (hend : some (dataCell s (2*s) 3)∉extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s 1 3 bit) extra) .left = some (augment (oneData s (2*s) 3 bit) extra) := by
  rw [phase_frame _ _ _ _ _ _ _ (wrap_left_extra_safe s hs bit extra he hend),actual_left_wrap s hs bit]
  rfl

theorem actual_right_wrap_extra (s : Nat) (hs : 4≤s) (bit : Bool) (extra : Array (Option Nat))
    (he : interiorExterior s extra) (hend : some (dataCell s 2 3)∉extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s (2*s+1) 3 bit) extra) .right = some (augment (oneData s 2 3 bit) extra) := by
  rw [phase_frame _ _ _ _ _ _ _ (wrap_right_extra_safe s hs bit extra he hend),actual_right_wrap s hs bit]
  rfl

-- Both physical end spacers x=1 and x=2s+1 represent the same odd
-- logical ring cell. They are not literally the same physical coordinate.
def ringColumn (s x : Nat) := if x=1 then 2*s-1 else x-2
def physicalRight (s x : Nat) := if x=2*s+1 then 2 else x+1
def physicalLeft (s x : Nat) := if x=1 then 2*s else x-1

theorem ring_spacers_identified (s : Nat) (hs : 1≤s) :
    ringColumn s 1 = ringColumn s (2*s+1) := by
  simp [ringColumn,show 2*s+1≠1 by omega]

theorem ring_right_quotient (s x : Nat) (hs : 1≤s) (hx : 1≤x ∧ x≤2*s+1) :
    ringColumn s (physicalRight s x)=(ringColumn s x+1)%(2*s) := by
  by_cases h : x=2*s+1
  · subst x
    simp [physicalRight,ringColumn,show 2*s+1≠1 by omega,
      show 2*s-1+1=2*s by omega]
  · by_cases h' : x=1
    · subst x
      simp [physicalRight,ringColumn,h,show 2*s-1+1=2*s by omega]
    · have hlt : x-2+1<2*s := by omega
      simp [physicalRight,ringColumn,h,h',show x+1≠1 by omega,Nat.mod_eq_of_lt hlt]
      omega

theorem ring_left_quotient (s x : Nat) (hs : 1≤s) (hx : 1≤x ∧ x≤2*s+1) :
    ringColumn s (physicalLeft s x)=if ringColumn s x=0 then 2*s-1 else ringColumn s x-1 := by
  by_cases h : x=1
  · subst x
    simp [physicalLeft,ringColumn,show 2*s≠1 by omega,show 2*s-1≠0 by omega]
    omega
  · by_cases h' : x=2
    · subst x; simp [physicalLeft,ringColumn]
    · have h0 : ¬x-2=0 := by omega
      simp [physicalLeft,ringColumn,h,h',h0,show x-1≠1 by omega]
      omega

theorem horizontal_plain_micro (s x y : Nat) (d : Dir) (bit : Bool)
    (hx : 1≤x ∧ x≤2*s+1) (hy : 1≤y ∧ y≤2*s+1)
    (h : (d=.left ∧ x=y+1) ∨ (d=.right ∧ y=x+1)) :
    micro (tapeBoard s) (oneData s x 3 bit) 0 d = some (oneData s y 3 bit,none) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hw' : y<dataWidth s := by unfold dataWidth; omega
  refine one_data_micro (a:=' ') (c:=' ') ?_ ?_
    (far_floor_tile _ _ (by omega) _) (far_floor_tile _ _ (by omega) _) ?_ (by decide)
  · rcases h with ⟨rfl,he⟩|⟨rfl,he⟩
    · have hp : 0<x := by omega
      simp [data_neighbor s x 3 hw (by decide) .left,hp,show x-1=y by omega]
    · simp [data_neighbor s x 3 hw (by decide) .right,show x+1<dataWidth s by omega,←he,hw']
  · unfold dataCell
    rcases h with ⟨_,he⟩|⟨_,he⟩ <;> omega
  · cases d <;> decide

theorem horizontal_plain_extra (s x y : Nat) (d : Dir) (bit : Bool) (extra : Array (Option Nat))
    (hx : 1≤x ∧ x≤2*s+1) (hy : 1≤y ∧ y≤2*s+1)
    (h : (d=.left ∧ x=y+1) ∨ (d=.right ∧ y=x+1))
    (hend : some (dataCell s y 3)∉extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s x 3 bit) extra) d=some (augment (oneData s y 3 bit) extra) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hw' : y<dataWidth s := by unfold dataWidth; omega
  have hn : (tapeBoard s).neighbor (dataCell s x 3) d=some (dataCell s y 3) := by
    rcases h with ⟨rfl,he⟩|⟨rfl,he⟩
    · simp [data_neighbor s x 3 hw (by decide) .left,show 0<x by omega,show x-1=y by omega]
    · simp [data_neighbor s x 3 hw (by decide) .right,show x+1<dataWidth s by omega,←he,hw']
  have hc:=one_probe_clear hn hend (bit:=bit)
  have hi : 0<(oneData s x 3 bit).pos.size := by simp [oneData]
  have hmicro:=micro_frame (tapeBoard s) (oneData s x 3 bit) extra 0 d hi hc
  rw [horizontal_plain_micro s x y d bit hx hy h] at hmicro
  simp [phase,hmicro]

theorem actual_horizontal_right (s x : Nat) (hs : 4≤s) (hx : 1≤x ∧ x≤2*s+1)
    (bit : Bool) (extra : Array (Option Nat)) (he : interiorExterior s extra)
    (hend : some (dataCell s (physicalRight s x) 3)∉extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s x 3 bit) extra) .right =
      some (augment (oneData s (physicalRight s x) 3 bit) extra) := by
  by_cases h : x=2*s+1
  · subst x
    simp only [physicalRight,if_pos rfl] at *
    exact actual_right_wrap_extra s hs bit extra he hend
  · simp only [physicalRight,if_neg h] at *
    exact horizontal_plain_extra s x (x+1) .right bit extra hx (by omega) (Or.inr ⟨rfl,rfl⟩) hend

theorem actual_horizontal_left (s x : Nat) (hs : 4≤s) (hx : 1≤x ∧ x≤2*s+1)
    (bit : Bool) (extra : Array (Option Nat)) (he : interiorExterior s extra)
    (hend : some (dataCell s (physicalLeft s x) 3)∉extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s x 3 bit) extra) .left =
      some (augment (oneData s (physicalLeft s x) 3 bit) extra) := by
  by_cases h : x=1
  · subst x
    simp only [physicalLeft,if_pos rfl] at *
    exact actual_left_wrap_extra s hs bit extra he hend
  · simp only [physicalLeft,if_neg h] at *
    exact horizontal_plain_extra s x (x-1) .left bit extra hx (by omega) (Or.inl ⟨rfl,by omega⟩) hend

end Bobbies
