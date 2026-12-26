import Bobbies.TapeGeometry

namespace Bobbies

def dataWidth (s : Nat) := 2*s+3
def dataCell (s x y : Nat) := x+dataWidth s*y
def oneData (s x y : Nat) (bit : Bool) : State :=
  ⟨#[some (dataCell s x y)],bit,0⟩

theorem data_width_pos (s : Nat) : 0<dataWidth s := by unfold dataWidth; omega

theorem data_cell_col (s x y : Nat) (hx : x<dataWidth s) :
    dataCell s x y % dataWidth s=x := by simp [dataCell,Nat.mod_eq_of_lt hx]

theorem data_cell_row (s x y : Nat) (hx : x<dataWidth s) :
    dataCell s x y / dataWidth s=y := by
  simp [dataCell,Nat.add_mul_div_left _ _ (data_width_pos s),Nat.div_eq_of_lt hx]

theorem data_cell_valid (s x y : Nat) (hx : x<dataWidth s) (hy : y<10) :
    dataCell s x y < (tapeBoard s).grid.size := by
  have h := Nat.mul_le_mul_left (dataWidth s) (show y+1≤10 by omega)
  simp only [Nat.mul_succ] at h
  have hh : (tapeBoard s).grid.size=dataWidth s*10 := by simp [tapeBoard,dataWidth]
  rw [hh]
  unfold dataCell
  omega

theorem data_cell_grid (s x y : Nat) (hx : x<dataWidth s) (hy : y<10) :
    (tapeBoard s).grid.getD (dataCell s x y) '#' = tapeChar s x y := by
  have hv:=data_cell_valid s x y hx hy
  have h : dataCell s x y < (2*s+3)*10 := by simpa [tapeBoard] using hv
  rw [tape_board_char s (dataCell s x y) h]
  change tapeChar s (dataCell s x y % dataWidth s) (dataCell s x y / dataWidth s)=_
  rw [data_cell_col _ _ _ hx,data_cell_row _ _ _ hx]

theorem data_neighbor (s x y : Nat) (hx : x<dataWidth s) (hy : y<10) (d : Dir) :
    (tapeBoard s).neighbor (dataCell s x y) d =
      match d with
      | .up => if y>0 then some (dataCell s x (y-1)) else none
      | .down => if y+1<10 then some (dataCell s x (y+1)) else none
      | .left => if x>0 then some (dataCell s (x-1) y) else none
      | .right => if x+1<dataWidth s then some (dataCell s (x+1) y) else none := by
  have hv:=data_cell_valid s x y hx hy
  have hwidth : (tapeBoard s).width=dataWidth s := rfl
  have hheight : (tapeBoard s).height=10 := rfl
  unfold Board.neighbor
  simp only [hwidth,hheight,data_cell_col _ _ _ hx,data_cell_row _ _ _ hx,Nat.not_le.mpr hv,if_false]
  cases d
  · by_cases h : y>0
    · simp only [h,if_true,Option.some.injEq,dataCell,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hh:=Nat.le_mul_of_pos_right (dataWidth s) h
      omega
    · simp [h]
  · simp only [dataCell,Nat.mul_succ]
    split <;> simp_all <;> omega
  · by_cases h : x>0
    · simp only [h,if_true,Option.some.injEq,dataCell]
      omega
    · simp [h]
  · simp only [dataCell]
    split <;> simp_all <;> omega

theorem far_floor (s x : Nat) (hx : 0<x ∧ x≤2*s+1) :
    tapeChar s x 3 = if x%2=0 then '@' else ' ' := by
  simp [tapeChar,show x≠0 by omega,show x≠2*s+2 by omega,hx.2]

theorem far_floor_tile (s x : Nat) (hx : 0<x ∧ x≤2*s+1) (st : State) :
    (tapeBoard s).tile st (dataCell s x 3)=' ' := by
  have hx' : x<dataWidth s := by unfold dataWidth; omega
  have h:=data_cell_grid s x 3 hx' (by decide)
  unfold Board.tile
  have hg : (tapeBoard s).gates=[] := rfl
  rw [h,hg,far_floor s x hx]
  split <;> simp

theorem far_up_char (s x : Nat) (hx : 5≤x ∧ x≤2*s+1) :
    tapeChar s x 2 = if x=2*s ∨ x=2*s+1 then 'v' else '#' := by
  simp [tapeChar,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega,
    show x≠3 by omega,show x≠4 by omega]

theorem far_down_char (s x : Nat) (hx : 5≤x ∧ x≤2*s) :
    tapeChar s x 4='#' := by
  simp [tapeChar,show x≠2*s+1 by omega,show x≠2*s+2 by omega,
    show x≠2 by omega,show x≠1 by omega]

theorem far_up_tile (s x : Nat) (hx : 5≤x ∧ x≤2*s+1) (st : State) :
    (tapeBoard s).tile st (dataCell s x 2)=if x=2*s ∨ x=2*s+1 then 'v' else '#' := by
  have hx' : x<dataWidth s := by unfold dataWidth; omega
  have h:=data_cell_grid s x 2 hx' (by decide)
  unfold Board.tile
  have hg : (tapeBoard s).gates=[] := rfl
  rw [h,hg,far_up_char s x hx]
  split <;> simp

theorem far_down_tile (s x : Nat) (hx : 5≤x ∧ x≤2*s) (st : State) :
    (tapeBoard s).tile st (dataCell s x 4)='#' := by
  have hx' : x<dataWidth s := by unfold dataWidth; omega
  have h:=data_cell_grid s x 4 hx' (by decide)
  unfold Board.tile
  have hg : (tapeBoard s).gates=[] := rfl
  rw [h,hg,far_down_char s x hx]
  simp

theorem one_data_micro {s x y x' y' : Nat} {d : Dir} {bit : Bool} {c a : Char}
    (hn : (tapeBoard s).neighbor (dataCell s x y) d=some (dataCell s x' y'))
    (hne : dataCell s x y ≠ dataCell s x' y')
    (ha : (tapeBoard s).tile (oneData s x y bit) (dataCell s x y)=a)
    (hc : (tapeBoard s).tile (oneData s x y bit) (dataCell s x' y')=c)
    (hperm : permits a d=true ∧ permits c d=true)
    (hnorm : c≠'#' ∧ c≠'.' ∧ c≠'X' ∧ c≠'R') :
    micro (tapeBoard s) (oneData s x y bit) 0 d=some (oneData s x' y' bit,belt c) := by
  have hg : (tapeBoard s).gates=[] := rfl
  have hp : (oneData s x y bit).pos.getD 0 none=some (dataCell s x y) := rfl
  have hocc : (oneData s x y bit).pos.contains (some (dataCell s x' y'))=false := by
    simp [oneData,Array.contains_iff_mem,Ne.symm hne,hne]
  simp only [micro,hp,Option.bind_eq_bind,Option.some_bind,hn,ha,hc,hocc,hperm.1,hperm.2,hg,
    List.idxOf_nil,List.length_nil,Nat.not_lt_zero,if_false]
  simp [hnorm.1,hnorm.2.1,hnorm.2.2.1,hnorm.2.2.2,oneData]

theorem one_data_block {s x y x' y' : Nat} {d : Dir} {bit : Bool}
    (hn : (tapeBoard s).neighbor (dataCell s x y) d=some (dataCell s x' y'))
    (hc : (tapeBoard s).tile (oneData s x y bit) (dataCell s x' y')='#') :
    micro (tapeBoard s) (oneData s x y bit) 0 d=none := by
  have hp : (oneData s x y bit).pos.getD 0 none=some (dataCell s x y) := rfl
  simp [micro,hp,hn,hc]

theorem one_data_not_lost (s x y : Nat) (bit : Bool) :
    lost (tapeBoard s) (oneData s x y bit)=false := by
  simp [lost,living,tapeBoard,oneData]

theorem far_right_micro (s x : Nat) (hx : 5≤x ∧ x<2*s+1) (bit : Bool) :
    micro (tapeBoard s) (oneData s x 3 bit) 0 .right =
      some (oneData s (x+1) 3 bit,none) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hw' : x+1<dataWidth s := by unfold dataWidth; omega
  refine one_data_micro (d:=.right) (a:=' ') (c:=' ') (x':=x+1) (y':=3) (by simp [data_neighbor s x 3 hw (by decide) .right,hw']) ?_
    (far_floor_tile _ _ (by omega) _) (far_floor_tile _ _ (by omega) _) (by decide) (by decide)
  unfold dataCell; omega

theorem far_left_micro (s x : Nat) (hx : 5<x ∧ x≤2*s+1) (bit : Bool) :
    micro (tapeBoard s) (oneData s x 3 bit) 0 .left =
      some (oneData s (x-1) 3 bit,none) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hp : 0<x := by omega
  refine one_data_micro (d:=.left) (a:=' ') (c:=' ') (x':=x-1) (y':=3) (by simp [data_neighbor s x 3 hw (by decide) .left,hp]) ?_
    (far_floor_tile _ _ (by omega) _) (far_floor_tile _ _ (by omega) _) (by decide) (by decide)
  unfold dataCell; omega

theorem far_down_micro (s x : Nat) (hx : 5≤x ∧ x≤2*s) (bit : Bool) :
    micro (tapeBoard s) (oneData s x 3 bit) 0 .down=none := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  exact one_data_block (d:=.down) (x':=x) (y':=4) (by simp [data_neighbor s x 3 hw (by decide) .down])
    (far_down_tile _ _ hx _)

theorem far_up_micro (s x : Nat) (hx : 5≤x ∧ x≤2*s+1)
    (bit : Bool) :
    micro (tapeBoard s) (oneData s x 3 bit) 0 .up =
      if x=2*s ∨ x=2*s+1 then some (oneData s x 2 bit,some .down) else none := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hpos : dataCell s x 3≠dataCell s x 2 := by
    have hh:=data_width_pos s
    unfold dataCell
    simp only [Nat.mul_succ]
    omega
  by_cases h : x=2*s ∨ x=2*s+1
  · rw [if_pos h]
    refine one_data_micro (d:=.up) (a:=' ') (c:='v') (x':=x) (y':=2) (by simp [data_neighbor s x 3 hw (by decide) .up]) hpos
      (far_floor_tile _ _ (by omega) _) ?_ (by decide) (by decide)
    simp [far_up_tile _ _ hx _,h]
  · rw [if_neg h]
    exact one_data_block (d:=.up) (x':=x) (y':=2) (by simp [data_neighbor s x 3 hw (by decide) .up])
      (by simp [far_up_tile _ _ hx _,h])

theorem far_bounce_micro (s x : Nat) (hx : 5≤x ∧ x≤2*s+1)
    (h : x=2*s ∨ x=2*s+1) (bit : Bool) :
    micro (tapeBoard s) (oneData s x 2 bit) 0 .down =
      some (oneData s x 3 bit,none) := by
  have hw : x<dataWidth s := by unfold dataWidth; omega
  have hpos : dataCell s x 2≠dataCell s x 3 := by
    have hh:=data_width_pos s
    unfold dataCell
    simp only [Nat.mul_succ]
    omega
  refine one_data_micro (d:=.down) (a:='v') (c:=' ') (x':=x) (y':=3) (by simp [data_neighbor s x 2 hw (by decide) .down]) hpos
    ?_ (far_floor_tile _ _ (by omega) _) (by decide) (by decide)
  simp [far_up_tile _ _ hx _,h]

-- Exact original conveyor phases for each of the far-path cases.
-- No red or straight gate lies on these tracks.
local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

theorem actual_far_step (s x y : Nat) (d : Dir) (bit : Bool)
    (h : FarStep s (x:Int) d (y:Int)) :
    phase (tapeBoard s) 0 3 [] (oneData s x 3 bit) d=some (oneData s y 3 bit) := by
  cases d
  · simp [FarStep] at h
    obtain ⟨h1,h2,he⟩:=h
    have hy : y=x := by omega
    subst y
    have hx : 5≤x ∧ x≤2*s+1 := by omega
    rw [phase]
    simp only [List.contains_nil,if_false,far_up_micro s x hx bit]
    by_cases h : x=2*s ∨ x=2*s+1
    · rw [if_pos h]
      simp only [one_data_not_lost,if_false,Bool.false_eq_true,phase]
      have hm : mark (oneData s x 2 bit) 0 .down ≠ mark (oneData s x 3 bit) 0 .up := by
        simp [mark,oneData]
      have hm' : (mark (oneData s x 2 bit) 0 .down == mark (oneData s x 3 bit) 0 .up)=false := by simpa using hm
      simp [hm',hm,far_bounce_micro s x hx h bit]
    · simp [h]
  · simp [FarStep] at h
    obtain ⟨h1,h2,he⟩:=h
    have hy : y=x := by omega
    subst y
    simp [phase,far_down_micro s x (by omega) bit]
  · simp [FarStep] at h
    obtain ⟨h1,h2,he⟩:=h
    have hy : y=x-1 := by omega
    subst y
    simp [phase,far_left_micro s x (by omega) bit]
  · simp [FarStep] at h
    obtain ⟨h1,h2,he⟩:=h
    have hy : y=x+1 := by omega
    subst y
    simp [phase,far_right_micro s x (by omega) bit]

def farClear (s x : Nat) (d : Dir) (extra : Array (Option Nat)) : Prop :=
  match d with
  | .left => some (dataCell s (x-1) 3) ∉ extra
  | .right => some (dataCell s (x+1) 3) ∉ extra
  | .up => some (dataCell s x 2) ∉ extra ∧ some (dataCell s x 3) ∉ extra
  | .down => some (dataCell s x 4) ∉ extra

theorem one_probe_clear {s x y x' y' : Nat} {d : Dir} {bit : Bool}
    {extra : Array (Option Nat)}
    (hn : (tapeBoard s).neighbor (dataCell s x y) d=some (dataCell s x' y'))
    (h : some (dataCell s x' y') ∉ extra) :
    clearProbe (tapeBoard s) (oneData s x y bit) 0 d extra := by
  intro p q hp hq
  have he : (oneData s x y bit).pos.getD 0 none=some (dataCell s x y) := rfl
  rw [he] at hp
  simp only [Option.some.injEq] at hp
  subst p
  rw [hn] at hq
  simp only [Option.some.injEq] at hq
  subst q
  exact h

theorem far_phase_safe (s x y : Nat) (d : Dir) (bit : Bool) (extra : Array (Option Nat))
    (h : FarStep s (x:Int) d (y:Int)) (hc : farClear s x d extra) :
    phaseSafe (tapeBoard s) 0 extra 3 [] (oneData s x 3 bit) d := by
  have hbase : 0<(oneData s x 3 bit).pos.size := by simp [oneData]
  have h1 : lost (tapeBoard s) (oneData s x 2 bit)=false := one_data_not_lost _ _ _ _
  have h2 : lost (tapeBoard s) (augment (oneData s x 2 bit) extra)=false := by
    unfold lost
    rw [living_augment,show living (oneData s x 2 bit)=1 by rfl,show (tapeBoard s).goals.size=1 by rfl]
    simp
  have hbound : 5≤x ∧ x≤2*s+1 := by
    cases d <;> simp [FarStep] at h <;> omega
  have hwidth : x<dataWidth s := by unfold dataWidth; omega
  cases d
  · have hp : clearProbe (tapeBoard s) (oneData s x 3 bit) 0 .up extra :=
      one_probe_clear (by simp [data_neighbor s x 3 hwidth (by decide) .up]) hc.1
    have hq : clearProbe (tapeBoard s) (oneData s x 2 bit) 0 .down extra :=
      one_probe_clear (by simp [data_neighbor s x 2 hwidth (by decide) .down]) hc.2
    simp only [phaseSafe,hbase,true_and,List.contains_nil,if_false,far_up_micro s x hbound bit]
    refine ⟨hp,?_⟩
    by_cases hu : x=2*s ∨ x=2*s+1
    · rw [if_pos hu]
      have hm : mark (oneData s x 2 bit) 0 .down ≠ mark (oneData s x 3 bit) 0 .up := by simp [mark,oneData]
      have hm' : (mark (oneData s x 2 bit) 0 .down == mark (oneData s x 3 bit) 0 .up)=false := by simpa using hm
      have hh : 0<(oneData s x 2 bit).pos.size := by simp [oneData]
      simp [h1,h2,phaseSafe,hh,hm,hm',hq,far_bounce_micro s x hbound hu bit]
    · rw [if_neg hu]
      trivial
  · have hx : 5≤x ∧ x≤2*s := by simp [FarStep] at h; omega
    have hp : clearProbe (tapeBoard s) (oneData s x 3 bit) 0 .down extra :=
      one_probe_clear (by simp [data_neighbor s x 3 hwidth (by decide) .down]) hc
    simp [phaseSafe,hbase,hp,far_down_micro s x hx bit]
  · have hx : 5<x ∧ x≤2*s+1 := by simp [FarStep] at h; omega
    have hp : clearProbe (tapeBoard s) (oneData s x 3 bit) 0 .left extra :=
      one_probe_clear (by simp [data_neighbor s x 3 hwidth (by decide) .left,show 0<x by omega]) hc
    simp [phaseSafe,hbase,hp,far_left_micro s x hx bit]
  · have hx : 5≤x ∧ x<2*s+1 := by simp [FarStep] at h; omega
    have hp : clearProbe (tapeBoard s) (oneData s x 3 bit) 0 .right extra :=
      one_probe_clear (by simp [data_neighbor s x 3 hwidth (by decide) .right,
        show x+1<dataWidth s by unfold dataWidth; omega]) hc
    simp [phaseSafe,hbase,hp,far_right_micro s x hx bit]

theorem actual_far_extra_step (s x y : Nat) (d : Dir) (bit : Bool)
    (extra : Array (Option Nat))
    (h : FarStep s (x:Int) d (y:Int)) (hc : farClear s x d extra) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s x 3 bit) extra) d=
      some (augment (oneData s y 3 bit) extra) := by
  have hsafe:=far_phase_safe s x y d bit extra h hc
  have hl:=phase_frame (tapeBoard s) 0 extra 3 [] (oneData s x 3 bit) d hsafe
  rw [actual_far_step s x y d bit h] at hl
  have hk : 3≤(tapeBoard s).grid.size*8+1 := by simp [tapeBoard]; omega
  exact phase_fuel_mono _ _ _ _ _ _ _ _ hk hl

-- A mixed serial round has only two possible offsets: records processed
-- earlier have the new offset, and records not yet processed the old one.
-- Their original even home cells are at least two cells apart.
def farExterior (s i bound : Nat) (old new : Int) (extra : Array (Option Nat)) : Prop :=
  ∀ q, some q∈extra →
    q%dataWidth s < bound ∨
    (q/dataWidth s=3 ∧ ∃ j : Nat, j≠i ∧ ∃ v : Int, (v=old ∨ v=new) ∧
      ((q%dataWidth s : Nat) : Int)=2*(j:Int)+v)

theorem no_mixed_collision (s i bound x y : Nat) (old new : Int)
    (hx : (x:Int)=2*(i:Int)+old) (hy : (y:Int)=2*(i:Int)+new)
    (hoff : -1≤new-old ∧ new-old≤1)
    (hbx : bound≤x) (hby : bound≤y)
    (hwx : x<dataWidth s) (hwy : y<dataWidth s)
    (extra : Array (Option Nat)) (hf : farExterior s i bound old new extra) :
    some (dataCell s y 3) ∉ extra ∧ some (dataCell s x 2) ∉ extra ∧
      some (dataCell s x 4) ∉ extra := by
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases hf _ h with hn|⟨_,j,hj,v,hv,hcol⟩
    · rw [data_cell_col _ _ _ hwy] at hn; omega
    · rw [data_cell_col _ _ _ hwy,hy] at hcol
      apply distinct_far_cells (i:=i) (j:=j) (u:=new) (v:=v) (Ne.symm hj) _ hcol
      rcases hv with rfl|rfl <;> omega
  · intro h
    rcases hf _ h with hn|⟨hn,_,_,_,_,_⟩
    · rw [data_cell_col _ _ _ hwx] at hn; omega
    · rw [data_cell_row _ _ _ hwx] at hn; contradiction
  · intro h
    rcases hf _ h with hn|⟨hn,_,_,_,_,_⟩
    · rw [data_cell_col _ _ _ hwx] at hn; omega
    · rw [data_cell_row _ _ _ hwx] at hn; contradiction

theorem actual_mixed_far_step (s i bound x y : Nat) (old new : Int)
    (d : Dir) (bit : Bool) (extra : Array (Option Nat))
    (hx : (x:Int)=2*(i:Int)+old) (hy : (y:Int)=2*(i:Int)+new)
    (hoff : -1≤new-old ∧ new-old≤1)
    (hbx : bound≤x) (hby : bound≤y)
    (hf : farExterior s i bound old new extra)
    (h : FarStep s (x:Int) d (y:Int)) :
    phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) []
      (augment (oneData s x 3 bit) extra) d=
      some (augment (oneData s y 3 bit) extra) := by
  have hdomain : x<dataWidth s ∧ y<dataWidth s := by
    cases d <;> simp [FarStep,dataWidth] at * <;> omega
  obtain ⟨hfloor,hup,hdown⟩:=no_mixed_collision s i bound x y old new hx hy hoff hbx hby
      hdomain.1 hdomain.2 extra hf
  apply actual_far_extra_step s x y d bit extra h
  cases d
  · simp [FarStep] at h
    obtain ⟨_,_,hh⟩:=h
    have he : x=y := by omega
    subst y
    exact ⟨hup,hfloor⟩
  · exact hdown
  · simp [FarStep] at h
    obtain ⟨_,_,hh⟩:=h
    have he : y=x-1 := by omega
    subst y
    exact hfloor
  · simp [FarStep] at h
    obtain ⟨_,_,hh⟩:=h
    have he : y=x+1 := by omega
    subst y
    exact hfloor

end Bobbies
