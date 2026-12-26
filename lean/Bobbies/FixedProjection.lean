import Bobbies.PackedIsolation

namespace Bobbies

theorem fixed_boundary_char (s : Nat) (hs : 4≤s) (p : Point) (hp : p∈blocked) :
    packedChar s p=fixedChar p := by
  have h:=no_collision_all_sizes s hs p hp
  have hb : packedTapeChar s p='#' := by
    by_cases ht : packedTapeChar s p='#'
    · exact ht
    · exact False.elim (h ((packed_tape_support s p hs).mp ht))
  simp [packedChar,hb]

theorem actual_fixed_bounds (s p : Nat) (hp : packPoint p∈fixedRooms.flatten) :
    p<25*81 ∧ p<(actualPackA s).grid.size := by
  have hb:=of_decide_eq_true (List.all_eq_true.mp all_fixed_rooms_in_bounds _ hp)
  simp [packPoint] at hb
  rw [actual_grid_size]
  unfold packHeight
  omega

theorem packed_fixed_tile_equal (s : Nat) (hs : 4≤s) (st : State) (p : Nat)
    (h : p<25*81) (hp : packPoint p∈blocked) :
    (actualPackA s).tile st p = (actualPackA 4).tile st p := by
  have hs' : p<(actualPackA s).grid.size := by rw [actual_grid_size]; unfold packHeight; omega
  have h4 : p<(actualPackA 4).grid.size := by simpa [actual_grid_size,packHeight] using h
  have ht : (actualPackA s).grid.getD p '#'=(actualPackA 4).grid.getD p '#' := by
    rw [actual_pack_char s p hs',actual_pack_char 4 p h4,
      fixed_boundary_char s hs _ hp,fixed_boundary_char 4 (by decide) _ hp]
  have hg : (actualPackA s).gates=(actualPackA 4).gates := rfl
  unfold Board.tile
  rw [ht,hg]

theorem extended_boundary_wall (s : Nat) (hs : 4≤s) (p : Nat)
    (h : p<(actualPackA s).grid.size) (hout : 25*81≤p)
    (hb : packPoint p∈blocked) (st : State) :
    (actualPackA s).tile st p='#' := by
  have hfixed : packPoint p∉fixedRooms.flatten := by
    intro he; have hh:=actual_fixed_bounds s p he; omega
  have hchar : (actualPackA s).grid.getD p '#'='#' := by
    rw [actual_pack_char _ _ h,fixed_boundary_char s hs _ hb,fixed_char_wall _ hfixed]
    rfl
  exact wall_static (Or.inl rfl) hchar

-- The fixed rooms occupy the same physical indices for all tape lengths.
-- The only extra neighboring cell exposed by extending the tape is a
-- wall under the bottom of the 81-row representative rectangle.
theorem fixed_neighbor_compare (s p : Nat) (d : Dir) (hp : p<25*81) :
    ((actualPackA s).neighbor p d=(actualPackA 4).neighbor p d ∧
      ∀ q, (actualPackA 4).neighbor p d=some q → q<25*81) ∨
    (∃ q, (actualPackA 4).neighbor p d=none ∧
      (actualPackA s).neighbor p d=some q ∧ 25*81≤q) := by
  have h0 : p<(actualPackA s).grid.size := by rw [actual_grid_size]; unfold packHeight; omega
  have h4 : p<(actualPackA 4).grid.size := by simpa [actual_grid_size,packHeight] using hp
  have hnot : ¬p≥(actualPackA s).grid.size := by omega
  have hnot4 : ¬p≥(actualPackA 4).grid.size := by omega
  have hh : packHeight 4=81 := rfl
  cases d
  · left
    simp only [Board.neighbor,pack_width,pack_height,hnot,hnot4,if_false,hh]
    constructor
    · trivial
    · intro q h
      split at h <;> simp_all <;> omega
  · by_cases hd : p/25+1<81
    · have hs' : p/25+1<packHeight s := by unfold packHeight; omega
      left
      simp [Board.neighbor,hnot,hnot4,pack_width,pack_height,hh,hd,hs']
      omega
    · by_cases he : p/25+1<packHeight s
      · right
        refine ⟨p+25,?_,?_,by omega⟩
        · simp [Board.neighbor,hnot4,pack_width,pack_height,hh,hd]
        · simp [Board.neighbor,hnot,pack_width,pack_height,he]
      · left
        simp [Board.neighbor,hnot,hnot4,pack_width,pack_height,hh,hd,he]
  · left
    simp only [Board.neighbor,pack_width,pack_height,hnot,hnot4,if_false]
    constructor
    · trivial
    · intro q h
      split at h <;> simp_all <;> omega
  · left
    simp only [Board.neighbor,pack_width,pack_height,hnot,hnot4,if_false]
    constructor
    · trivial
    · intro q h
      split at h <;> simp_all <;> omega

theorem micro_no_entity (b : Board) (st : State) (i : Nat) (d : Dir)
    (h : st.pos.getD i none=none) : micro b st i d=none := by simp [micro,h]
theorem micro_no_neighbor (b : Board) (st : State) (i p : Nat) (d : Dir)
    (hp : st.pos.getD i none=some p) (hn : b.neighbor p d=none) :
    micro b st i d=none := by simp [micro,hp,hn]
theorem micro_wall_neighbor (b : Board) (st : State) (i p q : Nat) (d : Dir)
    (hp : st.pos.getD i none=some p) (hn : b.neighbor p d=some q)
    (hw : b.tile st q='#') : micro b st i d=none := by simp [micro,hp,hn,hw]
theorem micro_equal_probe (a b : Board) (st : State) (i p q : Nat) (d : Dir)
    (hp : st.pos.getD i none=some p)
    (ha : a.neighbor p d=some q) (hb : b.neighbor p d=some q)
    (ht : a.tile st p=b.tile st p) (htq : a.tile st q=b.tile st q)
    (hg : a.gates=b.gates) :
    micro a st i d=micro b st i d := by
  simp only [micro,hp,ha,hb,Option.bind_eq_bind,Option.some_bind,ht,htq,hg]

theorem actual_fixed_micro_equal (s : Nat) (hs : 4≤s) (st : State)
    (i : Nat) (d : Dir) (hR : Located (fun p=>packPoint p∈fixedRooms.flatten) st i) :
    micro (actualPackA s) st i d=micro (actualPackA 4) st i d := by
  cases hp : st.pos.getD i none with
  | none => rw [micro_no_entity _ _ _ _ hp,micro_no_entity _ _ _ _ hp]
  | some p =>
    have hfixed:=hR p hp
    have hbounds:=actual_fixed_bounds s p hfixed
    rcases fixed_neighbor_compare s p d hbounds.1 with ⟨hn,hvalid⟩|⟨q,hn4,hns,houtside⟩
    · cases hq : (actualPackA 4).neighbor p d with
      | none => rw [micro_no_neighbor _ _ _ _ _ hp (hn.trans hq),micro_no_neighbor _ _ _ _ _ hp hq]
      | some q =>
        have hns : (actualPackA s).neighbor p d=some q := hn.trans hq
        have hqB : packPoint q∈blocked := List.mem_flatMap.mpr
          ⟨packPoint p,hfixed,pack_neighbor_boundary 4 p q d hq⟩
        have hpB : packPoint p∈blocked := List.mem_flatMap.mpr ⟨packPoint p,hfixed,by simp [withBoundary]⟩
        have ht:=packed_fixed_tile_equal s hs st p hbounds.1 hpB
        have htq:=packed_fixed_tile_equal s hs st q (hvalid q hq) hqB
        have hg : (actualPackA s).gates=(actualPackA 4).gates := rfl
        exact micro_equal_probe _ _ _ _ _ _ _ hp hns hq ht htq hg
    · have hb : packPoint q∈blocked := List.mem_flatMap.mpr
        ⟨packPoint p,hfixed,pack_neighbor_boundary s p q d hns⟩
      have hv:=pack_neighbor_valid s p q d hns
      have hwall:=extended_boundary_wall s hs q hv houtside hb st
      rw [micro_wall_neighbor _ _ _ _ _ _ hp hns hwall,micro_no_neighbor _ _ _ _ _ hp hn4]

theorem actual_fixed_phase_equal (s : Nat) (hs : 4≤s) (st : State)
    (i k : Nat) (d : Dir) (seen : List Mark)
    (hR : Located (fun p=>packPoint p∈fixedRooms.flatten) st i) :
    phase (actualPackA s) i k seen st d=phase (actualPackA 4) i k seen st d := by
  induction k generalizing st d seen with
  | zero => rfl
  | succ k ih =>
    simp only [phase]
    split
    · trivial
    · rw [actual_fixed_micro_equal s hs st i d hR]
      cases hm : micro (actualPackA 4) st i d with
      | none => rfl
      | some pair =>
        obtain ⟨t,e⟩:=pair
        cases e with
        | none => rfl
        | some e =>
          have hlose : lost (actualPackA s) t=lost (actualPackA 4) t := rfl
          change (if lost (actualPackA s) t then some t else phase (actualPackA s) i k (mark st i d::seen) t e) =
            (if lost (actualPackA 4) t then some t else phase (actualPackA 4) i k (mark st i d::seen) t e)
          rw [hlose]
          split
          · trivial
          · exact ih t e _ (micro_located _ _ (packed_fixed_closed 4 (by decide)) hR hm)

end Bobbies
