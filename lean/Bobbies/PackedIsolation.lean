import Bobbies.PackedMap

namespace Bobbies

theorem boundary_symm (p q : Point) (h : q∈withBoundary p) : p∈withBoundary q := by
  obtain ⟨x,y⟩:=p
  obtain ⟨u,v⟩:=q
  simp only [withBoundary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  by_cases hy : y>0 <;> by_cases hv : v>0 <;> simp_all <;> omega

theorem pack_neighbor_boundary (s p q : Nat) (d : Dir)
    (h : (actualPackA s).neighbor p d=some q) :
    packPoint q∈withBoundary (packPoint p) := by
  have hi:=neighbor_source h
  rw [actual_grid_size] at hi
  have hnot : ¬25*packHeight s≤p := by omega
  simp [Board.neighbor,pack_width,pack_height,actual_grid_size,hnot] at h
  cases d
  · simp only at h
    split at h
    · rename_i hp
      simp at h; subst q
      simp [packPoint,withBoundary]
      omega
    · simp at h
  · simp only at h
    split at h
    · rename_i hp
      simp at h; subst q
      simp [packPoint,withBoundary]
      omega
    · simp at h
  · simp only at h
    split at h
    · rename_i hp
      simp at h; subst q
      simp [packPoint,withBoundary]
      omega
    · simp at h
  · simp only at h
    split at h
    · rename_i hp
      simp at h; subst q
      simp [packPoint,withBoundary]
      omega
    · simp at h

theorem pack_neighbor_valid (s p q : Nat) (d : Dir)
    (h : (actualPackA s).neighbor p d=some q) : q<(actualPackA s).grid.size := by
  have hi:=neighbor_source h
  rw [actual_grid_size] at hi ⊢
  have hnot : ¬25*packHeight s≤p := by omega
  simp [Board.neighbor,pack_width,pack_height,actual_grid_size,hnot] at h
  cases d <;> simp at h <;> omega

theorem packed_tile_nonwall (s : Nat) (p : Point) (hs : 4≤s) :
    packedChar s p≠'#' ↔ packedTape s p ∨ p∈fixedRooms.flatten := by
  by_cases h : packedTape s p
  · have ht:=(packed_tape_support s p hs).mpr h
    simp [packedChar,ht,h]
  · have ht : packedTapeChar s p='#' := by
      by_cases he : packedTapeChar s p='#'
      · exact he
      · exact False.elim (h ((packed_tape_support s p hs).mp he))
    simp only [packedChar,h,ht,if_true,false_or]
    constructor
    · intro hf
      by_cases hmem : p∈fixedRooms.flatten
      · exact hmem
      · exact False.elim (hf (fixed_char_wall p hmem))
    · intro hmem
      have hkey := (fixed_key_mem p).mpr hmem
      obtain ⟨⟨q,c⟩,hq,he⟩:=List.mem_map.mp hkey
      simp at he; subst q
      rw [fixed_char_mem p c hq]
      have hc := List.all_eq_true.mp packed_room_nonwall (p,c) hq
      simpa using hc

theorem rotate_wall (c : Char) : rotateTile c='#' ↔ c='#' := by
  unfold rotateTile
  split <;> simp_all

theorem actual_nonwall_owner (s p : Nat) (hs : 4≤s) (hp : p<(actualPackA s).grid.size)
    (st : State) (h : (actualPackA s).tile st p≠'#') :
    packedTape s (packPoint p) ∨ packPoint p∈fixedRooms.flatten := by
  apply (packed_tile_nonwall s _ hs).mp
  intro he
  have hg : (actualPackA s).grid.getD p '#'='#' := by rw [actual_pack_char s p hp,he]; rfl
  exact h (wall_static (Or.inl rfl) hg)

theorem packed_tape_closed (s : Nat) (hs : 4≤s) :
    ClosedRegion (actualPackA s) (fun p=>packedTape s (packPoint p)) := by
  intro st p q d hp hn hwall _
  have hq:=actual_nonwall_owner s q hs (pack_neighbor_valid s p q d hn) st hwall
  rcases hq with hq|hq
  · exact hq
  · have hboundary := boundary_symm (packPoint p) (packPoint q) (pack_neighbor_boundary s p q d hn)
    have hblocked : packPoint p∈blocked := List.mem_flatMap.mpr ⟨packPoint q,hq,hboundary⟩
    exact False.elim (no_collision_all_sizes s hs _ hblocked hp)

theorem packed_fixed_closed (s : Nat) (hs : 4≤s) :
    ClosedRegion (actualPackA s) (fun p=>packPoint p∈fixedRooms.flatten) := by
  intro st p q d hp hn hwall _
  have hq:=actual_nonwall_owner s q hs (pack_neighbor_valid s p q d hn) st hwall
  rcases hq with hq|hq
  · have hblocked : packPoint q∈blocked :=
      List.mem_flatMap.mpr ⟨packPoint p,hp,pack_neighbor_boundary s p q d hn⟩
    exact False.elim (no_collision_all_sizes s hs _ hblocked hq)
  · exact hq

def fixedNumber := fixedRooms.length
def fixedRoomAt (j : Nat) := fixedRooms.getD j []
def fixedIsolationIndices : Bool :=
  (List.range fixedNumber).all (fun i => (List.range fixedNumber).all (fun j =>
    if i=j then true else disjointRooms (fixedRoomAt i) (fixedRoomAt j)))

theorem fixed_isolation_indices : fixedIsolationIndices=true := by native_decide

theorem fixed_room_boundary (i j : Nat) (hi : i<fixedNumber) (hj : j<fixedNumber)
    (hij : i≠j) (p q : Point) (hp : p∈fixedRoomAt i) (hq : q∈fixedRoomAt j) :
    q∉withBoundary p := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp fixed_isolation_indices i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [hij,if_false,disjointRooms] at h
  have h':=List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  simpa using h'

theorem fixed_room_mem_flatten (j : Nat) (hj : j<fixedNumber) (p : Point)
    (hp : p∈fixedRoomAt j) : p∈fixedRooms.flatten := by
  apply List.mem_flatten.mpr
  have hj' : j<fixedRooms.length:=hj
  refine ⟨fixedRooms[j]'hj',List.getElem_mem _,?_⟩
  simpa [fixedRoomAt,hj'] using hp

theorem fixed_flatten_room (p : Point) (h : p∈fixedRooms.flatten) :
    ∃ j, j<fixedNumber ∧ p∈fixedRoomAt j := by
  obtain ⟨l,hl,hp⟩:=List.mem_flatten.mp h
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hl
  exact ⟨j,hj,by simpa [fixedRoomAt,hj,he] using hp⟩

theorem actual_fixed_room_closed (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber) :
    ClosedRegion (actualPackA s) (fun p=>packPoint p∈fixedRoomAt j) := by
  intro st p q d hp hn hw hdot
  have hq:=packed_fixed_closed s hs st p q d (fixed_room_mem_flatten j hj _ hp) hn hw hdot
  obtain ⟨k,hk,hq'⟩:=fixed_flatten_room _ hq
  by_cases h : j=k
  · simpa [h] using hq'
  · exact False.elim (fixed_room_boundary j k hj hk h _ _ hp hq'
      (pack_neighbor_boundary s p q d hn))

def requiredIndex (s j : Nat) : Nat := [s+2,s+1,s-1,s+3].getD j 0
def requiredGoal (j : Nat) : Point := [(45,15),(1,16),(3,11),(1,23)].getD j (0,0)

theorem tape_slot_point (s j : Nat) (hj : 1≤j∧j≤s) :
    packedTape s (packPoint (packIndex (tapeOffset s+2*(j:Int),3))) := by
  rw [pack_point_index _ (by unfold tapeOffset; omega) (by simp)]
  unfold packedTape tapeOpen tapeOffset
  simp
  omega

theorem fixed_starts_mem :
    (65,17)∈fixedRoomAt 0 ∧ (3,16)∈fixedRoomAt 1 ∧
    (5,10)∈fixedRoomAt 2 ∧ (1,21)∈fixedRoomAt 3 := by native_decide

theorem start_classify (s : Nat) (hs : 4≤s) (i p : Nat)
    (h : (actualPackStart s).pos[i]?=some (some p)) :
    packedTape s (packPoint p) ∨
      ∃ j, j<fixedNumber ∧ packPoint p∈fixedRoomAt j ∧ i=requiredIndex s j := by
  have hi: i<s+4 := by
    have hh := (Array.getElem?_eq_some_iff.mp h).1
    simp [actualPackStart] at hh
    omega
  simp only [actualPackStart,List.getElem?_toArray,List.getElem?_map] at h
  by_cases hsmall : i<s-1
  · rw [List.getElem?_append_left (by simp; exact hsmall),List.getElem?_map,
      List.getElem?_range hsmall] at h
    simp at h
    subst p
    left
    have hpoint : tapeOffset s+2*(i:Int)+4=tapeOffset s+2*((i+2:Nat):Int) := by omega
    rw [hpoint]
    exact tape_slot_point s (i+2) (by omega)
  · have hge : s-1≤i := by omega
    rw [List.getElem?_append_right (by simp; exact hge)] at h
    simp only [List.length_map,List.length_range] at h
    have hj : i-(s-1)=0 ∨ i-(s-1)=1 ∨ i-(s-1)=2 ∨ i-(s-1)=3 ∨ i-(s-1)=4 := by omega
    rcases hj with hj|hj|hj|hj|hj
    · simp [hj] at h
      subst p
      right
      refine ⟨2,by decide,?_,by simp [requiredIndex]; omega⟩
      rw [pack_point_index _ (by decide) (by decide)]
      exact fixed_starts_mem.2.2.1
    · simp [hj] at h
      subst p
      left
      have hpoint : tapeOffset s+2=tapeOffset s+2*(1:Nat) := by simp
      exact tape_slot_point s 1 (by omega)
    · simp [hj] at h
      subst p
      right
      refine ⟨1,by decide,?_,by simp [requiredIndex]; omega⟩
      rw [pack_point_index _ (by decide) (by decide)]
      exact fixed_starts_mem.2.1
    · simp [hj] at h
      subst p
      right
      refine ⟨0,by decide,?_,by simp [requiredIndex]; omega⟩
      rw [pack_point_index _ (by decide) (by decide)]
      exact fixed_starts_mem.1
    · simp [hj] at h
      subst p
      right
      refine ⟨3,by decide,?_,by simp [requiredIndex]; omega⟩
      rw [pack_point_index _ (by decide) (by decide)]
      exact fixed_starts_mem.2.2.2

def requiredGoalsCheck : Bool :=
  (List.range fixedNumber).all (fun j =>
    decide (requiredGoal j∈fixedRoomAt j) &&
    (actualPackA 4).goals.contains (packIndex (requiredGoal j)) &&
    decide ((requiredGoal j).1≤80 ∧ (requiredGoal j).2<25))

theorem requiredGoals_checked : requiredGoalsCheck=true := by native_decide

theorem required_goal_properties (s j : Nat) (hj : j<fixedNumber) :
    requiredGoal j∈fixedRoomAt j ∧ packIndex (requiredGoal j)∈(actualPackA s).goals ∧
    packPoint (packIndex (requiredGoal j))=requiredGoal j := by
  have h:=List.all_eq_true.mp requiredGoals_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Array.contains_iff_mem] at h
  exact ⟨h.1.1,h.1.2,pack_point_index _ h.2.1 h.2.2⟩

-- Every actual winning input word necessarily keeps each compulsory
-- control/guard rabbit alive and brings that very rabbit to its own goal,
-- for all n. No replacement by an unbounded number of data rabbits.
theorem actual_goal_forced (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber)
    (word : List Dir) (hw : won (actualPackA s) (run (actualPackA s) (actualPackStart s) word)=true) :
    (run (actualPackA s) (actualPackStart s) word).pos.getD (requiredIndex s j) none =
      some (packIndex (requiredGoal j)) := by
  let b:=actualPackA s
  let st:=actualPackStart s
  let t:=run b st word
  let q:=packIndex (requiredGoal j)
  obtain ⟨hRm,hg,hq⟩:=required_goal_properties s j hj
  have howner : packPoint q∈fixedRoomAt j := by simpa [q,hq] using hRm
  have hmem : some q∈t.pos := by
    have hgoals: b.goals.all (fun g=>t.pos.contains (some g))=true :=
      (Bool.and_eq_true_iff.mp hw).2
    obtain ⟨g,hg⟩:=Array.mem_iff_getElem?.mp hg
    obtain ⟨hgi,hqg⟩:=Array.getElem?_eq_some_iff.mp hg
    have hh := Array.all_eq_true.mp hgoals g hgi
    change t.pos.contains (some (actualPackA s).goals[g])=true at hh
    rw [hqg] at hh
    exact Array.contains_iff_mem.mp hh
  obtain ⟨i,hi⟩:=Array.mem_iff_getElem?.mp hmem
  let rel := fun p q =>
    (packedTape s (packPoint p) → packedTape s (packPoint q)) ∧
    (∀ k, k<fixedNumber → packPoint p∈fixedRoomAt k → packPoint q∈fixedRoomAt k)
  have htr:=run_transport (b:=b) (R:=rel) (fun _=>⟨id,fun _ _=>id⟩)
    (fun h1 h2=>⟨fun h=>h2.1 (h1.1 h),fun k hk h=>h2.2 k hk (h1.2 k hk h)⟩)
    (fun st p q d h hn hd => ⟨fun hp=>packed_tape_closed s hs st p q d hp h hn hd,
      fun k hk hp=>actual_fixed_room_closed s hs k hk st p q d hp h hn hd⟩) st word
  obtain ⟨p,hp,hrel⟩:=htr i q hi
  rcases start_classify s hs i p hp with hpT|⟨k,hk,hpR,hiEq⟩
  · have hqt:=hrel.1 hpT
    have hblocked : packPoint q∈blocked := List.mem_flatMap.mpr
      ⟨packPoint q,fixed_room_mem_flatten j hj _ howner,by simp [withBoundary]⟩
    exact False.elim (no_collision_all_sizes s hs _ hblocked hqt)
  · have hR':=hrel.2 k hk hpR
    have hkj : k=j := by
      by_cases h : k=j
      · exact h
      · exact False.elim (fixed_room_boundary k j hk hj h _ _ hR' howner (by simp [withBoundary]))
    subst k
    rw [hiEq] at hi
    have hh : t.pos[requiredIndex s j]?.getD none=some q := by rw [hi]; rfl
    simpa only [Array.getD_getElem?] using hh

end Bobbies
