import Bobbies.GuardClosure

namespace Bobbies

-- Unrotated integer coordinate model of the actual compact A format.
-- Rotation is solely its output orientation; the physical cells below
-- are exactly the tiles supplied to the original arrangement routine.
def tapeOffset (s : Nat) : Int := 22-2*(s:Int)

def packedTapeChar (s : Nat) (p : Point) : Char :=
  let x:=p.1-tapeOffset s
  if 0≤x ∧ x≤2*(s:Int)+2 ∧ p.2≤6 then tapeChar s x.toNat p.2 else '#'

theorem tape_char_support (s x y : Nat) (hs : 4≤s) (hx : x≤2*s+2) (hy : y≤6) :
    tapeChar s x y ≠ '#' ↔ tapeOpen s x y := by
  unfold tapeChar tapeOpen
  dsimp only
  split <;> rename_i h
  · subst y
    split <;> simp_all <;> omega
  · split <;> rename_i h'
    · subst y
      repeat' first | split | simp_all
      all_goals omega
    · split <;> rename_i h''
      · subst y
        repeat' first | split | simp_all
        all_goals omega
      · split <;> rename_i h'''
        · subst y
          repeat' first | split | simp_all
          all_goals omega
        · split <;> rename_i h''''
          · rcases h'''' with h|h <;> subst y
            all_goals repeat' first | split | simp_all
            all_goals omega
          · have h6 : y=6 := by omega
            subst y
            repeat' first | split | simp_all
            all_goals omega

theorem packed_tape_support (s : Nat) (p : Point) (hs : 4≤s) :
    packedTapeChar s p≠'#' ↔ packedTape s p := by
  unfold packedTapeChar packedTape tapeOffset
  dsimp only
  split
  · rename_i h
    have hnat : ((p.1-(22-2*(s:Int))).toNat:Int)=p.1-(22-2*(s:Int)) := Int.toNat_of_nonneg h.1
    have hx : (p.1-(22-2*(s:Int))).toNat≤2*s+2 := by omega
    rw [tape_char_support s _ _ hs hx h.2.2,hnat]
  · rename_i h
    simp only [ne_eq,not_true_eq_false,false_iff]
    unfold tapeOpen
    omega

def roomTiles (xs : List String) (ox : Int) (oy : Nat) : List (Point×Char) :=
  xs.zipIdx.flatMap (fun (row,y) =>
    (row.toList.zipIdx.filter (fun (c,_)=>c != '#')).map (fun (c,x)=>((ox+x,oy+y),c)))

def packedRooms : List (List (Point×Char)) :=
  [roomTiles controller5.rows 7 0,roomTiles ordinaryGuard 0 13,
   roomTiles sentinelGuard 0 7,roomTiles [">>v","^Xv","^@v",">^v","^o<","^X^"] 0 19]

theorem packed_rooms_keys : packedRooms.map (List.map Prod.fst)=fixedRooms := by native_decide

def allRoomTiles := packedRooms.flatten
theorem packed_keys_distinct : (allRoomTiles.map Prod.fst).Nodup := by native_decide
theorem packed_room_nonwall : allRoomTiles.all (fun t=>t.2 != '#')=true := by native_decide

def fixedChar (p : Point) : Char :=
  ((allRoomTiles.find? (fun t=>t.1==p)).map Prod.snd).getD '#'

def packedChar (s : Nat) (p : Point) : Char :=
  if packedTapeChar s p='#' then fixedChar p else packedTapeChar s p

theorem fixed_key_mem (p : Point) : p∈allRoomTiles.map Prod.fst ↔ p∈fixedRooms.flatten := by
  rw [←packed_rooms_keys]
  simp [allRoomTiles,List.map_flatten]

theorem find_unique_tile (l : List (Point×Char)) (p : Point) (c : Char)
    (h : (p,c)∈l) (hn : (l.map Prod.fst).Nodup) :
    ((l.find? (fun t=>t.1==p)).map Prod.snd).getD '#'=c := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    simp only [List.find?_cons]
    by_cases he : a.1=p
    · have ha : a=(p,c) := by
        rcases List.mem_cons.mp h with ha|ha
        · exact ha.symm
        · exact False.elim (hn.1 (List.mem_map.mpr ⟨(p,c),ha,he.symm⟩))
      simp [ha]
    · have hh : (a.1==p)=false := by simpa using he
      rw [hh]
      simp only [Bool.false_eq_true,if_false]
      exact ih (List.mem_cons.mp h |>.resolve_left (by intro he'; exact he (congrArg Prod.fst he').symm)) hn.2

theorem fixed_char_mem (p : Point) (c : Char) (h : (p,c)∈allRoomTiles) :
    fixedChar p=c := find_unique_tile _ _ _ h packed_keys_distinct

theorem fixed_char_wall (p : Point) (h : p∉fixedRooms.flatten) : fixedChar p='#' := by
  unfold fixedChar
  have hn : p∉allRoomTiles.map Prod.fst := fun h' => h ((fixed_key_mem p).mp h')
  have hfind : allRoomTiles.find? (fun t=>t.1==p)=none := by
    apply List.find?_eq_none.mpr
    intro t ht
    have hh : t.1≠p := fun he=>hn (List.mem_map.mpr ⟨t,ht,he⟩)
    simp [hh]
  simp [hfind]

theorem actual_packed_tape_tile (s : Nat) (p : Point) (hs : 4≤s)
    (hp : packedTape s p) : packedChar s p=packedTapeChar s p := by
  simp [packedChar,(packed_tape_support s p hs).mpr hp]

theorem actual_packed_fixed_tile (s : Nat) (hs : 4≤s) (p : Point) (c : Char)
    (hp : (p,c)∈allRoomTiles) : packedChar s p=c := by
  have hkey : p∈fixedRooms.flatten := (fixed_key_mem p).mp (List.mem_map.mpr ⟨(p,c),hp,rfl⟩)
  have hb : p∈blocked := List.mem_flatMap.mpr ⟨p,hkey,by simp [withBoundary]⟩
  have ht := no_collision_all_sizes s hs p hb
  have hwall : packedTapeChar s p='#' := by
    by_cases h : packedTapeChar s p='#'
    · exact h
    · exact False.elim (ht ((packed_tape_support s p hs).mp h))
  simp [packedChar,hwall,fixed_char_mem p c hp]

end Bobbies
