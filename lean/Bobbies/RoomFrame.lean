import Bobbies.FixedProjection

namespace Bobbies

def goalFree (b : Board) : Board := {b with goals:=#[]}

theorem free_lost (b : Board) (s : State) : lost (goalFree b) s=false := by simp [lost,goalFree]

theorem phase_goalfree (b : Board) (s : State) (i k : Nat) (seen : List Mark)
    (d : Dir) (hi : i<s.pos.size) (hl : lost b s=false) :
    phase b i k seen s d=phase (goalFree b) i k seen s d := by
  induction k generalizing s seen d with
  | zero => rfl
  | succ k ih =>
    simp only [phase]
    split
    · rfl
    · have hm : micro (goalFree b) s i d=micro b s i d := rfl
      rw [hm]
      cases he : micro b s i d with
      | none => rfl
      | some p =>
        obtain ⟨t,e⟩:=p
        cases e with
        | none => rfl
        | some e =>
          have hsize := micro_size he
          have hli:=living_micro_continue hi he
          have hlt : lost b t=false := by simpa [lost,hli] using hl
          change (if lost b t then some t else phase b i k (mark s i d::seen) t e) =
            (if lost (goalFree b) t then some t else phase (goalFree b) i k (mark s i d::seen) t e)
          simp only [hlt,free_lost,Bool.false_eq_true,if_false]
          exact ih _ _ _ (by omega) hlt

def fixedExterior (s j : Nat) (extra : Array (Option Nat)) : Prop :=
  ∀ p q, packPoint p∈fixedRoomAt j → (actualPackA s).neighbor p .up=some q ∨
        (actualPackA s).neighbor p .down=some q ∨
        (actualPackA s).neighbor p .left=some q ∨
        (actualPackA s).neighbor p .right=some q → some q∉extra

theorem fixed_exterior_from_owners (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber)
    (extra : Array (Option Nat))
    (hx : ∀ q, some q∈extra→ packedTape s (packPoint q) ∨
      ∃ k, k<fixedNumber ∧ k≠j ∧ packPoint q∈fixedRoomAt k) :
    fixedExterior s j extra := by
  intro p q hp hn hq
  have hb : packPoint q∈withBoundary (packPoint p) := by
    rcases hn with h|h|h|h
    · exact pack_neighbor_boundary s p q .up h
    · exact pack_neighbor_boundary s p q .down h
    · exact pack_neighbor_boundary s p q .left h
    · exact pack_neighbor_boundary s p q .right h
  rcases hx q hq with h|⟨k,hk,hkj,hkR⟩
  · have hB : packPoint q∈blocked := List.mem_flatMap.mpr
      ⟨packPoint p,fixed_room_mem_flatten j hj _ hp,hb⟩
    exact no_collision_all_sizes s hs _ hB h
  · exact fixed_room_boundary j k hj hk (Ne.symm hkj) _ _ hp hkR hb

-- The exterior condition is evaluated in the actual large board. Every
-- probe of its representative fixed board is also a probe of that board,
-- except at a boundary that is a proven wall.
theorem fixed_exterior_representative (s j : Nat) (hj : j<fixedNumber)
    (he : fixedExterior s j extra) : fixedExterior 4 j extra := by
  intro p q hp hn
  have hvalid := (actual_fixed_bounds s p (fixed_room_mem_flatten j hj _ hp)).1
  have haux : ∀ d, (actualPackA 4).neighbor p d=some q →
      (actualPackA s).neighbor p d=some q := by
    intro d h
    rcases fixed_neighbor_compare s p d hvalid with h1|⟨z,hnone,_,_⟩
    · exact h1.1.trans h
    · rw [hnone] at h; contradiction
  apply he p q hp
  rcases hn with h|h|h|h
  · exact Or.inl (haux .up h)
  · exact Or.inr (Or.inl (haux .down h))
  · exact Or.inr (Or.inr (Or.inl (haux .left h)))
  · exact Or.inr (Or.inr (Or.inr (haux .right h)))

theorem region_phase_safe (b : Board) (R : Nat→Prop) (hC : ClosedRegion b R)
    (hb : b.goals=#[]) (extra : Array (Option Nat))
    (he : ∀ p q d, R p → b.neighbor p d=some q → some q∉extra)
    (st : State) (i k : Nat) (seen : List Mark) (d : Dir)
    (hi : i<st.pos.size) (hR : Located R st i) :
    phaseSafe b i extra k seen st d := by
  have hL : ∀ t : State, lost b t=false := by intro t; simp [lost,hb]
  induction k generalizing st seen d with
  | zero => trivial
  | succ k ih =>
    simp only [phaseSafe,hi,true_and]
    split
    · trivial
    · refine ⟨?_,?_⟩
      · intro p q hp hq
        exact he p q d (hR p hp) hq
      · cases hm : micro b st i d with
        | none => trivial
        | some pair =>
          obtain ⟨t,e⟩:=pair
          cases e with
          | none => trivial
          | some e =>
            change lost b t=lost b (augment t extra) ∧
              if lost b t then True else phaseSafe b i extra k (mark st i d::seen) t e
            have hsize:=micro_size hm
            have ht:=micro_located b _ hC hR hm
            simp only [hL,Bool.false_eq_true,if_false,true_and]
            exact ih _ _ _ (by omega) ht

theorem closed_goalfree (b : Board) (R : Nat→Prop) (h : ClosedRegion b R) : ClosedRegion (goalFree b) R := by
  intro st p q d hp hn hw hd
  exact h st p q d hp hn hw hd

theorem goalfree_neighbor (b : Board) (p : Nat) (d : Dir) : (goalFree b).neighbor p d = b.neighbor p d := rfl

theorem fixed_phase_safe (j : Nat) (hj : j<fixedNumber) (extra : Array (Option Nat))
    (he : fixedExterior 4 j extra) (st : State) (i k : Nat) (seen : List Mark)
    (d : Dir) (hi : i<st.pos.size) (hR : Located (fun p=>packPoint p∈fixedRoomAt j) st i) :
    phaseSafe (goalFree (actualPackA 4)) i extra k seen st d := by
  refine region_phase_safe (goalFree (actualPackA 4)) (fun p=>packPoint p∈fixedRoomAt j) (closed_goalfree _ _ (actual_fixed_room_closed 4 (by decide) j hj)) rfl extra ?_ st i k seen d hi hR
  intro p q e hp hq
  rw [goalfree_neighbor] at hq
  apply he p q hp
  cases e
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr hq))

theorem actual_fixed_frame (s : Nat) (hs : 4≤s) (j : Nat) (hj : j<fixedNumber)
    (st : State) (extra : Array (Option Nat)) (i k : Nat) (d : Dir) (seen : List Mark)
    (hi : i<st.pos.size) (hR : Located (fun p=>packPoint p∈fixedRoomAt j) st i)
    (he : fixedExterior s j extra) (hl : lost (actualPackA s) (augment st extra)=false) :
    phase (actualPackA s) i k seen (augment st extra) d =
      (phase (goalFree (actualPackA 4)) i k seen st d).map (fun t=>augment t extra) := by
  have hR' : Located (fun p=>packPoint p∈fixedRooms.flatten) (augment st extra) i := by
    intro p hp
    rw [append_lookup st extra i hi] at hp
    exact fixed_room_mem_flatten j hj _ (hR p hp)
  have hlose : lost (actualPackA 4) (augment st extra)=false := hl
  have hsize : i<(augment st extra).pos.size := by simp [augment]; omega
  rw [actual_fixed_phase_equal s hs _ _ _ _ _ hR',phase_goalfree _ _ _ _ _ _ hsize hlose]
  exact phase_frame _ _ _ _ _ _ _ (fixed_phase_safe j hj extra
    (fixed_exterior_representative s j hj he) st i k seen d hi hR)

end Bobbies
