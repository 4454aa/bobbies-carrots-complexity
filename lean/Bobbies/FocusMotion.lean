import Bobbies.WrapGeometry
import Bobbies.IndexFrame

namespace Bobbies

theorem focus_size (st : State) (i : Nat) : (focusSwap st i).pos.size=st.pos.size := by
  simp [focusSwap]

theorem focus_involution (st : State) (i : Nat) (hi : i<st.pos.size) :
    focusSwap (focusSwap st i) i=st := by
  have h0 : 0<st.pos.size := by omega
  cases st with
  | mk ps r t =>
    simp [focusSwap,Array.swapIfInBounds,h0,hi] at *

theorem state_ext {a b : State} (hp : a.pos=b.pos) (hr : a.red=b.red) (ht : a.turn=b.turn) : a=b := by
  cases a; cases b; simp_all

theorem horizontal_at_index (s : Nat) (hs : 4≤s) (st : State) (i x : Nat)
    (d : Dir) (hd : d=.left ∨ d=.right) (hi : i<st.pos.size)
    (hx : 1≤x ∧ x≤2*s+1) (hturn : st.turn=0)
    (hp : st.pos.getD i none=some (dataCell s x 3))
    (he : interiorExterior s st.pos)
    (hend : some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3)∉st.pos) :
    phase (tapeBoard s) i ((tapeBoard s).grid.size*8+1) [] st d =
      some {st with pos:=st.pos.set! i (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))} := by
  let u:=focusSwap st i
  have hui : i<u.pos.size := by rw [focus_size]; exact hi
  have hu0 : 0<u.pos.size := by omega
  have hui' : focusSwap u i=st := focus_involution st i hi
  have hfirst : u.pos.getD 0 none=some (dataCell s x 3) := by
    rw [←focus_lookup u i hui,hui']; exact hp
  let extra := u.pos.toList.tail.toArray
  have hpos : u.pos = #[some (dataCell s x 3)] ++ extra := by
    apply Array.toList_inj.mp
    cases hlist : u.pos.toList with
    | nil =>
      have hzero:=congrArg List.length hlist
      have hz : u.pos.size=0 := by simpa only [Array.length_toList,List.length_nil] using hzero
      omega
    | cons a l =>
      have ha : a=some (dataCell s x 3) := by
        have hget : u.pos[0]? = some (some (dataCell s x 3)) := getD_some hfirst
        rw [←Array.getElem?_toList,hlist] at hget
        exact Option.some.inj hget
      simp [extra,hlist,ha]
  have hstate : u=augment (oneData s x 3 st.red) extra := by
    have hr : u.red=st.red := rfl
    have htu : u.turn=0 := hturn
    exact state_ext hpos hr htu
  have he' : interiorExterior s extra := by
    intro p h
    have hm : some p∈u.pos := by rw [hpos]; exact Array.mem_append.mpr (Or.inr h)
    have hperm:=focus_perm st i hi
    exact he p (by
      rw [Array.mem_def] at hm ⊢
      exact hperm.mem_iff.mp hm)
  have hend' : some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3)∉extra := by
    intro hm
    have hm' : some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3)∈u.pos := by
      rw [hpos]; exact Array.mem_append.mpr (Or.inr hm)
    have hperm:=focus_perm st i hi
    apply hend
    rw [Array.mem_def] at hm' ⊢
    exact hperm.mem_iff.mp hm'
  have hphase : phase (tapeBoard s) 0 ((tapeBoard s).grid.size*8+1) [] u d =
      some {u with pos:=u.pos.set! 0 (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))} := by
    rw [hstate]
    rcases hd with rfl|rfl
    · have h:=actual_horizontal_left s x hs hx st.red extra he' (by simpa using hend')
      simp only [if_pos rfl,augment,oneData,Array.set!,Array.setIfInBounds_append] at h ⊢
      exact h
    · have h:=actual_horizontal_right s x hs hx st.red extra he' (by simpa using hend')
      simp only [if_neg (by decide : Dir.right≠Dir.left),augment,oneData,Array.set!,Array.setIfInBounds_append] at h ⊢
      exact h
  have hswap:=focus_phase (tapeBoard s) u i ((tapeBoard s).grid.size*8+1) d [] hui
  rw [hui',hphase] at hswap
  have hwrite := focus_write u i hui (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))
  rw [hui'] at hwrite
  have hstate' : focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))} i =
      {st with pos:=st.pos.set! i (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))} := by
    exact state_ext hwrite.symm rfl rfl
  change _ = some (focusSwap {u with pos:=u.pos.set! 0 (some (dataCell s (if d=.left then physicalLeft s x else physicalRight s x) 3))} i) at hswap
  rw [hstate'] at hswap
  exact hswap

def shiftCol (s : Nat) (d : Dir) (x : Nat) :=
  if d=.left then physicalLeft s x else physicalRight s x

theorem shift_range (s x : Nat) (hs : 1≤s) (hx : 1≤x∧x≤2*s+1) (d : Dir) :
    1≤shiftCol s d x ∧ shiftCol s d x≤2*s+1 := by
  unfold shiftCol physicalLeft physicalRight
  split <;> split <;> omega

theorem ringColumn_lt (s x : Nat) (hs : 1≤s) (hx : 1≤x∧x≤2*s+1) :
    ringColumn s x<2*s := by unfold ringColumn; split <;> omega

theorem shift_parity (s x : Nat) (hs : 1≤s) (hx : 1≤x∧x≤2*s+1)
    (d : Dir) (hd : d=.left∨d=.right) :
    ringColumn s (shiftCol s d x)%2 ≠ ringColumn s x%2 := by
  have hlt:=ringColumn_lt s x hs hx
  rcases hd with rfl|rfl
  · change ringColumn s (physicalLeft s x)%2 ≠ ringColumn s x%2
    rw [ring_left_quotient s x hs hx]
    split <;> omega
  · change ringColumn s (physicalRight s x)%2 ≠ ringColumn s x%2
    rw [ring_right_quotient s x hs hx]
    by_cases he : ringColumn s x+1<2*s
    · rw [Nat.mod_eq_of_lt he]; omega
    · have he' : ringColumn s x+1=2*s := by omega
      rw [he',Nat.mod_self]
      omega

theorem shift_proj_inj (s x y : Nat) (hs : 1≤s)
    (hx : 1≤x∧x≤2*s+1) (hy : 1≤y∧y≤2*s+1) (d : Dir) (hd : d=.left∨d=.right)
    (he : ringColumn s (shiftCol s d x)=ringColumn s (shiftCol s d y)) :
    ringColumn s x=ringColumn s y := by
  have hx':=ringColumn_lt s x hs hx
  have hy':=ringColumn_lt s y hs hy
  rcases hd with rfl|rfl
  · change ringColumn s (physicalLeft s x)=ringColumn s (physicalLeft s y) at he
    rw [ring_left_quotient s x hs hx,ring_left_quotient s y hs hy] at he
    split at he <;> split at he <;> omega
  · change ringColumn s (physicalRight s x)=ringColumn s (physicalRight s y) at he
    rw [ring_right_quotient s x hs hx,ring_right_quotient s y hs hy] at he
    by_cases hx0 : ringColumn s x+1<2*s
    · rw [Nat.mod_eq_of_lt hx0] at he
      by_cases hy0 : ringColumn s y+1<2*s
      · rw [Nat.mod_eq_of_lt hy0] at he; omega
      · have hy1 : ringColumn s y+1=2*s := by omega
        rw [hy1,Nat.mod_self] at he; omega
    · have hx1 : ringColumn s x+1=2*s := by omega
      rw [hx1,Nat.mod_self] at he
      by_cases hy0 : ringColumn s y+1<2*s
      · rw [Nat.mod_eq_of_lt hy0] at he; omega
      · omega

def tapeState (s : Nat) (xs : List Nat) (bit : Bool) : State :=
  ⟨(xs.map (fun x => some (dataCell s x 3))).toArray,bit,0⟩

theorem tapeState_exterior (s : Nat) (xs : List Nat) (bit : Bool)
    (h : ∀ x∈xs,1≤x∧x≤2*s+1) : interiorExterior s (tapeState s xs bit).pos := by
  intro q hq
  simp only [tapeState,Array.mem_toArray,List.mem_map,Option.some.injEq] at hq
  obtain ⟨x,hx,rfl⟩:=hq
  have hx':=h x hx
  have hw : x<dataWidth s := by unfold dataWidth; omega
  rw [data_cell_col _ _ _ hw,data_cell_row _ _ _ hw]
  exact ⟨rfl,hx'⟩

theorem tapeState_living (s : Nat) (xs : List Nat) (bit : Bool) :
    living (tapeState s xs bit)=xs.length := by
  simp [living,tapeState,←List.countP_eq_length_filter,List.countP_map]

theorem tapeState_lookup (s : Nat) (done : List Nat) (x : Nat) (xs : List Nat) (bit : Bool) :
    (tapeState s (done++x::xs) bit).pos.getD done.length none=some (dataCell s x 3) := by
  simp [tapeState,Array.getD,List.getElem?_append_right]

theorem tapeState_set (s : Nat) (done : List Nat) (x y : Nat) (xs : List Nat) (bit : Bool) :
    {tapeState s (done++x::xs) bit with pos:=(tapeState s (done++x::xs) bit).pos.set! done.length (some (dataCell s y 3))} =
      tapeState s (done++y::xs) bit := by
  simp [tapeState,Array.set!,←Array.toList_inj,List.map_append,List.set_append_right]

-- At a mixed checkpoint of the serial scan, every already processed
-- record has flipped the common parity and the remaining records have
-- not. Distinct original ring positions prohibit collision with moved
-- records; parity prohibits collision with all unprocessed records.
theorem nodup_cross {a b : List Nat} (h : (a++b).Nodup) {x : Nat} (ha : x∈a) (hb : x∈b) : False := by
  induction a with
  | nil => simp at ha
  | cons y ys ih =>
    simp only [List.cons_append,List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1 (List.mem_append.mpr (Or.inr hb))
    · exact ih h.2 ha

theorem shift_destination_free (s : Nat) (hs : 1≤s) (done : List Nat)
    (x : Nat) (xs : List Nat) (d : Dir) (hd : d=.left∨d=.right)
    (h : ∀ y∈done++x::xs,1≤y∧y≤2*s+1)
    (hn : ((done++x::xs).map (ringColumn s)).Nodup)
    (hp : ∀ y∈done++x::xs,ringColumn s y%2=ringColumn s x%2) :
    shiftCol s d x ∉ done.map (shiftCol s d) ++ x::xs := by
  have hx : 1≤x∧x≤2*s+1 := h x (by simp)
  have hpar := shift_parity s x hs hx d hd
  intro hm
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    have hy' := h y (by simp [hy])
    have hproj : ringColumn s y=ringColumn s x := shift_proj_inj s y x hs hy' hx d hd (congrArg (ringColumn s) he)
    rw [List.map_append,List.map_cons] at hn
    have hmem : ringColumn s x∈done.map (ringColumn s) := List.mem_map.mpr ⟨y,hy,hproj⟩
    have hh : ringColumn s x ∈ ringColumn s x::xs.map (ringColumn s) := by simp
    exact nodup_cross hn hmem hh
  · have hmem : shiftCol s d x ∈ done++x::xs := List.mem_append.mpr (Or.inr hm)
    exact hpar (hp _ hmem)

theorem shift_target_free (s : Nat) (hs : 1≤s) (done : List Nat)
    (x : Nat) (xs : List Nat) (bit : Bool) (d : Dir) (hd : d=.left∨d=.right)
    (h : ∀ y∈done++x::xs,1≤y∧y≤2*s+1)
    (hn : ((done++x::xs).map (ringColumn s)).Nodup)
    (hp : ∀ y∈done++x::xs,ringColumn s y%2=ringColumn s x%2) :
    some (dataCell s (shiftCol s d x) 3) ∉ (tapeState s (done.map (shiftCol s d)++x::xs) bit).pos := by
  intro hm
  simp only [tapeState,Array.mem_toArray,List.mem_map,Option.some.injEq] at hm
  obtain ⟨y,hy,he⟩:=hm
  unfold dataCell at he
  have hxy : y=shiftCol s d x := by omega
  subst y
  exact shift_destination_free s hs done x xs d hd h hn hp hy

theorem actual_rotation_suffix (s : Nat) (hs:4≤s) (done rest : List Nat) (bit : Bool)
    (d : Dir) (hd : d=.left∨d=.right)
    (hrange : ∀ x∈done++rest,1≤x∧x≤2*s+1)
    (hn : ((done++rest).map (ringColumn s)).Nodup)
    (hp : ∀ x∈done++rest,∀ y∈done++rest,ringColumn s x%2=ringColumn s y%2) :
    serial (tapeBoard s) d ((tapeBoard s).grid.size*8+1)
      (List.range' done.length rest.length)
      (tapeState s (done.map (shiftCol s d)++rest) bit) =
    some (tapeState s ((done++rest).map (shiftCol s d)) bit) := by
  induction rest generalizing done with
  | nil => simp [serial]
  | cons x xs ih =>
    let st := tapeState s (done.map (shiftCol s d)++x::xs) bit
    have hi : done.length<st.pos.size := by simp [st,tapeState]
    have hx := hrange x (by simp)
    have hlook : st.pos.getD done.length none=some (dataCell s x 3) := by
      simpa [st] using tapeState_lookup s (done.map (shiftCol s d)) x xs bit
    have he : interiorExterior s st.pos := by
      apply tapeState_exterior
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
        exact shift_range s z (by omega) (hrange z (by simp [hz])) d
      · exact hrange y (List.mem_append.mpr (Or.inr hy))
    have hfree := shift_target_free s (by omega) done x xs bit d hd hrange hn
          (fun y hy => hp y hy x (by simp))
    have hphase := horizontal_at_index s hs st done.length x d hd hi hx rfl hlook he hfree
    have hwrite := tapeState_set s (done.map (shiftCol s d)) x (shiftCol s d x) xs bit
    simp only [List.length_map] at hwrite
    change phase _ _ _ _ _ _ = some {st with pos:=st.pos.set! done.length (some (dataCell s (shiftCol s d x) 3))} at hphase
    rw [show {st with pos:=st.pos.set! done.length (some (dataCell s (shiftCol s d x) 3))} =
          tapeState s ((done++[x]).map (shiftCol s d)++xs) bit by
          simpa [st,List.map_append,List.append_assoc] using hwrite] at hphase
    have hlost : lost (tapeBoard s) st=false := by
      simp [lost,st,tapeState_living,tapeBoard]
    rw [List.length_cons,List.range'_succ,serial]
    change (if lost (tapeBoard s) st then some st else if (st.pos.getD done.length none).isNone then _ else _) = _
    rw [hlost,hlook]
    dsimp only [st] at hphase
    simp only [Bool.false_eq_true,Option.isNone_some,if_false,hphase,Option.bind_some]
    have hsame : (done++[x])++xs=done++x::xs := by simp [List.append_assoc]
    have hrec:=ih (done++[x]) (by simpa only [hsame] using hrange)
      (by simpa only [hsame] using hn) (by simpa only [hsame] using hp)
    simpa [List.length_append,List.append_assoc] using hrec

end Bobbies
