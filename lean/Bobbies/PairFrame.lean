import Bobbies.BoundaryPlan
namespace Bobbies

-- Reorder passive records only. The live active index stays zero, so the
-- same finite local chart can be selected at any location in the original
-- serial order, including with the rest of the tape interleaved.
def restSwap (s : State) (j : Nat) : State := {s with pos:=s.pos.swapIfInBounds 1 j}

theorem restSwap_lookup_zero (s : State) (j : Nat) (hj : j<s.pos.size) (h : 0<j) :
  (restSwap s j).pos.getD 0 none=s.pos.getD 0 none := by
  have h1:1<s.pos.size := by omega
  have h0:0<s.pos.size := by omega
  simp [restSwap,Array.swapIfInBounds,h1,hj,Array.getD,h0,show 0≠j by omega]

theorem restSwap_perm (s : State) (j : Nat) (hj : j<s.pos.size) (h : 0<j) :
  (restSwap s j).pos.Perm s.pos := by
  have h1:1<s.pos.size := by omega
  simp [restSwap,Array.swapIfInBounds,h1,hj,Array.swap_perm]

theorem restSwap_contains (s : State) (j : Nat) (hj : j<s.pos.size) (h : 0<j) (p : Nat) :
  (restSwap s j).pos.contains (some p)=s.pos.contains (some p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem,Array.mem_def]
  exact (restSwap_perm s j hj h).mem_iff

theorem restSwap_write (s : State) (j : Nat) (hj : j<s.pos.size) (h : 0<j) (v : Option Nat) :
  (restSwap s j).pos.set! 0 v=(restSwap {s with pos:=s.pos.set! 0 v} j).pos := by
  have h1 : 1<s.pos.size := by omega
  have h0 : 0<s.pos.size := by omega
  have h1' : 1<(s.pos.set! 0 v).size := by simpa [Array.set!] using h1
  have hj' : j<(s.pos.set! 0 v).size := by simpa [Array.set!] using hj
  simp only [restSwap,Array.swapIfInBounds,h1,hj,h1',hj',if_true]
  apply Array.ext
  · simp [Array.set!]
  · intro k hk hl
    have he : ((s.pos.swap 1 j h1 hj).set! 0 v)[k]?=((s.pos.set! 0 v).swap 1 j h1' hj')[k]? := by
      simp only [Array.set!,Array.getElem?_setIfInBounds,Array.getElem?_swap h1 hj,
        Array.getElem?_swap (by simpa using h1 : 1<(s.pos.setIfInBounds 0 v).size)
          (by simpa using hj : j<(s.pos.setIfInBounds 0 v).size),Array.size_swap,Array.size_setIfInBounds]
      split <;> simp_all <;> try omega
      all_goals split <;> simp_all <;> try omega
      all_goals split <;> simp_all [Array.getElem_setIfInBounds_ne] <;> try omega
      all_goals symm; apply Array.getElem_setIfInBounds_ne hj; omega
    exact Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans (he.trans (Array.getElem?_eq_getElem hl)))

theorem restSwap_micro (b : Board) (s : State) (j : Nat) (d : Dir) (hj : j<s.pos.size) (h : 0<j) :
  micro b (restSwap s j) 0 d=(micro b s 0 d).map (fun (t,e)=>(restSwap t j,e)) := by
  have ht : ∀ p,b.tile (restSwap s j) p=b.tile s p := fun _=>rfl
  unfold micro
  simp only [restSwap_lookup_zero _ _ hj h,ht]
  cases hp : s.pos.getD 0 none with
  | none=>rfl
  | some p =>
    cases hq:b.neighbor p d with
    | none=>simp [hq]
    | some q=>
      simp only [Option.bind_eq_bind,Option.some_bind,hq,restSwap_contains s j hj h q]
      split
      · rfl
      · split
        · have hh:=restSwap_write s j hj h none
          simp [Option.map,restSwap] at hh ⊢
          exact hh
        · have hh:=restSwap_write s j hj h (some q)
          simp [Option.map,restSwap] at hh ⊢
          exact hh

theorem restSwap_phase (b : Board) (s : State) (j k : Nat) (d : Dir) (seen : List Mark) (hj : j<s.pos.size) (h : 0<j) :
  phase b 0 k seen (restSwap s j) d=(phase b 0 k seen s d).map (fun t=>restSwap t j) := by
  induction k generalizing s d seen with
  | zero=>rfl
  | succ k ih=>
    have hm : mark (restSwap s j) 0 d=mark s 0 d := by unfold mark; rw [restSwap_lookup_zero _ _ hj h]; rfl
    simp only [phase,hm]
    split
    · rfl
    · rw [restSwap_micro _ _ _ _ hj h]
      cases he:micro b s 0 d with
      | none=>rfl
      | some pair=>
        obtain ⟨t,op⟩:=pair
        cases op with
        | none=>rfl
        | some e=>
          have hsize:=micro_size he
          have hj':j<t.pos.size := by omega
          change (if lost b (restSwap t j) then some (restSwap t j) else phase b 0 k (mark s 0 d::seen) (restSwap t j) e)=
            (if lost b t then some t else phase b 0 k (mark s 0 d::seen) t e).map (fun t=>restSwap t j)
          have hl : living (restSwap t j)=living t := by unfold living; exact ((restSwap_perm t j hj' h).filter _).length_eq
          rw [show lost b (restSwap t j)=lost b t by simp [lost,hl]]
          split
          · rfl
          · exact ih _ _ _ hj'

theorem restSwap_size (s : State) (j : Nat) : (restSwap s j).pos.size=s.pos.size := by simp [restSwap]

theorem restSwap_involution (s : State) (j : Nat) (hj : j<s.pos.size) (h : 0<j) :
    restSwap (restSwap s j) j=s := by
  have h1:1<s.pos.size := by omega
  cases s with
  | mk ps r t=>simp [restSwap,Array.swapIfInBounds,h1,hj] at *

-- A successful two-record focused phase transfers unchanged through the
-- actual index ordering, not through a second game implementation.
theorem focus_pair_transfer (b : Board) (st out : State) (i j k : Nat) (d : Dir)
    (hi:i<st.pos.size) (hj:j<st.pos.size) (hj0:0<j)
    (h : phase b 0 k [] (restSwap (focusSwap st i) j) d=some out) :
    ∃ t, phase b i k [] st d=some t ∧ restSwap (focusSwap t i) j=out := by
  have hR:=restSwap_phase b (focusSwap st i) j k d [] (by rwa [focus_size]) hj0
  rw [h] at hR
  cases he : phase b 0 k [] (focusSwap st i) d with
  | none=>simp [he] at hR
  | some u=>
    have hu : out=restSwap u j := Option.some.inj (by simpa [he] using hR)
    have hF:=focus_phase b (focusSwap st i) i k d [] (by rwa [focus_size])
    rw [focus_involution _ _ hi,he] at hF
    refine ⟨focusSwap u i,by simpa using hF,?_⟩
    have hsize:=phase_size he
    have hi' : i<u.pos.size := by rw [hsize,focus_size]; exact hi
    rw [focus_involution _ _ hi',hu]


theorem actual_window_pair_phase (s : Nat) (hs : 4≤s) (i j bound k : Nat) (st l u : State)
    (extra : Array (Option Nat)) (d : Dir)
    (hi:i<st.pos.size) (hj:j<st.pos.size) (hj0:0<j)
    (hlocal : 0<l.pos.size) (hl:lost windowBoard l=false)
    (hout:∀ q,some q∈extra→bound≤q%(tapeBoard s).width)
    (hcheck : windowBoundAudit 0 bound k [] l d=true)
    (hstep : phase windowBoard 0 k [] l d=some u)
    (hstate : restSwap (focusSwap st i) j = augment (relabel (widen windowBoard.width (tapeBoard s).width) l) extra) :
    ∃ t, phase (tapeBoard s) i k [] st d=some t ∧
      restSwap (focusSwap t i) j=augment (relabel (widen windowBoard.width (tapeBoard s).width) u) extra := by
  have h:=actual_window_extra_phase s hs 0 bound k extra [] l d hlocal hl hout hcheck
  rw [hstep] at h
  have h' : phase (tapeBoard s) 0 k [] (restSwap (focusSwap st i) j) d=
      some (augment (relabel (widen windowBoard.width (tapeBoard s).width) u) extra) := by
    rw [hstate]
    exact h
  exact focus_pair_transfer _ st _ i j k d hi hj hj0 h'


theorem restSwap_lookup_one (st : State) (j : Nat) (hj:j<st.pos.size) (hj0:0<j) :
  (restSwap st j).pos.getD 1 none=st.pos.getD j none := by
  have h1:1<st.pos.size := by omega
  simp [restSwap,Array.swapIfInBounds,h1,hj,Array.getD]

theorem focus_lookup_other (st : State) (i j : Nat) (hi:i<st.pos.size)
    (hj:j<st.pos.size) (hji:j≠i) (hj0:j≠0) :
    (focusSwap st i).pos.getD j none=st.pos.getD j none := by
  have h0:0<st.pos.size := by omega
  simp [focusSwap,Array.swapIfInBounds,h0,hi,Array.getD,hj,hji,hj0,Ne.symm hji,Ne.symm hj0]

theorem pair_focus_first (st : State) (i j : Nat) (hi:i<st.pos.size) (hj:j<st.pos.size) (hj0:0<j) :
    (restSwap (focusSwap st i) j).pos.getD 0 none=st.pos.getD i none := by
  rw [restSwap_lookup_zero _ _ (by rwa [focus_size]) hj0]
  have h:=focus_lookup (focusSwap st i) i (by rwa [focus_size])
  rw [focus_involution _ _ hi] at h
  exact h.symm

theorem pair_focus_second (st : State) (i j : Nat) (hi:i<st.pos.size) (hj:j<st.pos.size) (hne:i≠j) :
    let j' := if j=0 then i else j
    (restSwap (focusSwap st i) j').pos.getD 1 none=st.pos.getD j none := by
  dsimp
  by_cases hz:j=0
  · subst j
    simp only [if_true]
    rw [restSwap_lookup_one _ _ (by rwa [focus_size]) (by omega),focus_lookup _ _ hi]
  · rw [if_neg hz,restSwap_lookup_one _ _ (by rwa [focus_size]) (by omega)]
    exact focus_lookup_other st i j hi hj (Ne.symm hne) hz


def pairFocus (st : State) (i j : Nat) := restSwap (focusSwap st i) (if j=0 then i else j)
def pairExtra (st : State) (i j : Nat) := ((pairFocus st i j).pos.toList.drop 2).toArray

theorem pair_focus_state (st l : State) (i j : Nat)
    (hi:i<st.pos.size) (hj:j<st.pos.size) (hne:i≠j)
    (hl:l.pos.size=2) (h0:st.pos.getD i none=l.pos.getD 0 none)
    (h1:st.pos.getD j none=l.pos.getD 1 none) (hr:st.red=l.red) (ht:st.turn=l.turn) :
    pairFocus st i j=augment l (pairExtra st i j) := by
  let u:=pairFocus st i j
  have hu : u.pos.size=st.pos.size := by simp [u,pairFocus,restSwap_size,focus_size]
  have hsz : 2≤st.pos.size := by omega
  have hj' : (if j=0 then i else j)<st.pos.size := by split <;> assumption
  have hj0 : 0<(if j=0 then i else j) := by split <;> omega
  have hu0 : u.pos.getD 0 none=l.pos.getD 0 none := (pair_focus_first st i _ hi hj' hj0).trans h0
  have hu1 : u.pos.getD 1 none=l.pos.getD 1 none := (pair_focus_second st i j hi hj hne).trans h1
  refine state_ext ?_ (by exact hr) (by exact ht)
  change u.pos=l.pos++pairExtra st i j
  apply Array.toList_inj.mp
  simp only [Array.toList_append,pairExtra,Array.toList_toArray]
  change u.pos.toList=l.pos.toList++u.pos.toList.drop 2
  have hTake : u.pos.toList.take 2=l.pos.toList := by
    apply List.ext_get
    · simp [List.length_take,Array.length_toList,hu,hsz,hl]; omega
    · intro n hn hn' 
      have hn2:n<2:=by simpa [hl] using hn'
      have hh:n=0∨n=1:=by omega
      rcases hh with rfl|rfl
      · simp [Array.getD,show 0<u.pos.size by omega,show 0<l.pos.size by omega] at hu0 ⊢
        exact hu0
      · simp [Array.getD,show 1<u.pos.size by omega,show 1<l.pos.size by omega] at hu1 ⊢
        exact hu1
  rw [←hTake,List.take_append_drop]


def swapIndex (a b k : Nat) := if k=a then b else if k=b then a else k

theorem swapIndex_inj (a b x y : Nat) (h:swapIndex a b x=swapIndex a b y) : x=y := by
  by_cases hx:x=a <;> by_cases hx':x=b <;> by_cases hy:y=a <;> by_cases hy':y=b <;> simp_all [swapIndex] <;> omega

theorem swap_lookup (ps : Array (Option Nat)) (a b k : Nat) (ha:a<ps.size) (hb:b<ps.size) :
  (ps.swapIfInBounds a b).getD k none=ps.getD (swapIndex a b k) none := by
  simp only [arrayD_as_q,Array.swapIfInBounds,ha,hb,if_true,Array.getElem?_swap ha hb,swapIndex]
  by_cases hka:k=a <;> by_cases hkb:k=b <;> simp_all [Array.getElem?_eq_getElem ha,Array.getElem?_eq_getElem hb,Array.getElem?_swap,eq_comm]
  all_goals rw [Array.getElem?_eq_getElem (by omega : k<ps.size)]; rfl

def pairIndex (i j k : Nat) :=
  swapIndex 0 i (swapIndex 1 (if j=0 then i else j) k)

theorem pairIndex_inj (i j a b : Nat) (h:pairIndex i j a=pairIndex i j b) : a=b := by
  unfold pairIndex at h
  exact swapIndex_inj _ _ _ _ (swapIndex_inj _ _ _ _ h)

theorem pairIndex_zero (i j : Nat) (hne:i≠j) : pairIndex i j 0=i := by unfold pairIndex swapIndex; split <;> split <;> simp_all <;> omega

theorem pairIndex_one (i j : Nat) (hne:i≠j) : pairIndex i j 1=j := by unfold pairIndex swapIndex; split <;> split <;> simp_all <;> omega

theorem pairFocus_lookup (st : State) (i j k : Nat) (hi:i<st.pos.size) (hj:j<st.pos.size) (hne:i≠j) :
    (pairFocus st i j).pos.getD k none=st.pos.getD (pairIndex i j k) none := by
  have hj' : (if j=0 then i else j)<(focusSwap st i).pos.size := by rw [focus_size]; split <;> assumption
  have h1:1<(focusSwap st i).pos.size := by rw [focus_size]; omega
  have h0:0<st.pos.size := by omega
  change ((focusSwap st i).pos.swapIfInBounds 1 (if j=0 then i else j)).getD k none=_
  rw [swap_lookup _ _ _ _ h1 hj']
  change (st.pos.swapIfInBounds 0 i).getD _ none=_
  rw [swap_lookup _ _ _ _ h0 hi]
  rfl

theorem pair_extra_origin (st : State) (i j q : Nat) (hi:i<st.pos.size) (hj:j<st.pos.size) (hne:i≠j)
    (hm:some q∈pairExtra st i j) :
    ∃ k, k≠i ∧ k≠j ∧ st.pos.getD k none=some q := by
  rw [pairExtra,Array.mem_def,List.toList_toArray,List.mem_iff_getElem?] at hm
  obtain ⟨k,hk⟩:=hm
  rw [List.getElem?_drop,Array.getElem?_toList] at hk
  have hget : (pairFocus st i j).pos.getD (2+k) none=some q := by simp [arrayD_as_q,hk]
  rw [pairFocus_lookup st i j _ hi hj hne] at hget
  refine ⟨pairIndex i j (2+k),?_,?_,hget⟩
  · intro h
    have he:=pairIndex_inj i j (2+k) 0 (h.trans (pairIndex_zero i j hne).symm)
    omega
  · intro h
    have he:=pairIndex_inj i j (2+k) 1 (h.trans (pairIndex_one i j hne).symm)
    omega

theorem actual_local_pair_at_indices (s : Nat) (hs : 4≤s) (i j bound k : Nat) (st l u : State)
    (d : Dir) (hi:i<st.pos.size) (hj:j<st.pos.size) (hne:i≠j)
    (hl:l.pos.size=2) (hL:lost windowBoard l=false)
    (h0:st.pos.getD i none=((relabel (widen windowBoard.width (tapeBoard s).width) l).pos.getD 0 none))
    (h1:st.pos.getD j none=((relabel (widen windowBoard.width (tapeBoard s).width) l).pos.getD 1 none))
    (hr:st.red=l.red) (ht:st.turn=l.turn)
    (hout:∀ a q,a≠i→a≠j→st.pos.getD a none=some q→bound≤q%(tapeBoard s).width)
    (hcheck : windowBoundAudit 0 bound k [] l d=true)
    (hstep : phase windowBoard 0 k [] l d=some u) :
    ∃ t, phase (tapeBoard s) i k [] st d=some t ∧
      pairFocus t i j=augment (relabel (widen windowBoard.width (tapeBoard s).width) u) (pairExtra st i j) := by
  let j':=if j=0 then i else j
  have hj':j'<st.pos.size := by unfold j'; split <;> assumption
  have hj0:0<j' := by unfold j'; split <;> omega
  have hS:=pair_focus_state st (relabel (widen windowBoard.width (tapeBoard s).width) l) i j hi hj hne
    (by simpa [relabel] using hl) h0 h1 hr ht
  have hE : ∀ q,some q∈pairExtra st i j→bound≤q%(tapeBoard s).width := by
    intro q hq
    obtain ⟨a,ha,hb,hq'⟩:=pair_extra_origin st i j q hi hj hne hq
    exact hout a q ha hb hq'
  exact actual_window_pair_phase s hs i j' bound k st l u (pairExtra st i j) d hi hj' hj0
    (by omega) hL hE hcheck hstep hS
end Bobbies
