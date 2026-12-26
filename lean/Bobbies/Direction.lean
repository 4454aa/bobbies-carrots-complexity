import Bobbies.Controller
import Bobbies.CursorProtocol
import Bobbies.Fixtures

namespace Bobbies

/-- Read the actual direction labels along an unbranched controller corridor. -/
def corridor (c : ControlCase) : Nat → Nat → List Dir
  | 0,_ => []
  | k+1,p =>
    match (dirs.zip (nextStops c p)).filterMap
      (fun (d,q) => q.map (fun u => (d,u))) with
    | [(d,q)] => d::corridor c k q
    | _ => []

def branch (c : ControlCase) (p : Nat) (d : Dir) : List Dir :=
  match (nextStops c p).getD (dirs.idxOf d) none with
  | none => []
  | some q => d::corridor c 100 q

def letters (s : String) : List Dir := s.toList.map Dir.read

def initWord := letters "LRRRRRLDRRL"
def carryR := letters "RRLRLLRULURLDDRRLDRRL"
def carryD := letters "DDLRLLLLLDRRL"
def scanR := letters "RRLRUD"
def scanD := letters "DDLR"
def cmpD := letters "DDLLLLLRLDRRL"
def cmpR := letters "RRLLLLLLLDRRL"
def chooseD := letters "DDLRRRRRLDRRL"
def chooseR := letters "RRLRRULURLDDRRUD"
def skipD := letters "DDLRLDRRL"
def skipR := letters "RRLLLLRULURLDDRRLDRRL"

def directionWords (c : ControlCase) (init carry scan cmp endChoice skip : Nat) :=
  [corridor c 100 init,branch c carry .right, branch c carry .down,
   branch c scan .right,branch c scan .down,branch c cmp .down,branch c cmp .right,
   branch c endChoice .down,branch c endChoice .right,branch c skip .down,branch c skip .right]

-- Each corridor checked against all six actual general controller charts.
theorem actual_direction_words :
    let ws := [initWord,carryR,carryD,scanR,scanD,cmpD,cmpR,chooseD,chooseR,skipD,skipR]
    directionWords controller1 1426 853 1021 956 971 834 = ws ∧
    directionWords controller2 1426 853 1021 956 971 834 = ws ∧
    directionWords controller3 1426 853 1021 956 971 834 = ws ∧
    directionWords controller4 1316 981 996 1006 799 812 = ws ∧
    directionWords controller5 1316 981 996 1006 799 812 = ws ∧
    directionWords controller6 1426 853 1021 956 971 834 = ws := by native_decide

def times (w : List Dir) : Nat → List Dir
  | 0 => []
  | k+1 => w ++ times w k

theorem times_length (w : List Dir) (k : Nat) :
    (times w k).length = k*w.length := by
  induction k with
  | zero => simp [times]
  | succ k ih => simp [times,ih,Nat.succ_mul,Nat.add_comm]

def initialTrace (n : Nat) := initWord ++ times carryR (n-1) ++ carryD
def terminalTrace (n : Nat) := times (scanR++cmpD) (n-1) ++ scanD

-- The scan actually reads successive neighboring labels; it emits the
-- corresponding direction corridor at each branch.
def scanTrace (x : Nat) : List Nat → List Dir
  | [] => scanD
  | y::ys => if x>y then scanR ++ cmpD ++ scanTrace y ys
               else scanR ++ cmpR

theorem scanTrace_form (x : Nat) (xs : List Nat) :
    scanTrace x xs = times (scanR++cmpD) (descending (x::xs)-1) ++
        (if descending (x::xs)= (x::xs).length then scanD else scanR++cmpR) := by
  induction xs generalizing x with
  | nil => simp [scanTrace,descending,times]
  | cons y ys ih =>
    simp only [scanTrace,descending]
    split
    · rw [ih y]
      have hp : 0 < descending (y::ys) := by
        cases ys <;> simp [descending]
        split <;> omega
      rw [show 1+descending (y::ys)-1 = (descending (y::ys)-1)+1 by omega]
      have h : (1+descending (y::ys) = (x::y::ys).length) ↔
               descending (y::ys) = (y::ys).length := by simp; omega
      rw [show (if 1+descending (y::ys)=(x::y::ys).length then scanD else scanR++cmpR) =
           (if descending (y::ys)=(y::ys).length then scanD else scanR++cmpR) by
             by_cases hh : descending (y::ys) = (y::ys).length
             · rw [if_pos (h.mpr hh),if_pos hh]
             · rw [if_neg (fun H => hh (h.mp H)),if_neg hh]]
      simp [times,List.append_assoc]
    · simp [times]

def ordinaryTrace (a : List Nat) : List Dir :=
  let m:=descending a
  let scan:=match a with | [] => [] | x::xs => scanTrace x xs
  let choose:=if m+1=a.length then chooseD else
    chooseR ++ if a.getD (m+1) 0 > a.getD (m-1) 0 then skipR else skipD
  scan ++ choose ++ times carryR m ++ carryD

theorem word_sizes : initWord.length=11 ∧ carryR.length=21 ∧ carryD.length=13 ∧
    scanR.length=6 ∧ scanD.length=4 ∧ cmpD.length=13 ∧ cmpR.length=13 ∧
    chooseD.length=13 ∧ chooseR.length=16 ∧ skipD.length=9 ∧ skipR.length=21 := by decide

theorem initial_terminal_cost (n : Nat) (_hn : 2≤n) :
    (initialTrace n).length + (terminalTrace n).length = 28+40*(n-1) := by
  obtain ⟨hi,hr,hd,hs,he,hc,_,_,_,_,_⟩ := word_sizes
  simp only [initialTrace,terminalTrace,List.length_append,times_length,hi,hr,hd,hs,he,hc]
  omega

theorem ordinary_trace_cost (a : List Nat) (hne : descending a < a.length) :
    (ordinaryTrace a).length = blockCost a := by
  cases a with
  | nil => simp [descending] at hne
  | cons x xs =>
    have hp : 0 < descending (x::xs) := by
      cases xs <;> simp [descending]
      split <;> omega
    simp only [ordinaryTrace,scanTrace_form,blockCost]
    rw [if_neg (by omega : ¬ descending (x::xs) = (x::xs).length)]
    rw [if_neg (by omega : ¬ descending (x::xs) = (x::xs).length)]
    simp only [List.length_append,times_length]
    obtain ⟨_,hR,hD,hS,_,hcD,hcR,heD,heR,hkD,hkR⟩ := word_sizes
    simp only [hR,hD,hS,hcD,hcR]
    split <;> simp_all only [heD,heR,hkD,hkR,List.length_append]
    · omega
    · split <;> simp_all only [hkD,hkR] <;> omega

/-- Modified guard semantics, expressed on individual input directions.
At every known corridor, valid directions traverse that corridor in order;
any other surviving input is allowed only as an idle (this is deliberately
more permissive than a strict guard). The tape updates at the return to
the scan checkpoint. This is not an assertion of complete geometric
bisimulation for the unrestricted original grid. -/
inductive RawTail : Nat → List Nat → Nat → List Dir → Prop
  | halt : descending a = a.length → (terminalTrace n).Sublist w →
      RawTail n a 0 w
  | step : descending a < a.length → (ordinaryTrace a).Sublist u →
      RawTail n (cursorBlock a) k v → RawTail n a (k+1) (u++v)

theorem raw_tail_sound (h : 2≤n) (hl : a.length=n) (ht : RawTail n a k w) :
    descending (orbit k a) = (orbit k a).length ∧
    pathCost k a + (terminalTrace n).length ≤ w.length := by
  induction ht with
  | halt hs hw =>
    exact ⟨hs,by simpa [pathCost] using hw.length_le⟩
  | @step a u n k v hs hw ht ih =>
    have hh : 2≤a.length := by omega
    have hc := cursorBlock_eq a hh
    have hlen : (cursorBlock a).length=n := by rw [hc,cycle_length,hl]
    obtain ⟨hterm,hcost⟩ := ih h hlen
    rw [hc,cycle_eq _ hh] at hterm
    constructor
    · exact hterm
    · have hp := hw.length_le
      rw [ordinary_trace_cost _ hs] at hp
      simp only [pathCost,List.length_append]
      rw [hc] at hcost
      omega

def RawWin (n : Nat) (w : List Dir) : Prop :=
  ∃ u v k, w=u++v ∧ (initialTrace n).Sublist u ∧
    RawTail n (cursorBlock (startPerm n)) k v

theorem raw_lower (n : Nat) (hn : 3≤n) (w : List Dir) (hw : RawWin n w) :
    optimum n≤w.length := by
  have hs : (startPerm n).length=n := by simp [startPerm]
  have h2 : 2≤(startPerm n).length := by omega
  have hc := cursorBlock_eq (startPerm n) h2
  have hcool := hc.trans (cycle_eq _ h2)
  have hlen : (cursorBlock (startPerm n)).length=n := by rw [hc,cycle_length,hs]
  have hd := pairwise_descending _ (start_sorted n)
  have hinit : (initialTrace n).length + (terminalTrace n).length = blockCost (startPerm n) := by
    rw [initial_terminal_cost n (by omega)]
    simp [blockCost,hd,hs]
  obtain ⟨u,v,j,rfl,hu,hv⟩ := hw
  obtain ⟨hret,hcost⟩ := raw_tail_sound (by omega : 2≤n) hlen hv
  rw [hcool] at hret
  have hp := orbit_perm (startPerm n) h2 (j+1)
  have heq := (sorted_return_iff hp).mp hret
  have hj : fac n≤j+1 := by
    by_cases hnot : fac n≤j+1
    · exact hnot
    · exact False.elim ((external_coollex_cycle n (by omega)).2 (j+1) (by omega) (by omega) heq)
  have hbound := pathCost_mono (startPerm n) hj
  simp only [pathCost] at hbound
  have hulu := hu.length_le
  rw [hc] at hcost
  simp only [optimum,List.length_append]
  omega

def routeTail (n : Nat) : Nat → List Nat → List Dir
  | 0,_ => terminalTrace n
  | k+1,a => ordinaryTrace a ++ routeTail n k (cursorBlock a)

def rawRoute (n : Nat) :=
  initialTrace n ++ routeTail n (fac n-1) (cursorBlock (startPerm n))

theorem route_tail_exact (a : List Nat) (hn : 2≤n) (hl : a.length=n) (k : Nat)
    (he : descending (orbit k a) = (orbit k a).length)
    (hb : ∀ j, j<k → descending (orbit j a) < (orbit j a).length) :
    RawTail n a k (routeTail n k a) ∧
    (routeTail n k a).length = pathCost k a + (terminalTrace n).length := by
  induction k generalizing a with
  | zero => exact ⟨.halt he (List.Sublist.refl _),by simp [routeTail,pathCost]⟩
  | succ k ih =>
    have hu : descending a < a.length := hb 0 (by omega)
    have hh : 2≤a.length := by omega
    have hc := cursorBlock_eq a hh
    have hcool := hc.trans (cycle_eq _ hh)
    have hlen : (cursorBlock a).length=n := by rw [hc,cycle_length,hl]
    have ht : descending (orbit k (cursorBlock a)) = (orbit k (cursorBlock a)).length := by
      rw [hcool]; exact he
    have hbefore (j : Nat) (hj : j<k) :
        descending (orbit j (cursorBlock a)) < (orbit j (cursorBlock a)).length := by
      rw [hcool]; exact hb (j+1) (by omega)
    obtain ⟨hv,hvl⟩ := ih (cursorBlock a) hlen ht hbefore
    constructor
    · exact .step hu (List.Sublist.refl _) hv
    · rw [routeTail,List.length_append,ordinary_trace_cost _ hu,hvl,pathCost,←hc]
      omega

theorem rawRoute_exact (n : Nat) (hn : 3≤n) :
    RawWin n (rawRoute n) ∧ (rawRoute n).length=optimum n := by
  have hs : (startPerm n).length=n := by simp [startPerm]
  have h2 : 2≤(startPerm n).length := by omega
  have hc := cursorBlock_eq (startPerm n) h2
  have hcool := hc.trans (cycle_eq _ h2)
  have hlen : (cursorBlock (startPerm n)).length=n := by rw [hc,cycle_length,hs]
  have hd := pairwise_descending _ (start_sorted n)
  have hinit : (initialTrace n).length + (terminalTrace n).length = blockCost (startPerm n) := by
    rw [initial_terminal_cost n (by omega)]
    simp [blockCost,hd,hs]
  have hf := fac_pos n
  have hcycle := external_coollex_cycle n (by omega)
  let k:=fac n-1
  have hk : fac n=k+1 := by dsimp [k]; omega
  have hret : orbit k (cursorBlock (startPerm n)) = startPerm n := by
    rw [hcool]; rw [hk] at hcycle; exact hcycle.1
  have he : descending (orbit k (cursorBlock (startPerm n))) =
      (orbit k (cursorBlock (startPerm n))).length := by rw [hret]; exact hd
  have hb (j : Nat) (hj : j<k) :
      descending (orbit j (cursorBlock (startPerm n))) <
        (orbit j (cursorBlock (startPerm n))).length := by
    rw [hcool]
    have hp := orbit_perm (startPerm n) h2 (j+1)
    have hne := hcycle.2 (j+1) (by omega) (by omega)
    have hd' := descending_le (orbit (j+1) (startPerm n))
    have hneq : descending (orbit (j+1) (startPerm n)) ≠ (orbit (j+1) (startPerm n)).length :=
      fun h => hne ((sorted_return_iff hp).mp h)
    change descending (orbit (j+1) (startPerm n)) < (orbit (j+1) (startPerm n)).length
    omega
  obtain ⟨hv,hlenv⟩ := route_tail_exact _ (by omega : 2≤n) hlen k he hb
  constructor
  · exact ⟨_,_,k,rfl,List.Sublist.refl _,hv⟩
  · change (initialTrace n ++ routeTail n k (cursorBlock (startPerm n))).length=optimum n
    rw [List.length_append,hlenv,optimum,hk,pathCost,←hc]
    omega

theorem raw_minimum (n : Nat) (hn : 3≤n) :
    (∃ w : List Dir, RawWin n w ∧ w.length=optimum n) ∧
    ∀ w, RawWin n w → optimum n≤w.length :=
  ⟨⟨rawRoute n,rawRoute_exact n hn⟩,raw_lower n hn⟩

theorem raw_direction_area (n : Nat) (hn : 5600≤n) :
    (∃ w, RawWin n w ∧ w.length≤(area n)^(area n+2)) ∧
    ∀ w, RawWin n w → (area n)^(area n/5600)≤w.length := by
  obtain ⟨hl,hu⟩ := normalized_area_growth n hn
  obtain ⟨hwin,heq⟩ := rawRoute_exact n (by omega)
  constructor
  · exact ⟨rawRoute n,hwin,heq ▸ hu⟩
  · intro w hw
    exact Nat.le_trans hl ((raw_minimum n (by omega)).2 w hw)

-- The compact fixture uses the same canonical chart rotated 90 degrees.
def chartRotate : Dir → Dir
  | .up => .left | .down => .right | .left => .down | .right => .up

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem raw_route_fixtures :
    (rawRoute 3).map chartRotate = case3.directions ∧
    (rawRoute 4).map chartRotate = case4.directions ∧
    (rawRoute 5).map chartRotate = case5.directions ∧
    (rawRoute 6).map chartRotate = case6.directions := by native_decide

end Bobbies
