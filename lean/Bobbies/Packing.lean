import Bobbies.Controller
import Bobbies.LocalTape
import Bobbies.Cost

namespace Bobbies

abbrev Point := Int × Nat

-- Non-wall cells of the exact tape before packaging. s is the number
-- of slots including the sentinel. Only the first fixed-width window
-- and the two return conveyors add cells to the horizontal slot row.
def tapeOpen (s : Nat) (x : Int) (y : Nat) : Prop :=
  let k : Int := 2*(s:Int)
  (y=0 ∧ 0≤x ∧ x≤k) ∨
  (y=1 ∧ (x=0 ∨ x=k ∨ 1≤x ∧ x≤4)) ∨
  (y=2 ∧ (x=0 ∨ x=k ∨ x=k+1 ∨ 1≤x ∧ x≤4)) ∨
  (y=3 ∧ 0≤x ∧ x≤k+2) ∨
  (y=4 ∧ (x=1 ∨ x=2 ∨ x=k+1 ∨ x=k+2)) ∨
  (y=5 ∧ (x=2 ∨ x=k+1 ∨ x=k+2)) ∨
  (y=6 ∧ 2≤x ∧ x≤k+2)

instance tapeOpenDec (s x y) : Decidable (tapeOpen s x y) := by unfold tapeOpen; infer_instance

-- Compact arrangement A: rightmost tape column is fixed at x=24.
def packedTape (s : Nat) (p : Point) : Prop :=
  tapeOpen s (p.1-(22-2*(s:Int))) p.2
instance packedTapeDec (s p) : Decidable (packedTape s p) := by unfold packedTape; infer_instance

-- Far from the left comparison window the tape projection is
-- independent of the number of slots.
def stableTail (p : Point) : Prop :=
  (p.2=0 ∧ p.1≤22) ∨
  (p.2=1 ∧ p.1=22) ∨
  (p.2=2 ∧ (p.1=22 ∨ p.1=23)) ∨
  (p.2=3 ∧ p.1≤24) ∨
  ((p.2=4∨p.2=5) ∧ (p.1=23 ∨ p.1=24)) ∨
  (p.2=6 ∧ p.1≤24)

theorem stable_projection (s : Nat) (p : Point) (hs : 18≤s) (hp : -1≤p.1) :
    packedTape s p ↔ stableTail p := by
  unfold packedTape tapeOpen stableTail
  dsimp only
  omega

def occupied (xs : List String) (ox : Int) (oy : Nat) : List Point :=
  xs.zipIdx.flatMap (fun (row,y) =>
    (row.toList.zipIdx.filter (fun (c,_) => c != '#')).map (fun (_,x) => (ox+x,oy+y)))

def fixedRooms : List (List Point) :=
  [occupied controller5.rows 7 0, occupied ordinaryGuard 0 13,
    occupied sentinelGuard 0 7, occupied [">>v","^Xv","^@v",">^v","^o<","^X^"] 0 19]

-- Add the one-cell boundary of each fixed room. Negative y is omitted
-- because the tape stays at nonnegative y.
def withBoundary (p : Point) : List Point :=
  [p,(p.1-1,p.2),(p.1+1,p.2),(p.1,p.2+1)] ++
  if p.2>0 then [(p.1,p.2-1)] else []

def blocked : List Point := fixedRooms.flatten.flatMap withBoundary

def separates (s : Nat) : Bool :=
  blocked.all (fun p => !(decide (packedTape s p)))

theorem finite_separation : (List.range 19).all (fun s =>
    if 4≤s then separates s else true) = true := by native_decide

theorem blocked_nonnegative : blocked.all (fun p => decide (-1≤p.1)) = true := by native_decide

theorem no_collision_all_sizes (s : Nat) (hs : 4≤s) (p : Point) (hp : p ∈ blocked) :
    ¬packedTape s p := by
  by_cases h : s≤18
  · have h0 := List.all_eq_true.mp finite_separation s (List.mem_range.mpr (by omega))
    simp only [if_pos hs,separates] at h0
    have h1 := List.all_eq_true.mp h0 p hp
    exact fun h => by simp [h] at h1
  · have h0 := List.all_eq_true.mp finite_separation 18 (by decide)
    simp only [if_pos (by decide : 4≤18),separates] at h0
    have h1 := List.all_eq_true.mp h0 p hp
    have h2 : -1≤p.1 := of_decide_eq_true (List.all_eq_true.mp blocked_nonnegative p hp)
    intro ht
    have ht18 := (stable_projection 18 p (by decide) h2).mpr ((stable_projection s p (by omega) h2).mp ht)
    simp [ht18] at h1

def disjointRooms (a b : List Point) : Bool :=
  a.all (fun p => b.all (fun q => !(decide (q ∈ withBoundary p))))

def fixedIsolation : Bool :=
  (fixedRooms.zipIdx).all (fun (a,i) =>
    (fixedRooms.zipIdx).all (fun (b,j) => if i=j then true else disjointRooms a b))

theorem all_fixed_rooms_isolated : fixedIsolation = true := by native_decide
theorem all_fixed_rooms_in_bounds :
    fixedRooms.flatten.all (fun p => decide (0≤p.1 ∧ p.1<81 ∧ p.2<25)) = true := by native_decide

-- The left extension is max(0,2(n+1)+2-24); the 90 fixed
-- control stops never move relative to the tape's right end.
def boardHeight (n : Nat) : Nat := 81 + (2*(n+1)+2-24)
theorem board_area_exact (n : Nat) : 25*boardHeight n = area n := by
  simp only [boardHeight,area,Nat.max_def]
  split <;> omega

end Bobbies
