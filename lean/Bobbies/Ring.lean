import Bobbies.Rules

namespace Bobbies

-- A serial round into disjoint target cells, with other rabbits stationary.
-- The processed positions are kept explicitly rather than applying a
-- simultaneous update by fiat.
def serialMove {α : Type} [DecidableEq α] (f : α→α) :
    List α → List α → List α
  | _, [] => []
  | done,p::ps =>
    let q:=f p
    if q ∈ done ∨ q ∈ ps then p :: serialMove f (p::done) ps
    else q :: serialMove f (q::done) ps

theorem serialMove_correct {α : Type} [DecidableEq α] {f : α→α}
    {xs done : List α}
    (h1 : ∀ x ∈ xs, f x ∉ done)
    (h2 : ∀ x ∈ xs, f x ∉ xs)
    (h3 : (xs.map f).Nodup) :
    serialMove f done xs = xs.map f := by
  induction xs generalizing done with
  | nil => rfl
  | cons p ps ih =>
    change (f p :: ps.map f).Nodup at h3
    have ha := h1 p (by simp)
    have hb : f p ∉ ps := fun h => h2 p (by simp) (by simp [h])
    simp only [serialMove,List.map_cons,ha,hb,or_self,if_false]
    congr 1
    apply ih
    · intro x hx hin
      rcases List.mem_cons.mp hin with he|he
      · have hh := (List.nodup_cons.mp h3).1
        exact hh (List.mem_map.mpr ⟨x,hx,he⟩)
      · exact h1 x (by simp [hx]) he
    · intro x hx hin; exact h2 x (by simp [hx]) (by simp [hin])
    · exact (List.nodup_cons.mp h3).2

abbrev Slot (n : Nat) := Fin (n+1) × Bool

def nextSlot (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val+1<n+1 then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def prevSlot (i : Fin (n+1)) : Fin (n+1) :=
  if i.val=0 then ⟨n,by omega⟩ else ⟨i.val-1,by omega⟩

theorem prev_next (i : Fin (n+1)) : prevSlot (nextSlot i) = i := by
  apply Fin.ext
  unfold nextSlot
  split <;> simp [prevSlot] <;> omega

theorem next_prev (i : Fin (n+1)) : nextSlot (prevSlot i) = i := by
  apply Fin.ext
  unfold prevSlot
  split <;> simp [nextSlot] <;> (try split) <;> simp_all <;> omega

def rightCell (p : Slot n) : Slot n :=
  if p.2 then (nextSlot p.1,false) else (p.1,true)

def leftCell (p : Slot n) : Slot n :=
  if p.2 then (p.1,false) else (prevSlot p.1,true)

theorem right_left (p : Slot n) : rightCell (leftCell p) = p := by
  obtain ⟨i,b⟩:=p
  cases b <;> simp [rightCell,leftCell,next_prev]
theorem left_right (p : Slot n) : leftCell (rightCell p) = p := by
  obtain ⟨i,b⟩:=p
  cases b <;> simp [rightCell,leftCell,prev_next]

theorem nodup_of_inj_map {α β : Type} {f : α→β} {xs : List α}
    (hf : ∀ x y, f x = f y → x=y) (hd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hd.2⟩
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have hxy := hf y x he
    exact hd.1 (hxy ▸ hy)

-- The floor row alternates slot and spacer cells. Contracting the two
-- return conveyors changes no direction-input cost.
theorem rotor_right (xs : List (Slot n)) (phase : Bool)
    (hp : ∀ p ∈ xs, p.2 = phase) (hn : xs.Nodup) :
    serialMove rightCell [] xs = xs.map rightCell := by
  apply serialMove_correct
  · simp
  · intro x hx hm
    have h := hp (rightCell x) hm
    have h0 := hp x hx
    have hr : (rightCell x).2 = !x.2 := by
      obtain ⟨i,b⟩ := x
      cases b <;> rfl
    rw [hr,h0] at h
    cases phase <;> simp_all
  · apply nodup_of_inj_map _ hn
    intro x y h
    simpa only [left_right] using congrArg leftCell h

theorem rotor_left (xs : List (Slot n)) (phase : Bool)
    (hp : ∀ p ∈ xs, p.2 = phase) (hn : xs.Nodup) :
    serialMove leftCell [] xs = xs.map leftCell := by
  apply serialMove_correct
  · simp
  · intro x hx hm
    have h := hp (leftCell x) hm
    have h0 := hp x hx
    have hr : (leftCell x).2 = !x.2 := by
      obtain ⟨i,b⟩ := x
      cases b <;> rfl
    rw [hr,h0] at h
    cases phase <;> simp_all
  · apply nodup_of_inj_map _ hn
    intro x y h
    simpa only [right_left] using congrArg rightCell h

theorem right_twice (xs : List (Slot n)) (hp : ∀ p ∈ xs, p.2 = false)
    (hn : xs.Nodup) :
    serialMove rightCell [] (serialMove rightCell [] xs) =
      xs.map (fun p => (nextSlot p.1,false)) := by
  rw [rotor_right xs false hp hn]
  have hd := nodup_of_inj_map (f:=rightCell) (fun x y h => by simpa only [left_right] using congrArg leftCell h) hn
  rw [rotor_right _ true _ hd,List.map_map]
  · apply List.map_inj_left.mpr
    intro p h
    simp [Function.comp_def,rightCell,hp _ h]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    simp [rightCell,hp _ hq]

theorem left_twice (xs : List (Slot n)) (hp : ∀ p ∈ xs, p.2 = false)
    (hn : xs.Nodup) :
    serialMove leftCell [] (serialMove leftCell [] xs) =
      xs.map (fun p => (prevSlot p.1,false)) := by
  rw [rotor_left xs false hp hn]
  have hd := nodup_of_inj_map (f:=leftCell) (fun x y h => by simpa only [right_left] using congrArg rightCell h) hn
  rw [rotor_left _ true _ hd,List.map_map]
  · apply List.map_inj_left.mpr
    intro p h
    simp [Function.comp_def,leftCell,hp _ h]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    simp [leftCell,hp _ hq]

-- Physical conveyor coordinates from the original tape's wrap routes.
abbrev Cell := Nat × Nat
inductive Conveyor (s : Nat) : Cell → Cell → Prop
  | leftUp (y : Nat) (h : y<3) : Conveyor s (0,y+1) (0,y)
  | top (x : Nat) (h : x<2*s) : Conveyor s (x,0) (x+1,0)
  | topDown (y : Nat) (h : y<3) : Conveyor s (2*s,y) (2*s,y+1)
  | rightDown (y : Nat) (h1 : 3≤y) (h2 : y<6) : Conveyor s (2*s+2,y) (2*s+2,y+1)
  | bottom (x : Nat) (h1 : 2≤x) (h2 : x<2*s+2) : Conveyor s (x+1,6) (x,6)
  | bottomUp (y : Nat) (h1 : 3≤y) (h2 : y<6) : Conveyor s (2,y+1) (2,y)

inductive Ride (s : Nat) : Cell → Cell → Prop
  | refl p : Ride s p p
  | snoc : Ride s p q → Conveyor s q r → Ride s p r

theorem Ride.trans (a : Ride s p q) (b : Ride s q r) : Ride s p r := by
  induction b with
  | refl => exact a
  | snoc _ e ih => exact .snoc ih e

theorem top_ride (s x k : Nat) (h : x+k≤2*s) : Ride s (x,0) (x+k,0) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .snoc (ih (by omega)) (.top _ (by omega))

theorem bottom_ride (s k : Nat) (h : k≤2*s) : Ride s (2+k,6) (2,6) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact Ride.trans (.snoc (.refl _) (.bottom (2+k) (by omega) (by omega))) (ih (by omega))

theorem left_wrap (s : Nat) : Ride s (0,3) (2*s,3) := by
  have h0 : Ride s (0,3) (0,0) := .snoc (.snoc (.snoc (.refl _) (.leftUp 2 (by decide))) (.leftUp 1 (by decide))) (.leftUp 0 (by decide))
  have h1 : Ride s (0,3) (2*s,0) := by
    simpa using Ride.trans h0 (top_ride s 0 (2*s) (by omega))
  exact .snoc (.snoc (.snoc h1 (.topDown 0 (by decide))) (.topDown 1 (by decide))) (.topDown 2 (by decide))

theorem right_wrap (s : Nat) : Ride s (2*s+2,3) (2,3) := by
  have h0 : Ride s (2*s+2,3) (2*s+2,6) :=
    .snoc (.snoc (.snoc (.refl _) (.rightDown 3 (by decide) (by decide))) (.rightDown 4 (by decide) (by decide))) (.rightDown 5 (by decide) (by decide))
  have h1 : Ride s (2*s+2,3) (2,6) := Ride.trans h0 (by simpa [Nat.add_comm] using bottom_ride s (2*s) (by omega))
  exact .snoc (.snoc (.snoc h1 (.bottomUp 5 (by decide) (by decide))) (.bottomUp 4 (by decide) (by decide))) (.bottomUp 3 (by decide) (by decide))

-- A conveyor's source never intersects an ordinary interior floor cell.
theorem conveyor_clear (h : Conveyor s p q) :
    ¬(p.2=3 ∧ 1≤p.1 ∧ p.1≤2*s+1) := by
  cases h <;> simp <;> omega

end Bobbies
