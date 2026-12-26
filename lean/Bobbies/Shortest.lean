import Bobbies.Invariant

namespace Bobbies

def dead (req : List Nat) (s : State) : Bool :=
  req.any (fun i => (s.pos.getD i none).isNone)

def goodWin (b : Board) (req : List Nat) (s : State) : Bool :=
  won b s && !dead req s

theorem dead_absorbing (b : Board) (req : List Nat) (s : State) (ds : List Dir)
    (h : dead req s = true) : goodWin b req (run b s ds) = false := by
  unfold dead at h
  obtain ⟨i,hi,hd⟩ := List.any_eq_true.mp h
  unfold goodWin
  have hdead : dead req (run b s ds) = true := by
    unfold dead
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    cases hp : (run b s ds).pos.getD i none with
    | none => rfl
    | some q =>
      have hq := getD_some hp
      obtain ⟨p,hp⟩ := no_resurrection b s ds i q hq
      simp [hp] at hd
  simp [hdead]

theorem dir_mem (d : Dir) : d ∈ dirs := by cases d <;> simp [dirs]

-- A bounded, fully checked losing tree; self loops consume inputs but
-- need not be expanded. A depth of 6 suffices for the constructed guards.
def doomed (b : Board) (req : List Nat) : Nat → State → Bool
  | 0,s => dead req s
  | k+1,s => dead req s || (!won b s && dirs.all (fun d =>
      let t := (step b s d).1
      decide (t = s) || doomed b req k t))

theorem doomed_sound (b : Board) (req : List Nat) (k : Nat)
    (s : State) (h : doomed b req k s = true) (ds : List Dir) :
    goodWin b req (run b s ds) = false := by
  induction k generalizing s ds with
  | zero => exact dead_absorbing b req s ds h
  | succ k ih =>
    simp only [doomed,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true] at h
    rcases h with hd | ⟨hw,ha⟩
    · exact dead_absorbing b req s ds hd
    · have hwf : won b s = false := by cases he : won b s <;> simp_all
      induction ds with
      | nil => simp [run,goodWin,hwf]
      | cons d ds ihds =>
        have hnext := List.all_eq_true.mp ha d (dir_mem d)
        simp only [Bool.or_eq_true,decide_eq_true_eq] at hnext
        rcases hnext with heq | hf
        · simp only [run,heq]
          exact ihds
        · exact ih _ hf _

/-- Check a concrete input word: every other direction is either a self loop
or reaches a checked losing tree. No assumed abstract direction is used. -/
def shortestAudit (b : Board) (req : List Nat) (depth : Nat) : State → List Dir → Bool
  | s,[] => goodWin b req s
  | s,d::ds => !won b s && !dead req s &&
    dirs.all (fun e =>
      if e = d then true else
        let t := (step b s e).1
        decide (t = s) || doomed b req depth t) &&
    shortestAudit b req depth (step b s d).1 ds

theorem audit_witness {b req depth s ds}
    (h : shortestAudit b req depth s ds = true) :
    goodWin b req (run b s ds) = true := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    simp only [shortestAudit,Bool.and_eq_true] at h
    exact ih h.2

theorem audit_minimal {b req depth s ds} (h : shortestAudit b req depth s ds = true)
    (w : List Dir) (hw : goodWin b req (run b s w) = true) :
    ds.length ≤ w.length := by
  induction ds generalizing s w with
  | nil => simp
  | cons d ds ih =>
    simp only [shortestAudit, Bool.and_eq_true, Bool.not_eq_true] at h
    obtain ⟨⟨⟨hnw,hnd⟩,ha⟩,next⟩ := h
    induction w with
    | nil =>
      have hf : won b s = false := by cases hx : won b s <;> simp_all
      simp [run,goodWin,hf] at hw
    | cons e es ihw =>
      by_cases he : e = d
      · subst e
        have hle := ih next es hw
        simp at *
        omega
      · have hcheck := List.all_eq_true.mp ha e (dir_mem e)
        simp only [he,if_false,Bool.or_eq_true,decide_eq_true_eq] at hcheck
        rcases hcheck with hr | hdoomed
        · have hw' : goodWin b req (run b s es) = true := by simpa [run,hr] using hw
          have hle := ihw hw'
          simp at *
          omega
        · have hb := doomed_sound b req depth ((step b s e).1) hdoomed es
          simp [run,hb] at hw

-- Static connectivity certificates. Each mask consists of a room and its
-- immediately adjacent wall cells. Including boundary walls makes the
-- backward-closure condition valid even for a hypothetical wall source.
abbrev Region := Array Bool
def regionCheck (b : Board) (z : Region) : Bool :=
  (List.range b.grid.size).all (fun p => dirs.all (fun d =>
    match b.neighbor p d with
    | none => true
    | some q => if b.grid.getD q '#' == '#' || b.grid.getD q '#' == '.' then true
      else !z.getD q false || z.getD p false))

theorem wall_static {b : Board} {s : State} {p : Nat} {c : Char}
    (hc : c = '#' ∨ c = '.') (h : b.grid.getD p '#' = c) :
    b.tile s p = c := by
  unfold Board.tile
  rw [h]
  rcases hc with h1|h1 <;> rw [h1] <;> split <;> simp [rot]

theorem neighbor_source {b : Board} {p q : Nat} {d : Dir}
    (h : b.neighbor p d = some q) : p < b.grid.size := by
  by_cases hb : p >= b.grid.size
  · simp [Board.neighbor,hb] at h
  · omega

theorem region_law {b : Board} {z : Region} (h : regionCheck b z = true) :
    NeighborLaw b (fun p q => z.getD q false = true → z.getD p false = true) := by
  intro s p q d hn h1 h2 hz
  have h0 := List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr (neighbor_source hn))) d (dir_mem d)
  have hwall : b.grid.getD q '#' ≠ '#' := fun hh => h1 (wall_static (Or.inl rfl) hh)
  have hother : b.grid.getD q '#' ≠ '.' := fun hh => h2 (wall_static (Or.inr rfl) hh)
  simp only [hn,hwall,hother,beq_iff_eq,Bool.or_eq_true,false_or,if_false,hz] at h0
  simpa using h0

theorem region_backward {b : Board} {z : Region} (h : regionCheck b z = true)
    (s : State) (ds : List Dir) (i q : Nat)
    (hq : (run b s ds).pos[i]? = some (some q)) (hz : z.getD q false = true) :
    ∃ p, s.pos[i]? = some (some p) ∧ z.getD p false = true := by
  obtain ⟨p,hp,hr⟩ := run_transport (b := b)
    (R := fun p q => z.getD q false = true → z.getD p false = true)
    (fun _ h => h) (fun l r h => l (r h)) (region_law h) s ds i q hq
  exact ⟨p,hp,hr hz⟩

structure GoalRegion where
  rabbit : Nat
  goal : Nat
  mask : Region
  deriving Repr

def GoalRegion.check (b : Board) (start : State) (r : GoalRegion) : Bool :=
  regionCheck b r.mask && r.mask.getD r.goal false && b.goals.contains r.goal &&
    (List.range start.pos.size).all (fun i =>
      if i == r.rabbit then true else
      (start.pos.getD i none).all (fun p => !r.mask.getD p false))

theorem winner_requires {b : Board} {s : State} {r : GoalRegion}
    (h : r.check b s = true) (ds : List Dir) (hw : won b (run b s ds) = true) :
    (run b s ds).pos.getD r.rabbit none = some r.goal := by
  unfold GoalRegion.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hreg,hmask⟩,hgoal⟩,hstart⟩ := h
  unfold won at hw
  have hs := (Bool.and_eq_true_iff.mp hw).2
  have hg := Array.contains_iff_mem.mp hgoal
  obtain ⟨gidx,hgi⟩ := Array.mem_iff_getElem?.mp hg
  obtain ⟨hgi',hgoalIdx⟩ := Array.getElem?_eq_some_iff.mp hgi
  have hocc := Array.all_eq_true.mp hs _ hgi'
  rw [hgoalIdx] at hocc
  obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp (Array.contains_iff_mem.mp hocc)
  obtain ⟨p,hp,hp_reg⟩ := region_backward hreg s ds i r.goal hi hmask
  obtain ⟨hi',_⟩ := Array.getElem?_eq_some_iff.mp hp
  have hp' : s.pos.getD i none = some p := by
    have hh : s.pos[i]?.getD none = some p := by simp [hp]
    simpa only [Array.getD_getElem?] using hh
  have hs' := List.all_eq_true.mp hstart i (List.mem_range.mpr hi')
  by_cases he : i = r.rabbit
  · subst i
    have hh : (run b s ds).pos[r.rabbit]?.getD none = some r.goal := by simp [hi]
    simpa only [Array.getD_getElem?] using hh
  · simp [he,beq_iff_eq,hp',hp_reg] at hs'
    have hm : r.mask[p]?.getD false = true := by simpa only [Array.getD_getElem?] using hp_reg
    simp [hm] at hs'

theorem checked_region_shortest {b : Board} {s : State} {regions : List GoalRegion}
    {depth : Nat} {ds : List Dir}
    (hr : regions.all (GoalRegion.check b s) = true)
    (ha : shortestAudit b (regions.map GoalRegion.rabbit) depth s ds = true) :
    won b (run b s ds) = true ∧
      ∀ ws : List Dir, won b (run b s ws) = true → ds.length ≤ ws.length := by
  constructor
  · exact (Bool.and_eq_true_iff.mp (audit_witness ha)).1
  · intro ws hw
    apply audit_minimal ha ws
    have hdead : dead (regions.map GoalRegion.rabbit) (run b s ws) = false := by
      unfold dead
      rw [List.any_eq_false]
      intro i hi
      obtain ⟨r,hrmem,rfl⟩ := List.mem_map.mp hi
      rw [winner_requires (List.all_eq_true.mp hr r hrmem) ws hw]
      simp
    simp [goodWin, hw, hdead]

end Bobbies
