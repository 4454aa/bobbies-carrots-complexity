import Bobbies.Rules

namespace Bobbies

/-- Each surviving rabbit has the same identity as before and its old
position is linked to its new position by R. No movement can resurrect
a rabbit. -/
def Transport (R : Nat → Nat → Prop) (s t : State) : Prop :=
  ∀ (j q : Nat), t.pos[j]? = some (some q) →
    ∃ (p : Nat), s.pos[j]? = some (some p) ∧ R p q

theorem Transport.refl (r : ∀ p, R p p) (s : State) : Transport R s s :=
  fun _ q h => ⟨q,h,r q⟩

theorem Transport.trans (r : ∀ {p q u}, R p q → R q u → R p u)
    (h : Transport R s t) (k : Transport R t u) : Transport R s u := by
  intro j v hv
  obtain ⟨q,hq,qr⟩ := k j v hv
  obtain ⟨p,hp,pr⟩ := h j q hq
  exact ⟨p,hp,r pr qr⟩

theorem getD_some {s : State} {i p : Nat} (h : s.pos.getD i none = some p) :
    s.pos[i]? = some (some p) := by
  have hh : s.pos[i]?.getD none = some p := by
    rwa [Array.getD_getElem?]
  cases eq : s.pos[i]? <;> simp_all

theorem write_transport (refl : ∀ p, R p p)
    {s t : State} {i p : Nat} {v : Option Nat}
    (hp : s.pos[i]? = some (some p))
    (hv : ∀ q, v = some q → R p q)
    (ht : t.pos = s.pos.set! i v) : Transport R s t := by
  intro j q hq
  rw [ht,Array.set!,Array.getElem?_setIfInBounds] at hq
  split at hq
  · rename_i hij
    subst j
    split at hq
    · simp at hq
      exact ⟨p,hp,hv q hq⟩
    · simp at hq
  · exact ⟨q,hq,refl q⟩

def NeighborLaw (b : Board) (R : Nat → Nat → Prop) : Prop :=
  ∀ (s : State) p q d, b.neighbor p d = some q →
    b.tile s q ≠ '#' → b.tile s q ≠ '.' → R p q

theorem micro_transport {b : Board} {R : Nat → Nat → Prop}
    (r : ∀ p, R p p) (law : NeighborLaw b R)
    (h : micro b s i d = some (t,e)) : Transport R s t := by
  cases hp : s.pos.getD i none with
  | none => simp [micro,hp] at h
  | some p =>
    cases hq : b.neighbor p d with
    | none => simp [micro,hp,hq] at h
    | some q =>
      simp only [micro,hp,hq,Option.bind_eq_bind,Option.some_bind] at h
      split at h
      · simp at h
      · rename_i pass
        have qlaw : R p q := law s p q d hq (by intro hwall; simp [hwall] at pass) (by intro hwall; simp [hwall] at pass)
        split at h
        · simp at h
          cases h.1
          apply write_transport r (getD_some hp) (v := none)
          · simp
          · rfl
        · simp at h
          rw [← h.1]
          apply write_transport r (getD_some hp) (v := some q)
          · intro v hv; simp at hv; subst v; exact qlaw
          · rfl

theorem phase_transport {b : Board} {R : Nat → Nat → Prop}
    (r : ∀ p, R p p) (tr : ∀ {p q u}, R p q → R q u → R p u)
    (law : NeighborLaw b R) {fuel : Nat} {seen : List Mark} {s t : State}
    (h : phase b i fuel seen s d = some t) : Transport R s t := by
  induction fuel generalizing seen s d t with
  | zero => simp [phase] at h
  | succ fuel ih =>
    simp only [phase] at h
    split at h
    · simp at h
    · cases hm : micro b s i d with
      | none =>
        simp [hm] at h
        subst t
        exact Transport.refl r _
      | some pair =>
        obtain ⟨a,e⟩ := pair
        have ha := micro_transport r law hm
        cases e with
        | none =>
          simp [hm] at h
          subst t
          exact ha
        | some e =>
          simp only [hm] at h
          split at h
          · simp at h
            subst t
            exact ha
          · exact Transport.trans tr ha (ih h)

theorem serial_transport {b : Board} {R : Nat → Nat → Prop}
    (r : ∀ p, R p p) (tr : ∀ {p q u}, R p q → R q u → R p u)
    (law : NeighborLaw b R) {is : List Nat} {s t : State}
    (h : serial b d fuel is s = some t) : Transport R s t := by
  induction is generalizing s t with
  | nil => simp [serial] at h; subst t; exact Transport.refl r _
  | cons i is ih =>
    simp only [serial] at h
    split at h
    · simp at h; subst t; exact Transport.refl r _
    · split at h
      · exact ih h
      · cases hp : phase b i fuel [] s d with
        | none => simp [hp] at h
        | some a =>
          simp [hp] at h
          exact Transport.trans tr (phase_transport r tr law hp) (ih h)

theorem step_transport {b : Board} {R : Nat → Nat → Prop}
    (r : ∀ p, R p p) (tr : ∀ {p q u}, R p q → R q u → R p u)
    (law : NeighborLaw b R) (s : State) (d : Dir) :
    Transport R s (step b s d).1 := by
  unfold step
  split
  · exact Transport.refl r _
  · split
    · apply serial_transport r tr law
      assumption
    · exact Transport.refl r _

theorem run_transport {b : Board} {R : Nat → Nat → Prop}
    (r : ∀ p, R p p) (tr : ∀ {p q u}, R p q → R q u → R p u)
    (law : NeighborLaw b R) (s : State) (ds : List Dir) :
    Transport R s (run b s ds) := by
  induction ds generalizing s with
  | nil => exact Transport.refl r _
  | cons d ds ih => exact Transport.trans tr (step_transport r tr law s d) (ih _)

theorem no_resurrection (b : Board) (s : State) (ds : List Dir) (i q : Nat)
    (h : (run b s ds).pos[i]? = some (some q)) :
    ∃ (p : Nat), s.pos[i]? = some (some p) := by
  obtain ⟨p,hp,_⟩ := run_transport (b := b) (R := fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) s ds i q h
  exact ⟨p,hp⟩

end Bobbies
