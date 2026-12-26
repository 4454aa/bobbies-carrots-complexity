import Bobbies.ProductFrame

namespace Bobbies

def relabel (f : Nat→Nat) (s : State) : State :=
  {s with pos:=s.pos.map (Option.map f)}

theorem relabel_lookup (f : Nat→Nat) (s : State) (i : Nat) :
    (relabel f s).pos.getD i none = (s.pos.getD i none).map f := by
  have h : ∀ (a : Array (Option Nat)) j, a.getD j none = a[j]?.getD none := by
    intro a j
    simp [Array.getD_getElem?]
  rw [h,h]
  simp only [relabel,Array.getElem?_map]
  cases s.pos[i]? <;> rfl

theorem relabel_contains (f : Nat→Nat) (s : State) (q : Nat)
    (hf : ∀ x y, f x=f y → x=y) :
    (relabel f s).pos.contains (some (f q)) = s.pos.contains (some q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [relabel,Array.contains_iff_mem,Array.mem_map]
  constructor
  · rintro ⟨p,hp,he⟩
    cases p with
    | none => simp at he
    | some p =>
      simp at he
      rw [hf p q he] at hp
      exact hp
  · intro h
    exact ⟨some q,h,rfl⟩

theorem relabel_set (f : Nat→Nat) (s : State) (i : Nat) (v : Option Nat) :
    (relabel f s).pos.set! i (v.map f) = (s.pos.set! i v).map (Option.map f) := by
  apply Array.ext
  · simp [relabel,Array.set!]
  · intro j hj hk
    have h := Array.getElem?_setIfInBounds
      (xs:=(relabel f s).pos) (i:=i) (j:=j) (a:=v.map f)
    have h2 := Array.getElem?_setIfInBounds (xs:=s.pos) (i:=i) (j:=j) (a:=v)
    simp only [Array.set!,relabel,Array.getElem?_map] at *
    have h3 : ((s.pos.map (Option.map f)).setIfInBounds i (v.map f))[j]? =
        ((s.pos.setIfInBounds i v).map (Option.map f))[j]? := by
      simp only [h,h2,Array.getElem?_map,Array.size_map]
      split <;> simp
    have hj' : j<((s.pos.map (Option.map f)).setIfInBounds i (v.map f)).size := hj
    have hk' : j<((s.pos.setIfInBounds i v).map (Option.map f)).size := hk
    exact Option.some.inj ((Array.getElem?_eq_getElem hj').symm.trans (h3.trans (Array.getElem?_eq_getElem hk')))

-- Only the read footprint has to agree, not the complete map. Gate indices
-- and the shared red bit are preserved. This is the case for embedding
-- the storage-only local chart into the wider storage-only tape.
def ProbeEmbedding (a b : Board) (f : Nat→Nat) (s : State) (i : Nat) (d : Dir) : Prop :=
  ∀ p, s.pos.getD i none=some p →
    b.neighbor (f p) d = (a.neighbor p d).map f ∧
    b.tile (relabel f s) (f p) = a.tile s p ∧
    b.gates.idxOf (f p) = a.gates.idxOf p ∧
    ∀ q, a.neighbor p d=some q →
      b.tile (relabel f s) (f q)=a.tile s q

theorem micro_embedding (a b : Board) (f : Nat→Nat) (s : State) (i : Nat) (d : Dir)
    (hf : ∀ x y, f x=f y → x=y) (hg : b.gates.length=a.gates.length)
    (h : ProbeEmbedding a b f s i d) :
    micro b (relabel f s) i d =
      (micro a s i d).map (fun (t,e) => (relabel f t,e)) := by
  unfold micro
  rw [relabel_lookup]
  cases hp : s.pos.getD i none with
  | none => rfl
  | some p =>
    obtain ⟨hn,ht,hi,hq⟩:=h p hp
    -- Reduce the two initial option binds before replacing cell probes.
    simp only [Option.map,Option.bind_eq_bind,Option.some_bind]
    rw [hn]
    cases he : a.neighbor p d with
    | none => rfl
    | some q =>
      simp only [Option.map,Option.bind_eq_bind,Option.some_bind]
      rw [ht,hq q he,relabel_contains _ _ _ hf,hi,hg]
      split
      · rfl
      · split
        · have hs:=relabel_set f s i none
          change _ = _
          simp only [Option.map_some,Prod.mk.injEq]
          simp [relabel,Array.set!,← hs]
        · have hs:=relabel_set f s i (some q)
          simp only [Option.map_some,Prod.mk.injEq]
          simp [relabel,Array.set!,← hs]

def relabelMark (f : Nat→Nat) (m : Mark) : Mark := (m.1.map f,m.2)

theorem mark_embedding (f : Nat→Nat) (s : State) (i : Nat) (d : Dir) :
    mark (relabel f s) i d = relabelMark f (mark s i d) := by
  unfold mark relabelMark
  rw [relabel_lookup]
  rfl

theorem mark_injective (f : Nat→Nat) (hf : ∀ x y, f x=f y → x=y) :
    ∀ a b, relabelMark f a = relabelMark f b → a=b := by
  rintro ⟨a,da,ra,ta⟩ ⟨b,db,rb,tb⟩ h
  simp only [relabelMark,Prod.mk.injEq] at h
  obtain ⟨he,rfl,rfl,rfl⟩:=h
  cases a <;> cases b <;> simp at he ⊢
  exact hf _ _ he

local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

theorem mark_contains (f : Nat→Nat) (hf : ∀ x y, f x=f y → x=y)
    (seen : List Mark) (m : Mark) :
    (seen.map (relabelMark f)).contains (relabelMark f m) = seen.contains m := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (mark_injective f hf _ _ he) ▸ ha
  · intro h
    exact ⟨m,h,rfl⟩

theorem living_relabel (f : Nat→Nat) (s : State) : living (relabel f s)=living s := by
  simp only [living,relabel,Array.toList_map,←List.countP_eq_length_filter,List.countP_map]
  congr 1
  funext x
  cases x <;> rfl

-- Coordinate embeddings of entire actual phases; all probes of the
-- finite chart must satisfy the explicitly exposed footprint condition.
def phaseEmbedding (a b : Board) (f : Nat→Nat) (i : Nat) :
    Nat → List Mark → State → Dir → Prop
  | 0,_,_,_ => True
  | k+1,seen,s,d =>
    if seen.contains (mark s i d) then True else
      ProbeEmbedding a b f s i d ∧
      match micro a s i d with
      | some (t,some e) =>
        if lost a t then True else phaseEmbedding a b f i k (mark s i d::seen) t e
      | _ => True

theorem phase_embedding (a b : Board) (f : Nat→Nat) (i k : Nat)
    (seen : List Mark) (s : State) (d : Dir)
    (hf : ∀ x y, f x=f y → x=y) (hg : b.gates.length=a.gates.length)
    (hgoals : b.goals.size=a.goals.size)
    (h : phaseEmbedding a b f i k seen s d) :
    phase b i k (seen.map (relabelMark f)) (relabel f s) d =
      (phase a i k seen s d).map (relabel f) := by
  induction k generalizing seen s d with
  | zero => rfl
  | succ k ih =>
    simp only [phase,mark_embedding,mark_contains f hf]
    simp only [phaseEmbedding] at h
    split
    · rfl
    · rename_i hs
      rw [if_neg hs] at h
      obtain ⟨hprobe,hnext⟩:=h
      rw [micro_embedding _ _ _ _ _ _ hf hg hprobe]
      cases he : micro a s i d with
      | none => rfl
      | some pair =>
        obtain ⟨t,op⟩:=pair
        cases op with
        | none => rfl
        | some e =>
          change (if lost b (relabel f t) then some (relabel f t) else
              phase b i k (relabelMark f (mark s i d)::seen.map (relabelMark f)) (relabel f t) e) =
            (if lost a t then some t else phase a i k (mark s i d::seen) t e).map (relabel f)
          have hl : lost b (relabel f t)=lost a t := by simp [lost,living_relabel,hgoals]
          rw [hl]
          simp only [he] at hnext
          split
          · rfl
          · rename_i hfalse
            rw [if_neg hfalse] at hnext
            exact ih _ _ _ hnext

def widen (w W p : Nat) : Nat := (p%w)+W*(p/w)

theorem widen_column {w W : Nat} (hw : 0<w) (hW : w≤W) (p : Nat) :
    widen w W p % W = p%w := by
  have h:=Nat.lt_of_lt_of_le (Nat.mod_lt p hw) hW
  simp [widen,Nat.mod_eq_of_lt h]

theorem widen_row {w W : Nat} (hw : 0<w) (hW : w≤W) (p : Nat) :
    widen w W p / W = p/w := by
  have h:=Nat.lt_of_lt_of_le (Nat.mod_lt p hw) hW
  have hp : 0<W := by omega
  simp [widen,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h]

theorem widen_injective {w W : Nat} (hw : 0<w) (hW : w≤W) :
    ∀ p q, widen w W p=widen w W q → p=q := by
  intro p q he
  have hx:=congrArg (·%W) he
  have hy:=congrArg (·/W) he
  simp only [widen_column hw hW,widen_row hw hW] at hx hy
  have hp:=Nat.mod_add_div p w
  have hq:=Nat.mod_add_div q w
  rw [hx,hy] at hp
  omega

theorem widen_valid {a b : Board} (hw : 0<a.width) (hW : a.width≤b.width)
    (hheight : b.height=a.height)
    (ha : a.grid.size=a.width*a.height) (hb : b.grid.size=b.width*b.height)
    {p : Nat} (hp : p<a.grid.size) :
    widen a.width b.width p < b.grid.size := by
  have hrow : p/a.width<a.height := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [ha,Nat.mul_comm] using hp)
  have hcol := Nat.lt_of_lt_of_le (Nat.mod_lt p hw) hW
  have hk := Nat.mul_le_mul_left b.width (show p/a.width+1≤a.height by omega)
  simp only [Nat.mul_succ] at hk
  rw [hb,hheight]
  unfold widen
  omega

-- The only additional condition for widening is that a horizontal probe
-- not use the artificial right boundary of the cropped comparison chart.
-- Every accepted probe in the recorded swap/numeric charts has this.
theorem widen_neighbor {a b : Board} (hw : 0<a.width) (hW : a.width≤b.width)
    (hheight : b.height=a.height)
    (ha : a.grid.size=a.width*a.height) (hb : b.grid.size=b.width*b.height)
    {p : Nat} (hp : p<a.grid.size) (d : Dir)
    (hr : d=.right → p%a.width+1<a.width) :
    b.neighbor (widen a.width b.width p) d =
      (a.neighbor p d).map (widen a.width b.width) := by
  have hp' := widen_valid hw hW hheight ha hb hp
  have hpos : p%a.width<a.width := Nat.mod_lt p hw
  have hbpos : 0<b.width := by omega
  have hxy:=Nat.mod_add_div p a.width
  unfold Board.neighbor
  simp only [widen_column hw hW,widen_row hw hW,hheight,Nat.not_le.mpr hp,Nat.not_le.mpr hp',if_false]
  cases d
  · by_cases h : p/a.width>0
    · simp only [h,if_true,Option.map_some]
      have hge : a.width≤p := by have hh:=Nat.le_mul_of_pos_right a.width h; omega
      have hdiv : (p-a.width)/a.width=p/a.width-1 := by
        simpa using Nat.sub_mul_div p a.width 1 (by simpa using hge)
      have hmod := (Nat.mod_eq_sub_mod hge).symm
      unfold widen; simp only [Option.map,Option.some.injEq]
      rw [hmod,hdiv]
      have hprod : b.width≤b.width*(p/a.width) := Nat.le_mul_of_pos_right _ h
      have hdis : b.width*(p/a.width-1)=b.width*(p/a.width)-b.width := by
        rw [Nat.mul_sub_left_distrib,Nat.mul_one]
      rw [hdis]
      omega
    · simp [h]
  · by_cases h : p/a.width+1<a.height
    · simp only [h,if_true,Option.map_some]
      have hdiv : (p+a.width)/a.width=p/a.width+1 := by
        simpa using Nat.add_mul_div_left p 1 hw
      unfold widen; simp only [Option.map,Option.some.injEq]
      rw [Nat.add_mod_right,hdiv,Nat.mul_succ]
      omega
    · simp [h]
  · by_cases h : p%a.width>0
    · simp only [h,if_true,Option.map_some]
      have hdecomp : p-1=(p%a.width-1)+a.width*(p/a.width) := by omega
      have hsmall : p%a.width-1<a.width := by omega
      have hdiv : (p-1)/a.width=p/a.width := by
        rw [hdecomp,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hsmall]; simp
      have hmod : (p-1)%a.width=p%a.width-1 := by rw [hdecomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]
      unfold widen; simp only [Option.map,Option.some.injEq]
      rw [hdiv,hmod]
      omega
    · simp [h]
  · have h:=hr rfl
    have h' : p%a.width+1<b.width := by omega
    simp only [h,h',if_true,Option.map_some]
    have hdecomp : p+1=(p%a.width+1)+a.width*(p/a.width) := by omega
    have hdiv : (p+1)/a.width=p/a.width := by
      rw [hdecomp,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt h]; simp
    have hmod : (p+1)%a.width=p%a.width+1 := by rw [hdecomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    unfold widen; simp only [Option.map,Option.some.injEq]
    rw [hdiv,hmod]
    omega

end Bobbies
