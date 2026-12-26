import Bobbies.BoundaryEncoding
namespace Bobbies

def fixedValid (v : State) : Bool :=
  (v.pos.size==4) && (decide (v.turn<16)) &&
  ((List.range 4).all fun j=>match v.pos.getD j none with
    | none=>true
    | some p=>decide (packPoint p∈fixedRoomAt j))

def allFixedValid (r : Bool) : List Atom→State→Bool
  | [],v=>fixedValid v
  | a::as,v=>fixedValid v &&
    (atomicFixed a (atomFixedRed a r v) v).any (fun u=>allFixedValid r as u)

theorem fixedValid_prop (v : State) (h : fixedValid v=true) :
    v.pos.size=4 ∧ v.turn<16 ∧
    ∀ j p,j<4→v.pos.getD j none=some p→packPoint p∈fixedRoomAt j := by
  simp only [fixedValid,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro j p hj hp
  have hh:=List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simpa [hp] using hh

theorem fixed_valid_cases (r : Bool) :
  allFixedValid r [.plain "LRRRRR" 2,.sentinel] (fixedAt 1316 (5,10) (3,16) false)=true ∧
  allFixedValid r [.plain "RRLRLL" 0,.swap,.plain "RR" 1,.sentinel] (fixedAt 981 (5,10) (1,16) true)=true ∧
  allFixedValid r [.plain "DDLRLLLL" (-2),.sentinel] (fixedAt 981 (5,10) (1,16) false)=true ∧
  allFixedValid r [.plain "RRLR" 1,.compare] (fixedAt 996 (5,10) (1,16) true)=true ∧
  allFixedValid r [.plain "DDLR" 0] (fixedAt 996 (5,10) (1,16) false)=true ∧
  allFixedValid r [.plain "DDLLLLLR" (-2),.sentinel] (fixedAt 1006 (3,11) (3,16) false)=true ∧
  allFixedValid r [.plain "RRLLLLLL" (-2),.sentinel] (fixedAt 1006 (3,11) (3,16) true)=true ∧
  allFixedValid r [.plain "DDLRRRRR" 2,.sentinel] (fixedAt 799 (5,10) (1,16) false)=true ∧
  allFixedValid r [.plain "RRLR" 1,.swap,.plain "RR" 1,.compare] (fixedAt 799 (5,10) (1,16) true)=true ∧
  allFixedValid r [.plain "DDLR" 0,.sentinel] (fixedAt 812 (3,11) (3,16) false)=true ∧
  allFixedValid r [.plain "RRLLLL" (-1),.swap,.plain "RR" 1,.sentinel] (fixedAt 812 (3,11) (3,16) true)=true := by
  cases r <;> native_decide

theorem all_fixed_valid_stage (z : Stage) (r : Bool) :
    allFixedValid r (atomPlan z) (stageFixed z)=true := by
  rw [stage_fixed_at]
  have h:=fixed_valid_cases r
  cases z with
  | init c => exact h.1
  | carry c =>
    cases he:c.left with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.1
  | scan c =>
    cases he:c.right with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.2.2.1
  | cmp c =>
    by_cases he:c.focus>c.right.headD 0
    · have hf : ¬c.focus≤c.right.headD 0 := by omega
      simpa only [atomPlan,stagePos,guardPoints,stageRed,he,hf,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.1
    · have hf : c.focus≤c.right.headD 0 := by omega
      simpa only [atomPlan,stagePos,guardPoints,stageRed,he,hf,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.1
  | endTest c =>
    cases he:c.right with
    | nil => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_nil,Bool.not_true,if_pos rfl] using h.2.2.2.2.2.2.2.1
    | cons a as => simpa only [atomPlan,stagePos,guardPoints,stageRed,he,List.isEmpty_cons,Bool.not_false,List.cons_ne_nil,if_false] using h.2.2.2.2.2.2.2.2.1
  | choose c =>
    by_cases he:c.right.headD 0>c.left.headD 0
    · simpa only [atomPlan,stagePos,guardPoints,stageRed,he,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.2.2.2.2
    · simpa only [atomPlan,stagePos,guardPoints,stageRed,he,if_true,if_false,decide_true,decide_false] using h.2.2.2.2.2.2.2.2.2.1
  | done => exact (show fixedValid (fixedAt 1148 (3,11) (1,16) false)=true from by native_decide)

theorem atomRing_perm (a : Atom) (xs : List Nat) : (atomRing a xs).Perm xs := by
  have hiter : ∀ (f : List Nat→List Nat), (∀ xs,(f xs).Perm xs) →∀ n xs,(iterateSlot f n xs).Perm xs := by
    intro f hf n
    induction n with
    | zero=>intro xs; rfl
    | succ n ih=>intro xs; exact (ih (f xs)).trans (hf xs)
  cases a with
  | plain w k =>
    change (slotShift k xs).Perm xs
    unfold slotShift
    split
    · exact hiter _ slotRight_perm _ _
    · exact hiter _ slotLeft_perm _ _
  | swap =>
    cases xs with
    | nil=>rfl
    | cons x ys=>
      cases ys with
      | nil=>rfl
      | cons y ys=>exact List.Perm.swap x y ys
  | compare=>rfl
  | sentinel=>rfl

theorem planRing_perm (p : List Atom) (xs : List Nat) : (planRing p xs).Perm xs := by
  induction p generalizing xs with
  | nil=>rfl
  | cons a p ih=>exact (ih (atomRing a xs)).trans (atomRing_perm a xs)

theorem fixed_valid_at_prefix (r : Bool) (pre rest : List Atom) (xs : List Nat) (v : State) (x : BoundaryState)
    (hS : allFixedValid r (pre++rest) v=true)
    (hM : modelAtoms r pre (xs,v)=some x) : fixedValid x.2=true := by
  induction pre generalizing xs v x with
  | nil =>
    simp [modelAtoms] at hM; subst x
    cases rest with
    | nil=>exact hS
    | cons a rest=>exact (Bool.and_eq_true_iff.mp hS).1
  | cons a pre ih =>
    simp only [List.cons_append,allFixedValid,Bool.and_eq_true_iff] at hS
    simp only [modelAtoms,modelAtom] at hM
    cases hu : atomicFixed a (atomFixedRed a r v) v with
    | none => simp [hu] at hS
    | some u =>
      have hm : modelAtoms r pre (atomRing a xs,u)=some x := by simpa [hu] using hM
      exact ih (atomRing a xs) u x (by simpa [hu,Option.any] using hS.2) hm

theorem ring_valid_at_prefix (r : Bool) (pre : List Atom) (xs : List Nat) (v : State) (x : BoundaryState)
    (hM : modelAtoms r pre (xs,v)=some x) : x.1.Perm xs := by
  rw [model_atoms_output] at hM
  cases hv : planFixed pre r v with
  | none=>simp [hv] at hM
  | some w=>simp [hv] at hM; subst x; exact planRing_perm pre xs

theorem stage_boundary_valid_prefix (s : Nat) (hs : 4≤s) (z : Stage) (hn : z≠.done)
    (hC : StageConsistent (s-1) z) (r : Bool) (pre rest : List Atom) (x : BoundaryState)
    (hp : atomPlan z=pre++rest) (hm : modelAtoms r pre (stageRing z,stageFixed z)=some x) :
    BoundaryValid s x := by
  have hp0:=stage_ring_perm (s-1) z hC hn
  have hp1:=ring_valid_at_prefix r pre _ _ _ hm
  have hperm:=hp1.trans hp0
  have hS:=all_fixed_valid_stage z r
  rw [hp] at hS
  have hF:=fixedValid_prop x.2 (fixed_valid_at_prefix r pre rest _ _ _ hS hm)
  have hlen:=hperm.length_eq
  have hlen' : (0::startPerm (s-1)).length=s := by simp [startPerm]; omega
  have hN : (0::startPerm (s-1)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · simp [startPerm]
    · exact startPerm_nodup (s-1)
  refine ⟨hlen.trans hlen',hperm.nodup_iff.mpr hN,?_,hF.1,hF.2.1,hF.2.2⟩
  intro k hk
  apply hperm.mem_iff.mpr
  by_cases he:k=0
  · simp [he]
  · simp [startPerm]
    exact Or.inr ⟨k-1,by omega,by omega⟩

theorem actual_plain_plan_atom (s : Nat) (hs : 4≤s) (z t : Stage) (q : List Dir)
    (hC : StageConsistent (s-1) z) (hstep : stageStep z=some (q,t))
    (pre rest : List Atom) (w : String) (k : Int) (x y : BoundaryState)
    (hp : atomPlan z=pre++Atom.plain w k::rest)
    (hm : modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x)
    (ha : modelAtom (stageRed t) (.plain w k) x=some y) :
    committedRun (actualPackA s) (encodeBoundary s x) ((letters w).map rotateDir)=some (encodeBoundary s y) := by
  have hn : z≠.done := by intro he; subst z; simp [stageStep] at hstep
  have hX:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) pre _ x hp hm
  have hp' : atomPlan z=(pre++[.plain w k])++rest := by simpa [List.append_assoc] using hp
  have hm' : modelAtoms (stageRed t) (pre++[.plain w k]) (stageRing z,stageFixed z)=some y := by
    rw [model_atoms_append,hm]; simpa [modelAtoms] using ha
  have hY:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) _ rest y hp' hm'
  have hK:=plain_kind_of_plan z w k (by rw [hp]; simp)
  have hS:=all_plain_safe_stage z (stageRed t)
  rw [hp] at hS
  have hSafe:=plain_safe_at_prefix (stageRed t) pre rest w k _ _ x hS hm
  exact actual_plain_boundary s hs w k (stageRed t) x y hX hY hK hSafe ha


-- The ordinary portions of all eleven stage words are now unconditional.
-- Only the three active local words still require their arbitrary-width
-- window/guard frame argument.
def ActiveBoundaryBridge (s : Nat) : Prop :=
  ∀ z t w, StageConsistent (s-1) z → stageStep z=some (w,t) →
  ∀ pre a rest x y, (a=.swap∨a=.compare∨a=.sentinel) →
    atomPlan z=pre++a::rest →
    modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x →
    modelAtom (stageRed t) a x=some y →
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord a).map rotateDir)=some (encodeBoundary s y)

theorem atoms_from_active (s : Nat) (hs : 4≤s) (hA : ActiveBoundaryBridge s) : AtomBoundaryBridge s := by
  intro z t w hc hstep pre a rest x y hp hm ha
  cases a with
  | plain w k=> exact actual_plain_plan_atom s hs z t _ hc hstep pre rest w k x y hp hm ha
  | swap=>exact hA z t w hc hstep pre .swap rest x y (Or.inl rfl) hp hm ha
  | compare=>exact hA z t w hc hstep pre .compare rest x y (Or.inr (Or.inl rfl)) hp hm ha
  | sentinel=>exact hA z t w hc hstep pre .sentinel rest x y (Or.inr (Or.inr rfl)) hp hm ha

theorem exact_actual_under_active_atoms (s : Nat) (hs : 4≤s) (hA : ActiveBoundaryBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_atomic_boundary s hs (atoms_from_active s hs hA)

end Bobbies
