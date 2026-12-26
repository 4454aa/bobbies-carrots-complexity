import Bobbies.SentinelEndpoint
import Bobbies.CompareEndpoint
namespace Bobbies
set_option maxHeartbeats 0

theorem sent_last_unique (p pre rest : List Atom) (hNo : Atom.sentinel∉p)
    (h:p++[.sentinel]=pre++Atom.sentinel::rest) : pre=p ∧ rest=[] := by
  induction p generalizing pre rest with
  | nil =>
    cases pre with
    | nil=>simp_all
    | cons a as=>simp at h
  | cons a p ih=>
    cases pre with
    | nil=>simp_all
    | cons b bs=>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩:=h
      obtain ⟨hh,hr⟩:=ih bs rest (by simp_all) h
      simp [hh,hr]

theorem sent_input_fixed (z : Stage) (r : Bool) (pre rest : List Atom) (hp : atomPlan z=pre++Atom.sentinel::rest)
    (x : BoundaryState) (hm : modelAtoms r pre (stageRing z,stageFixed z)=some x) :
    rest=[] ∧ ∃ c b, sentStartOK c b ∧ x.2=sentStart c b := by
  have hfix:=model_fixed_prefix r pre _ _ x hm
  have hf : ∀ p c b, Atom.sentinel∉p → atomPlan z=p++[.sentinel] → sentStartOK c b →
      planFixed p r (stageFixed z)=some (sentStart c b) → rest=[] ∧ ∃ c b, sentStartOK c b ∧ x.2=sentStart c b := by
    intro p c b hn hplan hc hh
    obtain ⟨rfl,rfl⟩:=sent_last_unique p pre rest hn (hplan.symm.trans hp)
    rw [hh] at hfix; exact ⟨rfl,c,b,hc,(Option.some.inj hfix).symm⟩
  have hmem : Atom.sentinel∈atomPlan z := by rw [hp]; simp
  cases z with
  | done => simp [atomPlan] at hmem
  | scan z => simp [atomPlan] at hmem; split at hmem <;> simp_all
  | init z =>
    apply hf [.plain "LRRRRR" 2] 1344 false (by simp) rfl (Or.inl rfl)
    rw [stage_fixed_at]; simp only [stagePos,guardPoints,stageRed]; cases r <;> native_decide
  | carry z =>
    by_cases h:z.left=[]
    · apply hf [.plain "DDLRLLLL" (-2)] 1127 false (by simp) (by simp only [atomPlan,if_pos h,List.cons_append,List.nil_append]) (Or.inr (Or.inl ⟨rfl,rfl⟩))
      rw [stage_fixed_at]; simp only [stagePos,guardPoints,stageRed,h,List.isEmpty_nil,Bool.not_true]; cases r <;> native_decide
    · apply hf [.plain "RRLRLL" 0,.swap,.plain "RR" 1] 1344 true (by simp) (by simp only [atomPlan,if_neg h,List.cons_append,List.nil_append]) (Or.inl rfl)
      rw [stage_fixed_at]; have hh:(!z.left.isEmpty)=true:=by cases he:z.left <;> simp_all
      simp only [stagePos,guardPoints,stageRed,hh]; cases r <;> native_decide
  | cmp z =>
    by_cases h:z.focus>z.right.headD 0
    · apply hf [.plain "DDLLLLLR" (-2)] 1127 false (by simp) (by simp only [atomPlan,if_pos h,List.cons_append,List.nil_append]) (Or.inr (Or.inl ⟨rfl,rfl⟩))
      rw [stage_fixed_at]; have hh:decide (z.focus≤z.right.headD 0)=false:=by apply decide_eq_false_iff_not.mpr; omega
      simp only [stagePos,guardPoints,stageRed,hh]; cases r <;> native_decide
    · apply hf [.plain "RRLLLLLL" (-2)] 405 true (by simp) (by simp only [atomPlan,if_neg h,List.cons_append,List.nil_append]) (Or.inr (Or.inr ⟨rfl,rfl⟩))
      rw [stage_fixed_at]; have hh:decide (z.focus≤z.right.headD 0)=true:=by apply decide_eq_true_eq.mpr; omega
      simp only [stagePos,guardPoints,stageRed,hh]; cases r <;> native_decide
  | endTest z =>
    by_cases h:z.right=[]
    · apply hf [.plain "DDLRRRRR" 2] 1344 false (by simp) (by simp only [atomPlan,if_pos h,List.cons_append,List.nil_append]) (Or.inl rfl)
      rw [stage_fixed_at]; simp only [stagePos,guardPoints,stageRed,h,List.isEmpty_nil,Bool.not_true]; cases r <;> native_decide
    · simp [atomPlan,h] at hmem
  | choose z =>
    by_cases h:z.right.headD 0>z.left.headD 0
    · apply hf [.plain "RRLLLL" (-1),.swap,.plain "RR" 1] 1344 true (by simp) (by simp only [atomPlan,if_pos h,List.cons_append,List.nil_append]) (Or.inl rfl)
      rw [stage_fixed_at]; simp only [stagePos,guardPoints,stageRed,decide_eq_true_eq.mpr h]; cases r <;> native_decide
    · apply hf [.plain "DDLR" 0] 1344 false (by simp) (by simp only [atomPlan,if_neg h,List.cons_append,List.nil_append]) (Or.inl rfl)
      rw [stage_fixed_at]; simp only [stagePos,guardPoints,stageRed,decide_eq_false_iff_not.mpr h]; cases r <;> native_decide

theorem actual_sentinel_plan_atom (s : Nat) (hs:4≤s) (z t : Stage) (w : List Dir)
    (hC:StageConsistent (s-1) z) (hstep:stageStep z=some (w,t))
    (pre rest : List Atom) (x y : BoundaryState)
    (hp:atomPlan z=pre++Atom.sentinel::rest)
    (hm:modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x)
    (ha:modelAtom (stageRed t) .sentinel x=some y) :
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord .sentinel).map rotateDir)=some (encodeBoundary s y) := by
  obtain ⟨rfl,c,b,hc,hfix⟩:=sent_input_fixed z (stageRed t) pre rest hp x hm
  have hmem : Atom.sentinel∈atomPlan z := by rw [hp]; simp
  have hn : z≠.done := by intro he; subst z; simp [stageStep] at hstep
  have ht : t≠.done := by
    intro he; subst t
    cases z <;> simp [stageStep,advanceCursor] at hstep
    all_goals repeat' first | split at hstep | simp_all [advanceCursor,atomPlan]
    all_goals have hh:=congrArg List.getLast? hp; simp at hh
  obtain ⟨p,hp0⟩:=atom_plan_last_test z t w ht hstep
  have htag : stageTest t=.sentinel := by
    have h:=congrArg List.getLast? (hp0.symm.trans hp)
    simpa using h
  have hi : stagePos t≠1316 := by
    cases t <;> simp [stagePos]
    case init c =>
      cases z <;> simp [stageStep,advanceCursor] at hstep
      repeat' first | split at hstep | simp_all [advanceCursor]
  have hX:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) pre _ x hp hm
  have hp' : atomPlan z=(pre++[.sentinel])++[] := by simpa [List.append_assoc] using hp
  have hMfull : modelAtoms (stageRed t) (pre++[.sentinel]) (stageRing z,stageFixed z)=some y := by
    rw [model_atoms_append,hm]; simpa [modelAtoms] using ha
  have hY:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) _ [] y hp' hMfull
  have hfull:=model_atoms_stage (s-1) z t w hC (by omega) ht hstep
  have hModel : modelAtoms (stageRed t) (pre++[.sentinel]) (stageRing z,stageFixed z)=some (stageRing t,stageFixed t) := by
    simpa [hp'] using hfull
  have hYeq := Option.some.inj (hMfull.symm.trans hModel)
  have hXring : x.1=y.1 := by
    unfold modelAtom at ha
    cases he:atomicFixed .sentinel (atomFixedRed .sentinel (stageRed t) x.2) x.2 with
    | none=>simp [he] at ha
    | some v=>
      simp [he,atomRing] at ha
      have hh : (x.1,v).1=y.1 := congrArg Prod.fst ha
      exact hh
  have hC':=stage_consistent_step (s-1) z t w hC hstep
  have hr:=stage_test_red (s-1) t hC' ht hi false
  rw [htag] at hr
  have hr' : stageRed t=(x.1.headD 0 != 0) := by
    rw [hXring,congrArg Prod.fst hYeq]; exact hr.symm
  have hXeq : x=(x.1,sentStart c b) := Prod.ext rfl hfix
  generalize he:x.1=xs at hXeq hr'
  rw [hXeq] at hX ha ⊢
  exact actual_sentinel_boundary s hs xs c b (stageRed t) hc y hX hY hr' ha

def SwapBoundaryBridge (s : Nat) : Prop :=
  ∀ z t w, StageConsistent (s-1) z → stageStep z=some (w,t) →
  ∀ pre rest x y, atomPlan z=pre++Atom.swap::rest →
    modelAtoms (stageRed t) pre (stageRing z,stageFixed z)=some x →
    modelAtom (stageRed t) .swap x=some y →
    committedRun (actualPackA s) (encodeBoundary s x) ((atomWord .swap).map rotateDir)=some (encodeBoundary s y)

theorem remaining_from_swap (s : Nat) (hs:4≤s) (h:SwapBoundaryBridge s) : RemainingActiveBridge s := by
  intro z t w hC hstep pre a rest x y had hp hm ha
  rcases had with rfl|rfl
  · exact h z t w hC hstep pre rest x y hp hm ha
  · exact actual_sentinel_plan_atom s hs z t w hC hstep pre rest x y hp hm ha

theorem exact_actual_under_swap_atom (s : Nat) (hs : 4≤s) (h : SwapBoundaryBridge s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_two_atoms s hs (remaining_from_swap s hs h)
end Bobbies
