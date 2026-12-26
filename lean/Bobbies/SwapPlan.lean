import Bobbies.SwapEndpoint
namespace Bobbies
set_option maxRecDepth 4096
set_option maxHeartbeats 0

-- The active swap appears only in three words, and always after one plain group.
theorem swap_prefix_unique (a : Atom) (suffix pre rest : List Atom) (ha:a≠.swap)
    (hs:.swap∉suffix) (h:a::.swap::suffix=pre++Atom.swap::rest) : pre=[a] := by
  cases pre with
  | nil=>simp_all
  | cons b bs=>
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩:=h
    cases bs with
    | nil=>rfl
    | cons c cs=>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩:=h
      have hm : Atom.swap∈suffix:=by rw [h]; simp
      exact False.elim (hs hm)

theorem swap_plan_cases (z : Stage) (pre rest : List Atom)
    (hp:atomPlan z=pre++Atom.swap::rest) :
    (∃ c, z=.carry c ∧ c.left≠[] ∧ pre=[.plain "RRLRLL" 0]) ∨
    (∃ c, z=.endTest c ∧ c.right≠[] ∧ pre=[.plain "RRLR" 1]) ∨
    (∃ c, z=.choose c ∧ c.right.headD 0>c.left.headD 0 ∧ pre=[.plain "RRLLLL" (-1)]) := by
  have hx : Atom.swap∈atomPlan z := by rw [hp]; simp
  cases z with
  | carry c =>
    by_cases h:c.left=[]
    · simp [atomPlan,h] at hx
    · exact Or.inl ⟨c,rfl,h,swap_prefix_unique (.plain "RRLRLL" 0) [.plain "RR" 1,.sentinel] pre rest (by decide) (by decide) (by simpa only [atomPlan,if_neg h] using hp)⟩
  | endTest c =>
    by_cases h:c.right=[]
    · simp [atomPlan,h] at hx
    · exact Or.inr (Or.inl ⟨c,rfl,h,swap_prefix_unique (.plain "RRLR" 1) [.plain "RR" 1,.compare] pre rest (by decide) (by decide) (by simpa only [atomPlan,if_neg h] using hp)⟩)
  | choose c =>
    by_cases h:c.right.headD 0>c.left.headD 0
    · exact Or.inr (Or.inr ⟨c,rfl,h,swap_prefix_unique (.plain "RRLLLL" (-1)) [.plain "RR" 1,.sentinel] pre rest (by decide) (by decide) (by simpa only [atomPlan,if_pos h] using hp)⟩)
    · simp only [atomPlan,if_neg h] at hx; simp at hx
  | init c=>simp [atomPlan] at hx
  | scan c=>simp [atomPlan] at hx; split at hx <;> simp_all
  | cmp c=>simp [atomPlan] at hx; split at hx <;> simp_all
  | done=>simp [atomPlan] at hx

theorem actual_swap_plan_atom (s : Nat) (hs:4≤s) : SwapBoundaryBridge s := by
  intro z t w hC hstep pre rest x y hp hm ha
  have hn:z≠.done:=by intro he; subst z; simp [stageStep] at hstep
  have hX:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) pre _ x hp hm
  have hp' : atomPlan z=(pre++[.swap])++rest:=by simpa [List.append_assoc] using hp
  have hm' : modelAtoms (stageRed t) (pre++[.swap]) (stageRing z,stageFixed z)=some y := by
    rw [model_atoms_append,hm]; simpa [modelAtoms] using ha
  have hY:=stage_boundary_valid_prefix s hs z hn hC (stageRed t) _ rest y hp' hm'
  have hfix:=model_fixed_prefix (stageRed t) pre _ _ x hm
  have hring: x.1=planRing pre (stageRing z) := by
    rw [model_atoms_output] at hm
    cases hv:planFixed pre (stageRed t) (stageFixed z) with
    | none=>simp [hv] at hm
    | some v=>simp [hv] at hm; exact (congrArg Prod.fst hm).symm
  rcases swap_plan_cases z pre rest hp with hcase|hcase|hcase
  · obtain ⟨c,rfl,hleft,rfl⟩:=hcase
    cases he:c.left with
    | nil=>exact False.elim (hleft he)
    | cons a as=>
      have hb:=compare_cursor_bound s c hC c.focus (by simp [contents])
      have haa:=compare_cursor_bound s c hC a (by simp [contents,he])
      have hr : x.1=a::c.focus::(c.right++0::as.reverse) := by simpa [stageRing,aroundPrev,he,planRing,atomRing,slotShift,iterateSlot] using hring
      have hv : stageFixed (.carry c)=fixedAt 981 (5,10) (1,16) true:=by simp [stage_fixed_at,stagePos,guardPoints,stageRed,he]
      rw [hv] at hfix
      have hF : planFixed [.plain "RRLRLL" 0] (stageRed t) (fixedAt 981 (5,10) (1,16) true)=some (swapStart 1590) := by generalize stageRed t=q; cases q <;> native_decide
      rw [hF] at hfix
      have hx:x=(a::c.focus::(c.right++0::as.reverse),swapStart 1590):=Prod.ext hr (Option.some.inj hfix).symm
      rw [hx] at hX ha ⊢
      exact actual_swap_boundary s hs _ _ _ _ (Or.inl rfl) y _ hX hY haa.1 hb.1 haa.2 hb.2 ha
  · obtain ⟨c,rfl,hright,rfl⟩:=hcase
    cases he:c.right with
    | nil=>exact False.elim (hright he)
    | cons b bs=>
      have haa:=compare_cursor_bound s c hC.1 c.focus (by simp [contents])
      have hb:=compare_cursor_bound s c hC.1 b (by simp [contents,he])
      have hr : x.1=c.focus::b::(bs++0::c.left.reverse) := by
        rw [hring]; simp only [stageRing,aroundNext,he,planRing,List.foldl_cons,List.foldl_nil,atomRing]
        have heq : (b::bs)++0::(c.left.reverse++[c.focus])=(b::(bs++0::c.left.reverse))++[c.focus] := by simp [List.append_assoc]
        rw [heq]
        change slotRight ((b::(bs++0::c.left.reverse))++[c.focus])= _
        rw [slot_right_append]
      have hv : stageFixed (.endTest c)=fixedAt 799 (5,10) (1,16) true:=by simp [stage_fixed_at,stagePos,guardPoints,stageRed,he]
      rw [hv] at hfix
      have hF : planFixed [.plain "RRLR" 1] (stageRed t) (fixedAt 799 (5,10) (1,16) true)=some (swapStart 251) := by generalize stageRed t=q; cases q <;> native_decide
      rw [hF] at hfix
      have hx:x=(c.focus::b::(bs++0::c.left.reverse),swapStart 251):=Prod.ext hr (Option.some.inj hfix).symm
      rw [hx] at hX ha ⊢
      exact actual_swap_boundary s hs _ _ _ _ (Or.inr rfl) y _ hX hY haa.1 hb.1 haa.2 hb.2 ha
  · obtain ⟨c,rfl,h,rfl⟩:=hcase
    cases hl:c.left with
    | nil=>exact False.elim (hC.2.1 hl)
    | cons a as=>
      cases hr:c.right with
      | nil=>exact False.elim (hC.2.2 hr)
      | cons b bs=>
        have hb:=compare_cursor_bound s c hC.1 c.focus (by simp [contents])
        have haa:=compare_cursor_bound s c hC.1 b (by simp [contents,hr])
        have hr' : x.1=b::c.focus::((bs++0::as.reverse)++[a]) := by simpa [stageRing,aroundPrepared,hl,hr,planRing,atomRing,slotShift,iterateSlot,slotLeft] using hring
        have hv : stageFixed (.choose c)=fixedAt 812 (3,11) (3,16) true:=by simp only [stage_fixed_at,stagePos,guardPoints,stageRed,decide_eq_true_eq.mpr h]
        rw [hv] at hfix
        have hF : planFixed [.plain "RRLLLL" (-1)] (stageRed t) (fixedAt 812 (3,11) (3,16) true)=some (swapStart 1590) := by generalize stageRed t=q; cases q <;> native_decide
        rw [hF] at hfix
        have hx:x=(b::c.focus::((bs++0::as.reverse)++[a]),swapStart 1590):=Prod.ext hr' (Option.some.inj hfix).symm
        rw [hx] at hX ha ⊢
        exact actual_swap_boundary s hs _ _ _ _ (Or.inl rfl) y _ hX hY haa.1 hb.1 haa.2 hb.2 ha

theorem exact_actual_shortest (s : Nat) (hs : 4≤s) :
    (∃ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
      word.length=optimum (s-1)) ∧
    ∀ (word : List Dir), won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      optimum (s-1)≤word.length :=
  exact_actual_under_swap_atom s hs (actual_swap_plan_atom s hs)

theorem actual_area_growth (s : Nat) (hs:5601≤s) :
    let A:=area (s-1)
    (∃ word : List Dir,won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true ∧
       word.length=optimum (s-1) ∧ A^(A/5600)≤word.length ∧ word.length≤A^(A+2)) ∧
    ∀ word : List Dir, won (actualPackA s) (run (actualPackA s) (actualPackStart s) (word.map rotateDir))=true →
      A^(A/5600)≤word.length := by
  obtain ⟨⟨w,hw,hlen⟩,hall⟩:=exact_actual_shortest s (by omega)
  obtain ⟨hlo,hhi⟩:=normalized_area_growth (s-1) (by omega)
  exact ⟨⟨w,hw,hlen,by rw [hlen]; exact hlo,by rw [hlen]; exact hhi⟩,fun w hw=>Nat.le_trans hlo (hall w hw)⟩

end Bobbies

