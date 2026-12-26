import Bobbies.PlainMotion
namespace Bobbies

-- Exact lookup in the canonical boundary encoding, separating movable
-- labels and fixed room registers while preserving original serial slots.
def BoundaryValid (s : Nat) (x : BoundaryState) : Prop :=
  x.1.length=s ∧ x.1.Nodup ∧ (∀ v,v<s→v∈x.1) ∧
  x.2.pos.size=4 ∧ x.2.turn<16 ∧
  ∀ j p,j<4→x.2.pos.getD j none=some p→packPoint p∈fixedRoomAt j

theorem arbitrary_slot_packed (s : Nat) (xs : List Nat) (v : Nat) (hi : xs.idxOf v<s) :
    let x:=columnOf xs v
    let p:=packIndex (dataSlotPoint s xs v)
    2≤x ∧ x≤2*s ∧ x%2=0 ∧ packedTape s (packPoint p) ∧ dataDecode s p=dataCell s x 3 := by
  let x:=columnOf xs v
  have hx : 2≤x ∧ x≤2*s ∧ x%2=0 := by dsimp [x,columnOf]; omega
  have hpt : dataSlotPoint s xs v=tapePoint s x 3 := by
    simp [dataSlotPoint,tapePoint,x,columnOf]
  have hopen : tapeOpen s (x:Int) 3 := by simp [tapeOpen]; omega
  have hpoint : packPoint (packIndex (dataSlotPoint s xs v))=tapePoint s x 3 := by
    rw [hpt]; exact tape_point_inverse _ _ _ (by omega) (by decide)
  refine ⟨hx.1,hx.2.1,hx.2.2,?_,?_⟩
  · rw [hpoint]
    change tapeOpen s (tapeOffset s+(x:Int)-tapeOffset s) 3
    rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega]
    exact hopen
  · unfold dataDecode
    rw [hpoint]
    change dataCell s (tapeOffset s+(x:Int)-tapeOffset s).toNat 3=dataCell s x 3
    rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega,Int.toNat_ofNat]

theorem boundary_lookup (s : Nat) (hs : 4≤s) (x : BoundaryState) (i : Nat) :
    (encodeBoundary s x).pos.getD i none=
      if i<s-1 then some (packIndex (dataSlotPoint s x.1 (s-1-i)))
      else if i=s then some (packIndex (dataSlotPoint s x.1 0))
      else if i=requiredIndex s 2 then x.2.pos.getD 2 none
      else if i=requiredIndex s 1 then x.2.pos.getD 1 none
      else if i=requiredIndex s 0 then x.2.pos.getD 0 none
      else if i=requiredIndex s 3 then x.2.pos.getD 3 none else none := by
  simp only [encodeBoundary,arrayD_as_q,List.getElem?_toArray]
  by_cases hi : i<s-1
  · rw [if_pos hi,List.getElem?_append_left (by simpa using hi),List.getElem?_map,List.getElem?_range]
    all_goals simp [hi]
  · rw [if_neg hi,List.getElem?_append_right (by simpa using hi)]
    simp only [List.length_map,List.length_range]
    have hcases : i-(s-1)=0∨i-(s-1)=1∨i-(s-1)=2∨i-(s-1)=3∨i-(s-1)=4∨5≤i-(s-1) := by omega
    rcases hcases with h|h|h|h|h|h <;> simp [h,requiredIndex] <;> repeat first | split | omega | rfl
    rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem boundary_size (s : Nat) (hs : 4≤s) (x : BoundaryState) :
    (encodeBoundary s x).pos.size=s+4 := by simp [encodeBoundary]; omega

theorem boundary_view (s : Nat) (hs : 4≤s) (x : BoundaryState)
    (h : x.2.pos.size=4) : fixedView s (encodeBoundary s x)=x.2 := by
  refine state_ext ?_ rfl rfl
  apply Array.ext (by simp [fixedView,h])
  intro i hi hj
  have hi' : i<4 := by simpa [fixedView] using hi
  have hh : i=0∨i=1∨i=2∨i=3 := by omega
  have he:=fixedView_lookup s (encodeBoundary s x) i hi'
  rw [boundary_lookup s hs] at he
  have h0 : s+2≠s-1 := by omega
  have h1 : s+1≠s-1 := by omega
  have h3 : s+3≠s-1 := by omega
  have h4 : ¬s+2<s-1 := by omega
  have h5 : ¬s+1<s-1 := by omega
  have h6 : ¬s+3<s-1 := by omega
  have h7 : s-1≠s := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> simp [requiredIndex,h0,h1,h3,h4,h5,h6,h7] at he <;> simpa [Array.getD,hi,hj] using he

theorem boundary_owner (s : Nat) (hs : 4≤s) (x : BoundaryState) (hV : BoundaryValid s x) :
    Owner s (encodeBoundary s x) := by
  intro i p hp
  rw [boundary_lookup s hs] at hp
  split at hp
  · rename_i hi
    have hm := hV.2.2.1 (s-1-i) (by omega)
    have hi' := List.idxOf_lt_length hm
    simp only [hV.1] at hi'
    simp at hp; subst p
    exact Or.inl (arbitrary_slot_packed s x.1 (s-1-i) hi').2.2.2.1
  · split at hp
    · have hm:=hV.2.2.1 0 (by omega)
      have hi':=List.idxOf_lt_length hm
      simp only [hV.1] at hi'
      simp at hp; subst p
      exact Or.inl (arbitrary_slot_packed s x.1 0 hi').2.2.2.1
    · split at hp
      · right; exact ⟨2,by decide,hV.2.2.2.2.2 2 p (by decide) hp,by assumption⟩
      · split at hp
        · right; exact ⟨1,by decide,hV.2.2.2.2.2 1 p (by decide) hp,by assumption⟩
        · split at hp
          · right; exact ⟨0,by decide,hV.2.2.2.2.2 0 p (by decide) hp,by assumption⟩
          · split at hp
            · right; exact ⟨3,by decide,hV.2.2.2.2.2 3 p (by decide) hp,by assumption⟩
            · contradiction

theorem boundary_data (s : Nat) (hs : 4≤s) (x : BoundaryState) (hV : BoundaryValid s x) :
    ringPattern s .right (boundaryColumn s x.1) 0 (encodeBoundary s x) := by
  intro i
  rw [data_projection_lookup,boundary_lookup s hs]
  simp only [boundaryColumn,Nat.not_lt_zero,if_false]
  split
  · rename_i hi
    have hm := hV.2.2.1 (s-1-i) (by omega)
    have hi':=List.idxOf_lt_length hm
    simp only [hV.1] at hi'
    have h:=arbitrary_slot_packed s x.1 (s-1-i) hi'
    simp [projectedPos,h.2.2.2.1,h.2.2.2.2]
  · split
    · have hm:=hV.2.2.1 0 (by omega)
      have hi':=List.idxOf_lt_length hm
      simp only [hV.1] at hi'
      have h:=arbitrary_slot_packed s x.1 0 hi'
      simp [projectedPos,h.2.2.2.1,h.2.2.2.2]
    · have hf : ∀ j,j<4→projectedPos s (x.2.pos.getD j none)=none := by
        intro j hj
        cases hp : x.2.pos.getD j none with
        | none=>rfl
        | some p=>
          have hh:=hV.2.2.2.2.2 j p hj hp
          have hq:=no_collision_all_sizes s hs (packPoint p) (List.mem_flatMap.mpr ⟨_,fixed_room_mem_flatten j hj _ hh,by simp [withBoundary]⟩)
          simp [projectedPos,hq]
      split <;> first | exact hf _ (by decide) | skip
      split <;> first | exact hf _ (by decide) | skip
      split <;> first | exact hf _ (by decide) | skip
      split <;> first | exact hf _ (by decide) | rfl


theorem boundaryColumn_value (s : Nat) (hs : 4≤s) (xs : List Nat) (i x : Nat)
    (h : boundaryColumn s xs i=some x) :
    ∃ v, v<s ∧ x=columnOf xs v ∧ (i<s-1 ∧ v=s-1-i ∨ i=s ∧ v=0) := by
  unfold boundaryColumn at h
  split at h
  · simp at h; exact ⟨_,by omega,h.symm,Or.inl ⟨by assumption,rfl⟩⟩
  · split at h
    · simp at h; exact ⟨0,by omega,h.symm,Or.inr ⟨by assumption,rfl⟩⟩
    · simp at h

theorem boundary_column_valid (s : Nat) (hs : 4≤s) (x : BoundaryState) (hV : BoundaryValid s x) :
    ringValid s (boundaryColumn s x.1) := by
  have h := fun i c hc=>boundaryColumn_value s hs x.1 i c hc
  have hidx : ∀ v,v<s→x.1.idxOf v<s := by
    intro v hv
    have hm:=List.idxOf_lt_length (hV.2.2.1 v hv)
    simpa [hV.1] using hm
  refine ⟨?_,?_,?_⟩
  · intro i c hc
    obtain ⟨v,hv,rfl,_⟩:=h i c hc
    have hi:=hidx v hv
    unfold columnOf; omega
  · intro i j c d hc hd he
    obtain ⟨v,hv,rfl,hi⟩:=h i c hc
    obtain ⟨w,hw,rfl,hj⟩:=h j d hd
    have hh:=hidx v hv
    have hh':=hidx w hw
    have hcol : x.1.idxOf v=x.1.idxOf w := by
      unfold ringColumn columnOf at he
      split at he <;> split at he <;> omega
    have hvw:=idx_of_member_injective v w x.1 (hV.2.2.1 v hv) (hV.2.2.1 w hw) hcol
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega
  · intro i j c d hc hd
    obtain ⟨v,hv,rfl,_⟩:=h i c hc
    obtain ⟨w,hw,rfl,_⟩:=h j d hd
    have hh:=hidx v hv
    have hh':=hidx w hw
    unfold ringColumn columnOf
    split <;> split <;> omega

theorem boundary_even (s : Nat) (hs : 4≤s) (xs : List Nat) : evenColumns (boundaryColumn s xs) := by
  intro i x hx
  obtain ⟨v,_,rfl,_⟩:=boundaryColumn_value s hs xs i x hx
  unfold columnOf; omega

theorem boundary_clear (s : Nat) (hs : 4≤s) (xs : List Nat) : ringFixedClear s (boundaryColumn s xs) := by
  intro j hj
  have hh : j=0∨j=1∨j=2∨j=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> simp [boundaryColumn,requiredIndex] <;> omega

theorem boundary_layout (s : Nat) (xs : List Nat) : ringLayout s (boundaryColumn s xs) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp [boundaryColumn,hi]
  · simp [boundaryColumn,show ¬s<s-1 by omega]
  · intro i hi he; simp [boundaryColumn,show ¬i<s-1 by omega,he]

theorem boundary_live (s : Nat) (hs : 4≤s) (x : BoundaryState) (hV : BoundaryValid s x) :
    living (dataProjection s (encodeBoundary s x))=s := by
  let z:=initialStage (s-1)
  have hc:=initial_stage_consistent (s-1) (by omega)
  have hn : z≠.done := by simp [z,initialStage]
  let a:=dataProjection s (encodeBoundary s x)
  let b:=dataProjection s (encodedStage s z)
  have ha : a.pos.size=s+4 := by simpa [a,dataProjection] using boundary_size s hs x
  have hb : b.pos.size=s+4 := by simpa [b,dataProjection] using encoded_size s hs z
  have he : a.pos.map Option.isSome=b.pos.map Option.isSome := by
    apply Array.ext (by simp [ha,hb])
    intro i hi hj
    have h1 : i<a.pos.size := by simpa using hi
    have h2 : i<b.pos.size := by simpa using hj
    have hA:=boundary_data s hs x hV i
    have hB:=stage_column_pattern s .right z hs hc hn i
    have hAA : a.pos.getD i none=(boundaryColumn s x.1 i).map (fun x=>dataCell s x 3) := by simpa [a] using hA
    have hBB : b.pos.getD i none=(stageColumn s z i).map (fun x=>dataCell s x 3) := by simpa [b] using hB
    have hm : (a.pos.getD i none).isSome=(b.pos.getD i none).isSome := by
      rw [hAA,hBB]; by_cases he:i<s-1 <;> by_cases hf:i=s <;> simp [boundaryColumn,stageColumn,he,hf,show ¬s<s-1 by omega]
    simpa [Array.getD,h1,h2] using hm
  have hh:=congrArg (fun a : Array Bool=>a.toList.countP id) he
  have hLive : living a=living b := by simpa [living,←List.countP_eq_length_filter,List.countP_map,Function.comp_def] using hh
  exact hLive.trans (encoded_data_live s hs z hc hn)

theorem actual_plain_boundary (s : Nat) (hs : 4≤s) (w : String) (k : Int) (r : Bool)
    (x y : BoundaryState) (hX : BoundaryValid s x) (hY : BoundaryValid s y)
    (hK : (w,k)∈plainKinds) (hS : fixedSafeWord x.2 (letters w)=true)
    (hM : modelAtom r (.plain w k) x=some y) :
    committedRun (actualPackA s) (encodeBoundary s x) ((letters w).map rotateDir)=some (encodeBoundary s y) := by
  let f:=boundaryColumn s x.1
  let st:=encodeBoundary s x
  have hV := boundary_column_valid s hs x hX
  have hF := boundary_clear s hs x.1
  have hL := boundary_layout s x.1
  have hP := boundary_data s hs x hX
  have hv := boundary_view s hs x hX.2.2.2.1
  have hO := boundary_owner s hs x hX
  have hsize := boundary_size s hs x
  have hLive : 4≤living (dataProjection s st) := by rw [boundary_live s hs x hX]; exact hs
  have hR : PlainReady s (letters w) f (fixedView s st) := by
    rw [show fixedView s st=x.2 from hv]
    exact fixed_safe_ready s hs _ f x.2 hV (boundary_even s hs x.1) (valid_plain_pairs w k hK) hS
  obtain ⟨t,ht,hFt,hPt,hOt,hbt,hst,hLt⟩:=actual_plain_word s hs (letters w) f st hV hF hL hP hO hX.2.2.2.2.1 hsize hLive hR
  unfold modelAtom atomicFixed atomFixedRed atomRing at hM
  cases he : fixedWord x.2 (letters w) with
  | none=>simp [he] at hM
  | some u =>
    simp [he] at hM
    subst y
    have hpf : fixedView s t=u := by rw [show fixedView s st=x.2 from hv,he] at hFt; exact (Option.some.inj hFt).symm
    have hpc:=plainColumns_boundary s w k hK x.1 hs hX.1 hX.2.1 hX.2.2.1
    change ringPattern s .right (plainColumns s (letters w) (boundaryColumn s x.1)) 0 t at hPt
    rw [hpc] at hPt
    have hPY:=boundary_data s hs (slotShift k x.1,u) hY
    have hD : (dataProjection s t).pos=(dataProjection s (encodeBoundary s (slotShift k x.1,u))).pos := by
      apply Array.ext (by simp [dataProjection,hst,boundary_size s hs])
      intro i hi hj
      have hh := (hPt i).trans (hPY i).symm
      simpa [Array.getD,hi,hj] using hh
    have heq:=actual_view_ext s hs t (encodeBoundary s (slotShift k x.1,u)) hOt (boundary_owner s hs _ hY)
      (hst.trans (boundary_size s hs _).symm) hD (hpf.trans (boundary_view s hs _ hY.2.2.2.1).symm)
    exact ht.trans (congrArg some heq)
end Bobbies
