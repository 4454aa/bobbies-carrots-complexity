import Bobbies.EndToEnd

namespace Bobbies

local instance : LawfulBEq Dir where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

-- Physical tape coordinates, including its one-cell wall border.  An
-- exterior room cannot occupy any cell read from an open tape cell.
def tapePoint (s x y : Nat) : Point := (tapeOffset s+(x:Int),y)

theorem tape_point_valid (s x y : Nat) (hx : x≤2*s+2) (hy : y<25) :
    packIndex (tapePoint s x y)<(actualPackA s).grid.size := by
  simp [packIndex,tapePoint,tapeOffset,actual_grid_size,packHeight]
  omega

theorem tape_point_inverse (s x y : Nat) (hx : x≤2*s+2) (hy : y<25) :
    packPoint (packIndex (tapePoint s x y))=tapePoint s x y := by
  apply pack_point_index _ _ hy
  simp [tapePoint,tapeOffset]; omega

theorem tape_point_raw (s x y : Nat) (hs : 4≤s) (hx : x≤2*s+2) (hy : y≤6)
    (h : tapeOpen s (x:Int) y) :
    (actualPackA s).grid.getD (packIndex (tapePoint s x y)) '#' = rotateTile (tapeChar s x y) := by
  have hp : packedTape s (tapePoint s x y) := by
    change tapeOpen s (tapeOffset s+(x:Int)-tapeOffset s) y
    rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega]
    exact h
  have hraw : packedTapeChar s (tapePoint s x y)=tapeChar s x y := by
    simp [packedTapeChar,tapePoint,show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega,hy,show (x:Int)≤2*(s:Int)+2 by omega]
  rw [actual_pack_char _ _ (tape_point_valid _ _ _ hx (by omega)),tape_point_inverse _ _ _ hx (by omega),
    actual_packed_tape_tile _ _ hs hp,hraw]

-- This is the exact one-read version of the projection, allowing a wall
-- in the comparison window. Such a wall cannot contain another room.
theorem tape_probe_raw (s x y u v : Nat) (hs : 4≤s) (hu : u≤2*s+2) (hv : v≤6)
    (h : tapeOpen s (x:Int) y) (hn : tapePoint s u v∈withBoundary (tapePoint s x y)) :
    (actualPackA s).grid.getD (packIndex (tapePoint s u v)) '#' = rotateTile (tapeChar s u v) := by
  by_cases hp : tapeOpen s (u:Int) v
  · exact tape_point_raw _ _ _ hs hu hv hp
  · have hc : tapeChar s u v='#' := by
      by_cases hne : tapeChar s u v='#'
      · exact hne
      · exact False.elim (hp ((tape_char_support s u v hs hu hv).mp hne))
    have hpt : packedTape s (tapePoint s x y) := by
      change tapeOpen s (tapeOffset s+(x:Int)-tapeOffset s) y
      rw [show tapeOffset s+(x:Int)-tapeOffset s=(x:Int) by omega]
      exact h
    have hmem : tapePoint s u v∉fixedRooms.flatten := by
      intro hm
      exact no_collision_all_sizes s hs _ (List.mem_flatMap.mpr ⟨_,hm,boundary_symm _ _ hn⟩) hpt
    have hraw : packedTapeChar s (tapePoint s u v)=tapeChar s u v := by
      simp [packedTapeChar,tapePoint,show tapeOffset s+(u:Int)-tapeOffset s=(u:Int) by omega,hv,show (u:Int)≤2*(s:Int)+2 by omega]
    rw [actual_pack_char _ _ (tape_point_valid _ _ _ hu (by omega)),tape_point_inverse _ _ _ hu (by omega)]
    simp [packedChar,hraw,hc,fixed_char_wall _ hmem]

-- The two fixed guard rooms and the controller can be removed from the
-- map for a data phase while leaving ALL rabbit records, red, gate bits,
-- target count and serial priority untouched. This includes wall probes
-- beyond the standalone tape rectangle, rather than assuming that every
-- probe lands inside its open cells.
def isolatedTapeBoard (s : Nat) : Board :=
  {actualPackA s with grid := (Array.ofFn (n:=25*packHeight s)
    (fun i=>rotateTile (packedTapeChar s (packPoint i.val))))}

theorem tape_boundary_raw (s : Nat) (hs : 4≤s) (p q : Point)
    (hp : packedTape s p) (hq : q∈withBoundary p) :
    packedChar s q=packedTapeChar s q := by
  by_cases ht : packedTapeChar s q='#'
  · have hmem : q∉fixedRooms.flatten := by
      intro h
      exact no_collision_all_sizes s hs p (List.mem_flatMap.mpr ⟨q,h,boundary_symm _ _ hq⟩) hp
    simp [packedChar,ht,fixed_char_wall _ hmem]
  · simp [packedChar,ht]

theorem isolatedTape_size (s : Nat) : (isolatedTapeBoard s).grid.size=(actualPackA s).grid.size := by
  simp [isolatedTapeBoard,actual_grid_size]

theorem isolatedTape_neighbor (s p : Nat) (d : Dir) :
    (isolatedTapeBoard s).neighbor p d=(actualPackA s).neighbor p d := by
  unfold Board.neighbor
  rw [isolatedTape_size]
  rfl

theorem isolatedTape_tile (s : Nat) (hs : 4≤s) (st : State) (p q : Nat)
    (hp : packedTape s (packPoint p)) (hq : packPoint q∈withBoundary (packPoint p))
    (hv : q<(actualPackA s).grid.size) :
    (isolatedTapeBoard s).tile st q=(actualPackA s).tile st q := by
  have hraw : (isolatedTapeBoard s).grid.getD q '#'=(actualPackA s).grid.getD q '#' := by
    rw [actual_pack_char s q hv,tape_boundary_raw s hs _ _ hp hq]
    have hh : q<25*packHeight s := by simpa [actual_grid_size] using hv
    simp [isolatedTapeBoard,Array.getD,hh]
  have hg : (isolatedTapeBoard s).gates=(actualPackA s).gates := rfl
  simp only [Board.tile,hraw,hg]

theorem actual_tape_micro_equal (s : Nat) (hs : 4≤s) (st : State) (i : Nat) (d : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i) :
    micro (actualPackA s) st i d=micro (isolatedTapeBoard s) st i d := by
  cases hp : st.pos.getD i none with
  | none => rw [micro_no_entity _ _ _ _ hp,micro_no_entity _ _ _ _ hp]
  | some p =>
    have ht:=hR p hp
    cases hn : (actualPackA s).neighbor p d with
    | none => rw [micro_no_neighbor _ _ _ _ _ hp hn,micro_no_neighbor _ _ _ _ _ hp ((isolatedTape_neighbor s p d).trans hn)]
    | some q =>
      have hni := (isolatedTape_neighbor s p d).trans hn
      have hsrc:=neighbor_source hn
      have htrg:=pack_neighbor_valid s p q d hn
      have hsrcB : packPoint p∈withBoundary (packPoint p) := by simp [withBoundary]
      exact micro_equal_probe _ _ _ _ _ _ _ hp hn hni
        (isolatedTape_tile s hs st p p ht hsrcB hsrc).symm
        (isolatedTape_tile s hs st p q ht (pack_neighbor_boundary s p q d hn) htrg).symm rfl

theorem actual_tape_phase_equal (s : Nat) (hs : 4≤s) (st : State) (i k : Nat)
    (d : Dir) (seen : List Mark) (hR : Located (fun p=>packedTape s (packPoint p)) st i) :
    phase (actualPackA s) i k seen st d=phase (isolatedTapeBoard s) i k seen st d := by
  induction k generalizing st d seen with
  | zero => rfl
  | succ k ih =>
    simp only [phase]
    split
    · rfl
    · rw [←actual_tape_micro_equal s hs st i d hR]
      cases hm : micro (actualPackA s) st i d with
      | none => rfl
      | some p =>
        obtain ⟨t,e⟩:=p
        cases e with
        | none => rfl
        | some e =>
          have hlose : lost (actualPackA s) t=lost (isolatedTapeBoard s) t := rfl
          change (if lost (actualPackA s) t then some t else phase (actualPackA s) i k (mark st i d::seen) t e) =
            (if lost (isolatedTapeBoard s) t then some t else phase (isolatedTapeBoard s) i k (mark st i d::seen) t e)
          rw [←hlose]
          split
          · rfl
          · exact ih t e _ (micro_located _ _ (packed_tape_closed s hs) hR hm)

-- The direction and tile rotation preserve every primitive probe used by
-- the original engine, including the two colored one-way door symbols.
theorem rotate_permits (c : Char) (d : Dir) :
    permits (rotateTile c) (rotateDir d)=permits c d := by
  unfold rotateTile
  split <;> cases d <;> simp_all [permits,rotateDir] <;> decide

theorem rotate_belt (c : Char) :
    belt (rotateTile c)=(belt c).map rotateDir := by
  unfold rotateTile
  split <;> simp_all [belt,rotateDir]

theorem rotate_rot (c : Char) : rotateTile (rot c)=rot (rotateTile c) := by
  by_cases h1 : c='^'; · simp [h1,rotateTile,rot]
  by_cases h2 : c='v'; · simp [h2,rotateTile,rot]
  by_cases h3 : c='<'; · simp [h3,rotateTile,rot]
  by_cases h4 : c='>'; · simp [h4,rotateTile,rot]
  by_cases h5 : c='-'; · simp [h5,rotateTile,rot]
  by_cases h6 : c='|'; · simp [h6,rotateTile,rot]
  by_cases h7 : c='R'; · simp [h7,rotateTile,rot]
  by_cases h8 : c='r'; · simp [h8,rotateTile,rot]
  simp [rotateTile,rot,h1,h2,h3,h4,h5,h6,h7,h8]

-- No departure gate belongs to the data tape. Hence ALL relative gate
-- bits are invariants of a data phase, even if it encounters R switches.
theorem actual_gates_fixed :
    ((actualPackA 4).gates.map packPoint).all (fun p=>decide (p∈fixedRooms.flatten))=true := by native_decide

theorem actual_tape_gate_excluded (s p g : Nat) (hs : 4≤s)
    (hp : packedTape s (packPoint p)) (hg : g<(actualPackA s).gates.length) :
    (actualPackA s).gates.idxOf p≠g := by
  intro he
  have hi : (actualPackA s).gates.idxOf p<(actualPackA s).gates.length := he.symm ▸ hg
  have hm : p∈(actualPackA s).gates := by
    by_cases hn : p∈(actualPackA s).gates
    · exact hn
    · rw [List.idxOf_eq_length hn] at hi; omega
  have hmg : packPoint p∈(actualPackA 4).gates.map packPoint :=
    List.mem_map.mpr ⟨p,hm,rfl⟩
  have hf : packPoint p∈fixedRooms.flatten := of_decide_eq_true (List.all_eq_true.mp actual_gates_fixed _ hmg)
  exact no_collision_all_sizes s hs _ (List.mem_flatMap.mpr ⟨_,hf,by simp [withBoundary]⟩) hp

theorem actual_tape_relative_phase (s : Nat) (hs : 4≤s) (st t : State) (i k : Nat)
    (seen : List Mark) (d : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i)
    (hp : phase (actualPackA s) i k seen st d=some t) :
    ∀ g, g<(actualPackA s).gates.length → relativeGate t g=relativeGate st g := by
  intro g hg
  exact relativeGate_phase _ _ (packed_tape_closed s hs) g hg
    (fun p h=>actual_tape_gate_excluded s p g hs h hg) i k seen st t d hR hp

theorem actual_tape_mark_projection (s : Nat) (hs : 4≤s) (st t : State) (i k : Nat)
    (seen : List Mark) (d e : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i)
    (hb : st.turn<16)
    (hp : phase (actualPackA s) i k seen st d=some t) :
    mark st i d=mark t i e ↔ st.pos.getD i none=t.pos.getD i none ∧ d=e ∧ st.red=t.red := by
  have hg : 2^(actualPackA s).gates.length=16 := rfl
  have hb' : st.turn<2^(actualPackA s).gates.length := by rwa [hg]
  have ht:=phase_turn_bound _ _ _ _ _ _ _ hb' hp
  have hrel:=actual_tape_relative_phase s hs st t i k seen d hR hp
  have he:=localMark_exact (actualPackA s) st t i d e (fun _=>False) hb' ht
    (fun g hg _=>(hrel g hg).symm)
  simpa using he

-- Projection preserves serial index, rather than sorting or removing the
-- guard records (the sentinel's priority relative to them matters).
def dataDecode (s p : Nat) : Nat :=
  dataCell s ((packPoint p).1-tapeOffset s).toNat (packPoint p).2

def dataProjection (s : Nat) (st : State) : State :=
  ⟨st.pos.map (fun p=>p.bind (fun q=>if packedTape s (packPoint q) then some (dataDecode s q) else none)),st.red,0⟩

theorem data_decode_injective (s p q : Nat) (hs : 4≤s) (hp : packedTape s (packPoint p))
    (hq : packedTape s (packPoint q)) (he : dataDecode s p=dataDecode s q) : p=q := by
  have hx : ∀ a, packedTape s (packPoint a) →
      0≤(packPoint a).1-tapeOffset s ∧ (packPoint a).1-tapeOffset s≤2*(s:Int)+2 := by
    intro a h
    unfold packedTape tapeOpen at h
    dsimp only at h
    unfold tapeOffset
    omega
  obtain ⟨hp1,hp2⟩:=hx p hp
  obtain ⟨hq1,hq2⟩:=hx q hq
  have hpW : ((packPoint p).1-tapeOffset s).toNat<dataWidth s := by unfold dataWidth; omega
  have hqW : ((packPoint q).1-tapeOffset s).toNat<dataWidth s := by unfold dataWidth; omega
  have hc:=congrArg (fun x=>x%dataWidth s) he
  have hr:=congrArg (fun x=>x/dataWidth s) he
  dsimp [dataDecode] at hc hr
  rw [data_cell_col _ _ _ hpW,data_cell_col _ _ _ hqW] at hc
  rw [data_cell_row _ _ _ hpW,data_cell_row _ _ _ hqW] at hr
  have hpt : packPoint p=packPoint q := by
    apply Prod.ext
    · omega
    · exact hr
  have hpack:=congrArg packIndex hpt
  rwa [pack_index_point,pack_index_point] at hpack

theorem data_projection_contains (s : Nat) (hs : 4≤s) (st : State) (p : Nat)
    (hp : packedTape s (packPoint p)) :
    (dataProjection s st).pos.contains (some (dataDecode s p))=st.pos.contains (some p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dataProjection,Array.contains_iff_mem,Array.mem_map]
  constructor
  · rintro ⟨q,hq,h⟩
    cases q with
    | none => simp at h
    | some q =>
      by_cases ht : packedTape s (packPoint q)
      · simp [ht] at h
        have he:=data_decode_injective s q p hs ht hp h
        simpa [he] using hq
      · simp [ht] at h
  · intro h
    exact ⟨some p,h,by simp [hp]⟩

-- Decode all actual open tape points, including the wrap conveyors.
theorem data_coordinates (s p : Nat) (hs : 4≤s) (hp : packedTape s (packPoint p)) :
    ∃ x y : Nat, x≤2*s+2 ∧ y≤6 ∧ tapeOpen s (x:Int) y ∧
      p=packIndex (tapePoint s x y) ∧ dataDecode s p=dataCell s x y := by
  let x:=((packPoint p).1-tapeOffset s).toNat
  let y:=(packPoint p).2
  have hb : 0≤(packPoint p).1-tapeOffset s ∧
      (packPoint p).1-tapeOffset s≤2*(s:Int)+2 ∧ y≤6 := by
    unfold packedTape tapeOpen at hp
    dsimp only at hp
    unfold tapeOffset y
    omega
  have hx : (x:Int)=(packPoint p).1-tapeOffset s := Int.toNat_of_nonneg hb.1
  have hpt : tapePoint s x y=packPoint p := by
    apply Prod.ext
    · simp only [tapePoint,hx]; omega
    · rfl
  refine ⟨x,y,by omega,hb.2.2,?_,?_,rfl⟩
  · rw [hx]
    exact hp
  · rw [hpt,pack_index_point]

theorem rotate_tile_read (c : Char) (red : Bool) :
    (if rotateTile c == 'R' || rotateTile c == 'r' then (if red then rot (rotateTile c) else rotateTile c)
      else if rotateTile c == '@' then ' ' else rotateTile c) =
    rotateTile (if c == 'R' || c == 'r' then (if red then rot c else c) else if c == '@' then ' ' else c) := by
  unfold rotateTile
  split <;> cases red <;> simp_all [rot,rotateTile]
  all_goals by_cases hR : c='R' <;> by_cases hr : c='r' <;> by_cases ha : c='@' <;> simp_all [rot,rotateTile]

theorem actual_data_tile (s p : Nat) (hs : 4≤s) (st : State) (hp : packedTape s (packPoint p)) :
    (actualPackA s).tile st p=rotateTile ((tapeBoard s).tile (dataProjection s st) (dataDecode s p)) := by
  obtain ⟨x,y,hx,hy,hopen,hp',hd⟩:=data_coordinates s p hs hp
  have hidx : ¬(actualPackA s).gates.idxOf p<(actualPackA s).gates.length := by
    intro h
    exact actual_tape_gate_excluded s p _ hs hp h rfl
  have hraw : (actualPackA s).grid.getD p '#'=rotateTile (tapeChar s x y) := by
    rw [hp']; exact tape_point_raw s x y hs hx hy hopen
  have hl := data_cell_grid s x y (by unfold dataWidth; omega) (by omega)
  simp only [Board.tile,hidx,if_false,hraw,hd,hl,dataProjection]
  change _ = rotateTile (if (tapeChar s x y == 'R' || tapeChar s x y == 'r') then
      (if st.red then rot (tapeChar s x y) else tapeChar s x y)
      else if tapeChar s x y == '@' then ' ' else tapeChar s x y)
  exact rotate_tile_read _ _

-- Exact oriented neighbor coordinate, not merely the undirected boundary.
theorem actual_neighbor_coord (s p q : Nat) (d : Dir)
    (h : (actualPackA s).neighbor p (rotateDir d)=some q) :
    pointNext (packPoint p) d=some (packPoint q) := by
  have hi:=neighbor_source h
  rw [actual_grid_size] at hi
  have hn : ¬25*packHeight s≤p := by omega
  simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hn] at h
  cases d <;> simp [rotateDir] at h <;> obtain ⟨hd,rfl⟩:=h
  all_goals simp [pointNext,packPoint,hd] <;> omega

theorem actual_data_neighbor (s p q : Nat) (hs : 4≤s) (d : Dir)
    (hp : packedTape s (packPoint p)) (hq : packedTape s (packPoint q)) :
    (actualPackA s).neighbor p (rotateDir d)=some q ↔
      (tapeBoard s).neighbor (dataDecode s p) d=some (dataDecode s q) := by
  obtain ⟨x,y,hx,hy,hpx,hep,hdp⟩:=data_coordinates s p hs hp
  obtain ⟨u,v,hu,hv,hqx,heq,hdq⟩:=data_coordinates s q hs hq
  have pp : packPoint p=tapePoint s x y := by rw [hep,tape_point_inverse _ _ _ hx (by omega)]
  have pq : packPoint q=tapePoint s u v := by rw [heq,tape_point_inverse _ _ _ hu (by omega)]
  rw [hdp,hdq,data_neighbor s x y (by unfold dataWidth; omega) (by omega)]
  constructor
  · intro h
    have hc:=actual_neighbor_coord s p q d h
    rw [pp,pq] at hc
    cases d <;> simp [pointNext,tapePoint,dataWidth] at hc ⊢
    all_goals constructor
    all_goals first | omega | (congr 1 <;> omega)
  · intro h
    have hl : (pointNext (packPoint p) d)=some (packPoint q) := by
      rw [pp,pq]
      have hh : x<dataWidth s := by unfold dataWidth; omega
      have hu' : u<dataWidth s := by unfold dataWidth; omega
      cases d <;> simp [dataWidth] at h <;> obtain ⟨hb,h⟩:=h
      all_goals have hcol:=congrArg (fun z=>z%dataWidth s) h
      all_goals have hrow:=congrArg (fun z=>z/dataWidth s) h
      all_goals dsimp at hcol hrow
      all_goals repeat' rw [data_cell_col _ _ _ (by unfold dataWidth; omega)] at hcol
      all_goals repeat' rw [data_cell_row _ _ _ (by unfold dataWidth; omega)] at hrow
      all_goals simp [pointNext,tapePoint,hcol,hrow] <;> omega
    have hb : (pointNext (packPoint p) d).all (fun r => decide (r.1≤80 ∧ packIndex r<(actualPackA s).grid.size)) := by
      rw [hl,pq]
      simp only [Option.all_some,decide_eq_true_eq]
      refine ⟨?_,tape_point_valid s u v hu (by omega)⟩
      simp [tapePoint,tapeOffset]; omega
    have hvalid : p<(actualPackA s).grid.size := by rw [hep]; exact tape_point_valid _ _ _ hx (by omega)
    rw [actual_neighbor_point s p _ d hvalid rfl hb,hl]
    simp [pack_index_point]

-- The dummy chart goal at row 9 cannot be reached from the real tape.
-- Every nonwall target of one local probe has an actual physical point.
theorem local_neighbor_open (s p r : Nat) (hs : 4≤s) (st : State) (d : Dir)
    (hp : packedTape s (packPoint p))
    (hn : (tapeBoard s).neighbor (dataDecode s p) d=some r)
    (hw : (tapeBoard s).tile st r≠'#') :
    ∃ q, packedTape s (packPoint q) ∧ dataDecode s q=r := by
  obtain ⟨x,y,hx,hy,hopen,hep,hd⟩:=data_coordinates s p hs hp
  rw [hd,data_neighbor s x y (by unfold dataWidth; omega) (by omega)] at hn
  have hy' : r/dataWidth s≤7 := by
    cases d <;> simp [dataWidth] at hn <;> obtain ⟨hb,rfl⟩:=hn
    all_goals rw [data_cell_row _ _ _ (by unfold dataWidth; omega)]
    all_goals omega
  let u:=r%dataWidth s
  let v:=r/dataWidth s
  have hu : u≤2*s+2 := by have h:=Nat.mod_lt r (data_width_pos s); unfold u dataWidth at *; omega
  have he : r=dataCell s u v := by simp [dataCell,u,v,Nat.mod_add_div]
  have hg := data_cell_grid s u v (by unfold dataWidth; omega) (by omega)
  have hv : v≤6 := by
    by_cases hv : v≤6
    · exact hv
    · have hv7 : v=7 := by unfold v; omega
      have he' : (tapeBoard s).grid.getD r '#'='#' := by rw [he,hg,hv7]; simp [tapeChar]
      exact False.elim (hw (wall_static (Or.inl rfl) he'))
  have ht : tapeChar s u v≠'#' := by
    intro h
    have he' : (tapeBoard s).grid.getD r '#'='#' := by rw [he,hg,h]
    exact hw (wall_static (Or.inl rfl) he')
  have hto:=(tape_char_support s u v hs hu hv).mp ht
  let q:=packIndex (tapePoint s u v)
  have hqP : packPoint q=tapePoint s u v := tape_point_inverse _ _ _ hu (by omega)
  refine ⟨q,?_,?_⟩
  · rw [hqP]
    change tapeOpen s (tapeOffset s+(u:Int)-tapeOffset s) v
    rw [show tapeOffset s+(u:Int)-tapeOffset s=(u:Int) by omega]
    exact hto
  · unfold dataDecode
    rw [hqP]
    simp only [tapePoint,show tapeOffset s+(u:Int)-tapeOffset s=(u:Int) by omega,Int.toNat_ofNat]
    exact he.symm

def unrotateDir : Dir→Dir
  | .up=>.right | .down=>.left | .left=>.up | .right=>.down

@[simp] theorem unrotate_rotate (d : Dir) : unrotateDir (rotateDir d)=d := by cases d <;> rfl

def projectedPos (s : Nat) (p : Option Nat) : Option Nat :=
  p.bind (fun q=>if packedTape s (packPoint q) then some (dataDecode s q) else none)

theorem data_projection_lookup (s : Nat) (st : State) (i : Nat) :
    (dataProjection s st).pos.getD i none=projectedPos s (st.pos.getD i none) := by
  have h : ∀ (a : Array (Option Nat)) j, a.getD j none=a[j]?.getD none := by
    intro a j; simp [Array.getD_getElem?]
  rw [h,h]
  simp only [dataProjection,Array.getElem?_map,projectedPos]
  cases st.pos[i]? <;> rfl

theorem data_projection_update (s : Nat) (st : State) (i : Nat) (v : Option Nat) (r : Bool) (g : Nat) :
    dataProjection s ⟨st.pos.set! i v,r,g⟩=
    ⟨(dataProjection s st).pos.set! i (projectedPos s v),r,0⟩ := by
  simp [dataProjection,projectedPos,Array.set!]

theorem rotate_probe_tests (c : Char) :
    (rotateTile c=='#')=(c=='#') ∧ (rotateTile c=='.')=(c=='.') ∧
    (rotateTile c=='X')=(c=='X') ∧ (rotateTile c=='R')=(c=='R') := by
  unfold rotateTile
  split <;> simp_all

def projectMicro (s : Nat) (t : State×Option Dir) :=
  (dataProjection s t.1,t.2.map unrotateDir)

theorem actual_data_micro_open (s p q i : Nat) (hs : 4≤s) (st : State) (d : Dir)
    (hp : packedTape s (packPoint p)) (hq : packedTape s (packPoint q))
    (hpos : st.pos.getD i none=some p) (hn : (actualPackA s).neighbor p (rotateDir d)=some q) :
    (micro (actualPackA s) st i (rotateDir d)).map (projectMicro s) =
      micro (tapeBoard s) (dataProjection s st) i d := by
  have hn' := (actual_data_neighbor s p q hs d hp hq).mp hn
  have hpos' : (dataProjection s st).pos.getD i none=some (dataDecode s p) := by
    rw [data_projection_lookup,hpos]; simp [projectedPos,hp]
  have ht1:=actual_data_tile s p hs st hp
  have ht2:=actual_data_tile s q hs st hq
  have hidx : ¬(actualPackA s).gates.idxOf p<(actualPackA s).gates.length := by
    intro h; exact actual_tape_gate_excluded s p _ hs hp h rfl
  have ht:=rotate_probe_tests ((tapeBoard s).tile (dataProjection s st) (dataDecode s q))
  simp only [micro,hpos,hpos',hn,hn',Option.bind_eq_bind,Option.some_bind,ht1,ht2,
    ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,rotate_permits,data_projection_contains s hs st q hq,hidx,if_false]
  split
  · rfl
  · split
    · simp [projectMicro,data_projection_update,projectedPos,dataProjection,Array.set!,show (tapeBoard s).gates=[] from rfl]
    · simp [projectMicro,data_projection_update,projectedPos,hq,rotate_belt,Option.map_map,Function.comp_def,dataProjection]
      split <;> simp_all [show (tapeBoard s).gates=[] from rfl] <;> rfl

theorem actual_data_micro_projection (s i : Nat) (hs : 4≤s) (st : State) (d : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i) :
    (micro (actualPackA s) st i (rotateDir d)).map (projectMicro s)=
      micro (tapeBoard s) (dataProjection s st) i d := by
  cases hpos : st.pos.getD i none with
  | none =>
    have hl : (dataProjection s st).pos.getD i none=none := by rw [data_projection_lookup,hpos]; rfl
    rw [micro_no_entity _ _ _ _ hpos,micro_no_entity _ _ _ _ hl]; rfl
  | some p =>
    have hp:=hR p hpos
    have hpos' : (dataProjection s st).pos.getD i none=some (dataDecode s p) := by
      rw [data_projection_lookup,hpos]; simp [projectedPos,hp]
    have localBlock : (∀ q, (actualPackA s).neighbor p (rotateDir d)=some q → ¬packedTape s (packPoint q)) →
      micro (tapeBoard s) (dataProjection s st) i d=none := by
      intro hb
      cases hl : (tapeBoard s).neighbor (dataDecode s p) d with
      | none => exact micro_no_neighbor _ _ _ _ _ hpos' hl
      | some r =>
        by_cases hw : (tapeBoard s).tile (dataProjection s st) r='#'
        · exact micro_wall_neighbor _ _ _ _ _ _ hpos' hl hw
        · obtain ⟨q,hq,hr⟩:=local_neighbor_open s p r hs (dataProjection s st) d hp hl hw
          have hn:=(actual_data_neighbor s p q hs d hp hq).mpr (hr.symm ▸ hl)
          exact False.elim (hb q hn hq)
    cases hn : (actualPackA s).neighbor p (rotateDir d) with
    | none =>
      rw [micro_no_neighbor _ _ _ _ _ hpos hn,localBlock (by intro q h; rw [hn] at h; contradiction)]; rfl
    | some q =>
      by_cases hq : packedTape s (packPoint q)
      · exact actual_data_micro_open s p q i hs st d hp hq hpos hn
      · have hb : ∀ r, (actualPackA s).neighbor p (rotateDir d)=some r → ¬packedTape s (packPoint r) := by
          intro r hr; rw [hn] at hr; obtain rfl:=Option.some.inj hr; exact hq
        rw [localBlock hb]
        by_cases hw : (actualPackA s).tile st q='#'
        · rw [micro_wall_neighbor _ _ _ _ _ _ hpos hn hw]; rfl
        · by_cases hd : (actualPackA s).tile st q='.'
          · simp [micro,hpos,hn,hd]
          · exact False.elim (hq (packed_tape_closed s hs st p q (rotateDir d) hp hn hw hd))

def projectDataMark (s : Nat) (m : Mark) : Mark :=
  (projectedPos s m.1,unrotateDir m.2.1,m.2.2.1,0)

def goodDataMark (s : Nat) (st : State) (m : Mark) : Prop :=
  (∀ p, m.1=some p → packedTape s (packPoint p)) ∧ m.2.2.2<16 ∧
  (∀ g, g<4 → (m.2.2.2.testBit g ^^ m.2.2.1)=relativeGate st g)

theorem rotate_unrotate (d : Dir) : rotateDir (unrotateDir d)=d := by cases d <;> rfl

theorem project_mark_eq (s : Nat) (st : State) (i : Nat) (d : Dir) :
    projectDataMark s (mark st i (rotateDir d))=mark (dataProjection s st) i d := by
  unfold projectDataMark mark
  rw [data_projection_lookup]
  simp only [unrotate_rotate]
  rfl

theorem good_current_data_mark (s : Nat) (st : State) (i : Nat) (d : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i) (hb : st.turn<16) :
    goodDataMark s st (mark st i d) := ⟨hR,hb,fun _ _=>rfl⟩

theorem good_data_mark_injective (s : Nat) (hs : 4≤s) (st : State) (a b : Mark)
    (ha : goodDataMark s st a) (hb : goodDataMark s st b)
    (he : projectDataMark s a=projectDataMark s b) : a=b := by
  obtain ⟨ap,ad,ar,aturn⟩:=a
  obtain ⟨bp,bd,br,bturn⟩:=b
  simp only [projectDataMark,Prod.mk.injEq] at he
  obtain ⟨hpos,hdir,hred,_⟩:=he
  have hd : ad=bd := by
    have h:=congrArg rotateDir hdir
    simpa [rotate_unrotate] using h
  have hp : ap=bp := by
    cases ap <;> cases bp <;> simp_all [goodDataMark,projectedPos]
    exact data_decode_injective s _ _ hs ha.1 hb.1 hpos
  have hturn : aturn=bturn := by
    apply gateVector_ext (actualPackA s) (⟨#[],ar,aturn⟩:State) (⟨#[],br,bturn⟩:State)
    · exact ha.2.1
    · exact hb.2.1
    · exact hred
    · intro g hg
      exact (ha.2.2 g hg).trans (hb.2.2 g hg).symm
  simp [hp,hd,hred,hturn]

theorem data_mark_contains (s : Nat) (hs : 4≤s) (st : State) (m : Mark) (seen : List Mark)
    (hm : goodDataMark s st m) (hS : ∀ n∈seen,goodDataMark s st n) :
    (seen.map (projectDataMark s)).contains (projectDataMark s m)=seen.contains m := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨n,hn,he⟩
    rw [←good_data_mark_injective s hs st n m (hS n hn) hm he]
    exact hn
  · intro h; exact ⟨m,h,rfl⟩

-- Full physical phase projection. The visited-data coordinates, input
-- directions and red bit are mapped; no other room's gate is discarded
-- from the original execution. The two loss tests agree whenever no
-- loss has occurred on entry, since a continuing conveyor move is alive.
theorem actual_data_phase_projection (s i k : Nat) (hs : 4≤s) (st : State) (d : Dir)
    (seen : List Mark) (hR : Located (fun p=>packedTape s (packPoint p)) st i)
    (hi : i<st.pos.size) (hb : st.turn<16)
    (hA : lost (actualPackA s) st=false) (hL : lost (tapeBoard s) (dataProjection s st)=false)
    (hS : ∀ m∈seen,goodDataMark s st m) :
    (phase (actualPackA s) i k seen st (rotateDir d)).map (dataProjection s)=
      phase (tapeBoard s) i k (seen.map (projectDataMark s)) (dataProjection s st) d := by
  induction k generalizing st d seen with
  | zero => rfl
  | succ k ih =>
    have hm:=good_current_data_mark s st i (rotateDir d) hR hb
    have hc:=data_mark_contains s hs st _ seen hm hS
    rw [project_mark_eq s st i d] at hc
    simp only [phase,hc]
    split
    · rfl
    · have hμ:=actual_data_micro_projection s i hs st d hR
      rw [←hμ]
      cases he : micro (actualPackA s) st i (rotateDir d) with
      | none => rfl
      | some p =>
        obtain ⟨t,e⟩:=p
        cases e with
        | none => rfl
        | some e =>
          have hl : micro (tapeBoard s) (dataProjection s st) i d=
              some (dataProjection s t,some (unrotateDir e)) := by rw [←hμ,he]; rfl
          have hiL : i<(dataProjection s st).pos.size := by simpa [dataProjection] using hi
          have hAl : lost (actualPackA s) t=false := by
            have hli:=living_micro_continue hi he
            simpa [lost,hli] using hA
          have hLl : lost (tapeBoard s) (dataProjection s t)=false := by
            have hli:=living_micro_continue hiL hl
            simpa [lost,hli] using hL
          have hR' := micro_located _ _ (packed_tape_closed s hs) hR he
          have hi' : i<t.pos.size := by rw [micro_size he]; exact hi
          have hb' : t.turn<16 := micro_turn_bound _ _ _ _ _ _ hb he
          have hr : ∀ g, g<4 → relativeGate t g=relativeGate st g := by
            intro g hg
            have h := relativeGate_micro (actualPackA s) st t i (rotateDir d) (some e) g hg he
            cases hp : st.pos.getD i none with
            | none => simpa [hp] using h
            | some p =>
              have hx:=actual_tape_gate_excluded s p g hs (hR p hp) hg
              simpa [hp,hx] using h
          have hS' : ∀ m∈mark st i (rotateDir d)::seen,goodDataMark s t m := by
            intro m hh
            have ha : goodDataMark s st m := by
              rcases List.mem_cons.mp hh with heq|heq
              · subst m; exact hm
              · exact hS m heq
            exact ⟨ha.1,ha.2.1,fun g hg=>(ha.2.2 g hg).trans (hr g hg).symm⟩
          change (if lost (actualPackA s) t then some t else phase (actualPackA s) i k
            (mark st i (rotateDir d)::seen) t e).map (dataProjection s) =
            (if lost (tapeBoard s) (dataProjection s t) then some (dataProjection s t) else
              phase (tapeBoard s) i k (mark (dataProjection s st) i d::seen.map (projectDataMark s))
                (dataProjection s t) (unrotateDir e))
          simp only [hAl,hLl,Bool.false_eq_true,if_false]
          rw [←project_mark_eq s st i d,←List.map_cons]
          simpa [rotate_unrotate] using ih t (unrotateDir e) _ hR' hi' hb' hAl hLl hS'

-- The local chart result determines the physical data phase completely:
-- position decoded at the original index, all other records unchanged,
-- and the original relative gate vector unchanged. No guessed flag or
-- arbitrary reconstruction of the serial state is needed.
theorem actual_data_phase_result (s i k : Nat) (hs : 4≤s) (st u : State) (d : Dir)
    (hR : Located (fun p=>packedTape s (packPoint p)) st i)
    (hi : i<st.pos.size) (hb : st.turn<16)
    (hA : lost (actualPackA s) st=false) (hL : lost (tapeBoard s) (dataProjection s st)=false)
    (h : phase (tapeBoard s) i k [] (dataProjection s st) d=some u) :
    ∃ t, phase (actualPackA s) i k [] st (rotateDir d)=some t ∧
      dataProjection s t=u ∧ (∀ j, j≠i → t.pos.getD j none=st.pos.getD j none) ∧
      (∀ g, g<4 → relativeGate t g=relativeGate st g) := by
  have hp:=actual_data_phase_projection s i k hs st d [] hR hi hb hA hL (by simp)
  simp only [List.map_nil,h] at hp
  cases he : phase (actualPackA s) i k [] st (rotateDir d) with
  | none => rw [he] at hp; contradiction
  | some t =>
    rw [he] at hp
    exact ⟨t,rfl,Option.some.inj hp,fun j hj=>phase_other_index _ _ _ _ _ _ _ _ (Ne.symm hj) he,
      fun g hg=>actual_tape_relative_phase s hs st t i k [] (rotateDir d) hR he g hg⟩

end Bobbies
