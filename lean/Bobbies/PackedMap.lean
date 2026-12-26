import Bobbies.PackedTiles

namespace Bobbies

def packHeight (s : Nat) := 81+(2*s-22)
def packPoint (p : Nat) : Point := (80-((p/25:Nat):Int),p%25)
def packIndex (p : Point) : Nat := (80-p.1).toNat*25+p.2

def rotateTile : Char → Char
  | '^' => '<' | 'v' => '>' | '<' => 'v' | '>' => '^'
  | '-' => '|' | '|' => '-' | c => c
def rotateDir : Dir → Dir
  | .up=>.left | .down=>.right | .left=>.down | .right=>.up

def actualGrid (s : Nat) : Array Char :=
  Array.ofFn (n:=25*packHeight s) (fun i=>rotateTile (packedChar s (packPoint i.val)))

def actualPackA (s : Nat) : Board :=
  ⟨25,packHeight s,actualGrid s,
    [(6,10),(5,11),(4,16),(3,17)].map packIndex,
    ([(45,15),(3,11),(1,16),(1,23)].map packIndex).toArray⟩

def actualPackStart (s : Nat) : State :=
  let cells : List Point :=
    ((List.range (s-1)).map (fun j => (tapeOffset s+2*((j:Nat):Int)+4,3))) ++
      [(5,10),(tapeOffset s+2,3),(3,16),(65,17),(1,21)]
  ⟨(cells.map (fun p => some (packIndex p))).toArray,false,0⟩

theorem actual_grid_size (s : Nat) : (actualPackA s).grid.size=25*packHeight s := by
  simp [actualPackA,actualGrid]

theorem pack_index_point (p : Nat) : packIndex (packPoint p)=p := by
  unfold packIndex packPoint
  simp only [Prod.fst,Prod.snd]
  have h : (80-(80-((p/25:Nat):Int))).toNat=p/25 := by omega
  rw [h]; omega

theorem pack_point_index (p : Point) (hx : p.1≤80) (hy : p.2<25) :
    packPoint (packIndex p)=p := by
  obtain ⟨x,y⟩:=p
  simp only [packIndex,packPoint]
  have hm : ((80-x).toNat*25+y)%25=y := by omega
  have hd : ((80-x).toNat*25+y)/25=(80-x).toNat := by omega
  simp only [hm,hd]
  apply Prod.ext <;> simp <;> omega

theorem actual_pack_char (s p : Nat) (hp : p<(actualPackA s).grid.size) :
    (actualPackA s).grid.getD p '#'=rotateTile (packedChar s (packPoint p)) := by
  rw [actual_grid_size] at hp
  simp [actualPackA,actualGrid,Array.getD,hp]

theorem actual_pack_point_char (s : Nat) (p : Point) (hp : packIndex p<(actualPackA s).grid.size)
    (hx : p.1≤80) (hy : p.2<25) :
    (actualPackA s).grid.getD (packIndex p) '#'=rotateTile (packedChar s p) := by
  rw [actual_pack_char s _ hp,pack_point_index p hx hy]

-- Physical directions are exactly the quarter-turn used by the exporter.
def pointNext (p : Point) : Dir → Option Point
  | .up => if p.2=0 then none else some (p.1,p.2-1)
  | .down => if p.2+1<25 then some (p.1,p.2+1) else none
  | .left => some (p.1-1,p.2)
  | .right => some (p.1+1,p.2)

theorem pack_width (s : Nat) : (actualPackA s).width=25 := rfl
theorem pack_height (s : Nat) : (actualPackA s).height=packHeight s := rfl

theorem actual_neighbor_point (s i : Nat) (p : Point) (d : Dir)
    (hi : i<(actualPackA s).grid.size) (hp : packPoint i=p)
    (hinside : (pointNext p d).all (fun q => decide (q.1≤80 ∧ packIndex q<(actualPackA s).grid.size))) :
    (actualPackA s).neighbor i (rotateDir d)=(pointNext p d).map packIndex := by
  subst p
  rw [actual_grid_size] at hi
  have hrow : i/25<packHeight s := by omega
  have hnot : ¬25*packHeight s≤i := by omega
  have h0 : (80-(80-((i/25:Nat):Int))).toNat=i/25 := by omega
  have hplus : (80-(80-((i/25:Nat):Int)-1)).toNat=i/25+1 := by omega
  have hminus : (80-(80-((i/25:Nat):Int)+1)).toNat=i/25-1 := by omega
  cases d
  · by_cases hz : i%25=0
    · simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hnot,pointNext,packPoint,packIndex,h0,hz]
    · have hp : 0<i%25 := by omega
      simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hnot,pointNext,packPoint,packIndex,h0,hz,hp]
      omega
  · simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hnot,pointNext,
      packPoint,packIndex,h0]
    split <;> simp_all <;> omega
  · simp [pointNext,packPoint,packIndex,actual_grid_size,hplus] at hinside
    simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hnot,pointNext,
      packPoint,packIndex,hplus]
    omega
  · simp [pointNext,packPoint,packIndex,actual_grid_size,hminus] at hinside
    simp [Board.neighbor,rotateDir,pack_width,pack_height,actual_grid_size,hnot,pointNext,
      packPoint,packIndex,hminus]
    omega

end Bobbies
