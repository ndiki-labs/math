module
import all C18CyclePressure
namespace Erdos556External.C18Cycle6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C18CyclePressure
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
universe u

private def tab (a b : Fin 6) : Nat :=
  match 6*a.val+b.val with
  | 1 => 134
  | 2 => 204
  | 3 => 120
  | 4 => 48
  | 5 => 120
  | 8 => 134
  | 9 => 204
  | 10 => 120
  | 11 => 48
  | 15 => 134
  | 16 => 204
  | 17 => 120
  | 22 => 134
  | 23 => 204
  | 29 => 134
  | _ => 0

private theorem packed : canChoose tab 8 (labels 6 8)=false := by
  decide +kernel

private def data (a b : Fin 6) (d : Fin 8) : ShortPath :=
  match 48*a.val+8*b.val+d.val with
  | 9 => ⟨1,16⟩
  | 10 => ⟨1,16⟩
  | 15 => ⟨7,305419888⟩
  | 18 => ⟨2,528⟩
  | 19 => ⟨2,528⟩
  | 22 => ⟨6,36984432⟩
  | 23 => ⟨6,36984432⟩
  | 27 => ⟨3,12816⟩
  | 28 => ⟨3,12816⟩
  | 29 => ⟨5,3430000⟩
  | 30 => ⟨5,3430000⟩
  | 36 => ⟨4,274960⟩
  | 37 => ⟨4,274960⟩
  | 43 => ⟨3,22128⟩
  | 44 => ⟨3,22128⟩
  | 45 => ⟨5,5517840⟩
  | 46 => ⟨5,5517840⟩
  | 49 => ⟨1,1⟩
  | 50 => ⟨1,1⟩
  | 55 => ⟨7,124076833⟩
  | 65 => ⟨1,33⟩
  | 66 => ⟨1,33⟩
  | 71 => ⟨7,591750913⟩
  | 74 => ⟨2,801⟩
  | 75 => ⟨2,801⟩
  | 78 => ⟨6,54880001⟩
  | 79 => ⟨6,54880001⟩
  | 83 => ⟨3,17185⟩
  | 84 => ⟨3,17185⟩
  | 85 => ⟨5,4548353⟩
  | 86 => ⟨5,4548353⟩
  | 92 => ⟨4,354049⟩
  | 93 => ⟨4,354049⟩
  | 98 => ⟨2,18⟩
  | 99 => ⟨2,18⟩
  | 102 => ⟨6,7754802⟩
  | 103 => ⟨6,7754802⟩
  | 105 => ⟨1,18⟩
  | 106 => ⟨1,18⟩
  | 111 => ⟨7,276190258⟩
  | 121 => ⟨1,50⟩
  | 122 => ⟨1,50⟩
  | 127 => ⟨7,878080018⟩
  | 130 => ⟨2,1074⟩
  | 131 => ⟨2,1074⟩
  | 134 => ⟨6,72773650⟩
  | 135 => ⟨6,72773650⟩
  | 139 => ⟨3,21554⟩
  | 140 => ⟨3,21554⟩
  | 141 => ⟨5,5664786⟩
  | 142 => ⟨5,5664786⟩
  | 147 => ⟨3,291⟩
  | 148 => ⟨3,291⟩
  | 149 => ⟨5,484675⟩
  | 150 => ⟨5,484675⟩
  | 154 => ⟨2,291⟩
  | 155 => ⟨2,291⟩
  | 158 => ⟨6,17261891⟩
  | 159 => ⟨6,17261891⟩
  | 161 => ⟨1,35⟩
  | 162 => ⟨1,35⟩
  | 167 => ⟨7,554132803⟩
  | 177 => ⟨1,67⟩
  | 178 => ⟨1,67⟩
  | 183 => ⟨7,1164378403⟩
  | 186 => ⟨2,1347⟩
  | 187 => ⟨2,1347⟩
  | 190 => ⟨6,90636579⟩
  | 191 => ⟨6,90636579⟩
  | 196 => ⟨4,4660⟩
  | 197 => ⟨4,4660⟩
  | 203 => ⟨3,4660⟩
  | 204 => ⟨3,4660⟩
  | 205 => ⟨5,1078868⟩
  | 206 => ⟨5,1078868⟩
  | 210 => ⟨2,564⟩
  | 211 => ⟨2,564⟩
  | 214 => ⟨6,34633300⟩
  | 215 => ⟨6,34633300⟩
  | 217 => ⟨1,52⟩
  | 218 => ⟨1,52⟩
  | 223 => ⟨7,839939668⟩
  | 233 => ⟨1,84⟩
  | 234 => ⟨1,84⟩
  | 239 => ⟨7,1450185268⟩
  | 243 => ⟨3,1893⟩
  | 244 => ⟨3,1893⟩
  | 245 => ⟨5,74565⟩
  | 246 => ⟨5,74565⟩
  | 252 => ⟨4,67429⟩
  | 253 => ⟨4,67429⟩
  | 259 => ⟨3,9029⟩
  | 260 => ⟨3,9029⟩
  | 261 => ⟨5,2164581⟩
  | 262 => ⟨5,2164581⟩
  | 266 => ⟨2,837⟩
  | 267 => ⟨2,837⟩
  | 270 => ⟨6,52496229⟩
  | 271 => ⟨6,52496229⟩
  | 273 => ⟨1,69⟩
  | 274 => ⟨1,69⟩
  | 279 => ⟨7,1126238053⟩
  | _ => ⟨0,0⟩

private theorem certified : Certified false tab data := by
  decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (z : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) z.val.val) (last : G.Adj (Q.vertex (Fin.last 6)) z.val.val)
    : (∑ r : Fin 6,contacts P (Q.vertex r.castSucc))≤14 := by
  refine C18CyclePressure.restrict (w:=8) (cap:=7) G P Q apart absent z first last
    false (by decide) ?_ (by omega) (by decide) (by decide) tab packed data certified
  intro impossible; cases impossible

#print axioms cap
end Erdos556External.C18Cycle6
