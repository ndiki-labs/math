module
import all C18CyclePressure
namespace Erdos556External.C18Cycle5
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C18CyclePressure
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
universe u

private def tab (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 198
  | 2 => 108
  | 3 => 56
  | 4 => 56
  | 7 => 198
  | 8 => 108
  | 9 => 56
  | 13 => 198
  | 14 => 108
  | 19 => 198
  | _ => 0

private theorem packed : canChoose tab 7 (labels 5 8)=false := by
  decide +kernel

private def data (a b : Fin 5) (d : Fin 8) : ShortPath :=
  match 40*a.val+8*b.val+d.val with
  | 9 => ⟨1,16⟩
  | 10 => ⟨1,16⟩
  | 14 => ⟨6,19088736⟩
  | 15 => ⟨6,19088736⟩
  | 18 => ⟨2,528⟩
  | 19 => ⟨2,528⟩
  | 21 => ⟨5,2311520⟩
  | 22 => ⟨5,2311520⟩
  | 27 => ⟨3,12816⟩
  | 28 => ⟨3,12816⟩
  | 29 => ⟨4,214368⟩
  | 35 => ⟨3,17760⟩
  | 36 => ⟨4,274960⟩
  | 37 => ⟨4,274960⟩
  | 41 => ⟨1,1⟩
  | 42 => ⟨1,1⟩
  | 46 => ⟨6,6636321⟩
  | 47 => ⟨6,6636321⟩
  | 57 => ⟨1,33⟩
  | 58 => ⟨1,33⟩
  | 62 => ⟨6,36984321⟩
  | 63 => ⟨6,36984321⟩
  | 66 => ⟨2,801⟩
  | 67 => ⟨2,801⟩
  | 69 => ⟨5,3429889⟩
  | 70 => ⟨5,3429889⟩
  | 75 => ⟨3,17185⟩
  | 76 => ⟨4,284161⟩
  | 77 => ⟨4,284161⟩
  | 82 => ⟨2,18⟩
  | 83 => ⟨2,18⟩
  | 85 => ⟨5,414770⟩
  | 86 => ⟨5,414770⟩
  | 89 => ⟨1,18⟩
  | 90 => ⟨1,18⟩
  | 94 => ⟨6,17191986⟩
  | 95 => ⟨6,17191986⟩
  | 105 => ⟨1,50⟩
  | 106 => ⟨1,50⟩
  | 110 => ⟨6,54878226⟩
  | 111 => ⟨6,54878226⟩
  | 114 => ⟨2,1074⟩
  | 115 => ⟨2,1074⟩
  | 117 => ⟨5,4546578⟩
  | 118 => ⟨5,4546578⟩
  | 123 => ⟨3,291⟩
  | 124 => ⟨3,291⟩
  | 125 => ⟨4,25923⟩
  | 130 => ⟨2,291⟩
  | 131 => ⟨2,291⟩
  | 133 => ⟨5,1074499⟩
  | 134 => ⟨5,1074499⟩
  | 137 => ⟨1,35⟩
  | 138 => ⟨1,35⟩
  | 142 => ⟨6,34628931⟩
  | 143 => ⟨6,34628931⟩
  | 153 => ⟨1,67⟩
  | 154 => ⟨1,67⟩
  | 158 => ⟨6,72745251⟩
  | 159 => ⟨6,72745251⟩
  | 163 => ⟨3,1620⟩
  | 164 => ⟨4,4660⟩
  | 165 => ⟨4,4660⟩
  | 171 => ⟨3,4660⟩
  | 172 => ⟨4,67156⟩
  | 173 => ⟨4,67156⟩
  | 178 => ⟨2,564⟩
  | 179 => ⟨2,564⟩
  | 181 => ⟨5,2164308⟩
  | 182 => ⟨5,2164308⟩
  | 185 => ⟨1,52⟩
  | 186 => ⟨1,52⟩
  | 190 => ⟨6,52495956⟩
  | 191 => ⟨6,52495956⟩
  | _ => ⟨0,0⟩

private theorem certified : Certified false tab data := by
  decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (z : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) z.val.val) (last : G.Adj (Q.vertex (Fin.last 5)) z.val.val)
    : (∑ r : Fin 5,contacts P (Q.vertex r.castSucc))≤12 := by
  refine C18CyclePressure.restrict (w:=8) (cap:=6) G P Q apart absent z first last
    false (by decide) ?_ (by omega) (by decide) (by decide) tab packed data certified
  intro impossible; cases impossible

#print axioms cap
end Erdos556External.C18Cycle5
