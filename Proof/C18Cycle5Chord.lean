module
import all C18CyclePressure
namespace Erdos556External.C18Cycle5Chord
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
  | 1 => 94
  | 2 => 108
  | 3 => 62
  | 4 => 60
  | 7 => 94
  | 8 => 108
  | 9 => 120
  | 13 => 94
  | 14 => 124
  | 19 => 118
  | _ => 0

private theorem packed : canChoose tab 6 (labels 5 7)=false := by
  decide +kernel

private def data (a b : Fin 5) (d : Fin 7) : ShortPath :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 10 => ⟨3,4656⟩
  | 11 => ⟨3,4656⟩
  | 13 => ⟨6,19088736⟩
  | 16 => ⟨2,528⟩
  | 17 => ⟨2,528⟩
  | 19 => ⟨5,2311520⟩
  | 20 => ⟨5,2311520⟩
  | 22 => ⟨1,48⟩
  | 23 => ⟨1,48⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨3,12816⟩
  | 26 => ⟨4,214368⟩
  | 30 => ⟨2,1072⟩
  | 31 => ⟨2,1072⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨3,801⟩
  | 39 => ⟨3,801⟩
  | 41 => ⟨6,6636321⟩
  | 50 => ⟨1,33⟩
  | 51 => ⟨1,33⟩
  | 52 => ⟨3,8961⟩
  | 53 => ⟨3,8961⟩
  | 55 => ⟨6,36984321⟩
  | 58 => ⟨2,769⟩
  | 59 => ⟨2,769⟩
  | 61 => ⟨5,3429889⟩
  | 62 => ⟨5,3429889⟩
  | 66 => ⟨3,17153⟩
  | 67 => ⟨3,17153⟩
  | 68 => ⟨4,284161⟩
  | 69 => ⟨6,72745761⟩
  | 72 => ⟨2,18⟩
  | 73 => ⟨2,18⟩
  | 75 => ⟨5,414770⟩
  | 76 => ⟨5,414770⟩
  | 78 => ⟨1,18⟩
  | 79 => ⟨1,18⟩
  | 80 => ⟨3,4146⟩
  | 81 => ⟨3,4146⟩
  | 83 => ⟨6,17191986⟩
  | 92 => ⟨1,50⟩
  | 93 => ⟨1,50⟩
  | 94 => ⟨3,12306⟩
  | 95 => ⟨3,12306⟩
  | 97 => ⟨6,54878226⟩
  | 100 => ⟨2,1074⟩
  | 101 => ⟨2,1074⟩
  | 102 => ⟨4,274450⟩
  | 103 => ⟨4,274450⟩
  | 104 => ⟨5,4546578⟩
  | 106 => ⟨1,3⟩
  | 107 => ⟨1,3⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 110 => ⟨4,25923⟩
  | 114 => ⟨2,259⟩
  | 115 => ⟨2,259⟩
  | 117 => ⟨5,1074499⟩
  | 118 => ⟨5,1074499⟩
  | 120 => ⟨1,35⟩
  | 121 => ⟨1,35⟩
  | 122 => ⟨3,8451⟩
  | 123 => ⟨3,8451⟩
  | 125 => ⟨6,34628931⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 137 => ⟨4,284163⟩
  | 138 => ⟨4,284163⟩
  | 139 => ⟨6,72745251⟩
  | 142 => ⟨2,52⟩
  | 143 => ⟨2,52⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 150 => ⟨3,4148⟩
  | 151 => ⟨3,4148⟩
  | 152 => ⟨4,67156⟩
  | 153 => ⟨6,19072596⟩
  | 156 => ⟨2,564⟩
  | 157 => ⟨2,564⟩
  | 158 => ⟨4,135220⟩
  | 159 => ⟨4,135220⟩
  | 160 => ⟨5,2164308⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | 165 => ⟨4,198228⟩
  | 166 => ⟨4,198228⟩
  | 167 => ⟨6,52495956⟩
  | _ => ⟨0,0⟩

private theorem certified : Certified true tab data := by
  decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (z : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) z.val.val) (last : G.Adj (Q.vertex (Fin.last 5)) z.val.val)
    (chord : G.Adj (Q.vertex 0) (Q.vertex 3))
    : (∑ r : Fin 5,contacts P (Q.vertex r.castSucc))≤10 := by
  refine C18CyclePressure.restrict (w:=7) (cap:=5) G P Q apart absent z first last
    true (by decide) ?_ (by omega) (by decide) (by decide) tab packed data certified
  intro _ i hi
  rwa [show i=3 from Fin.ext hi]

#print axioms cap
end Erdos556External.C18Cycle5Chord
