module
import all C16Rows
namespace Erdos556External.C16Ring5Data
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open PathDoubleSweep (contacts)
open ShortExteriorSplice (ExtendsBy)
open ThreeSegmentFan (Exterior)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 16384
universe u

namespace Whole
private def tab (a b : Fin 6) : Nat :=
  match 6*a.val+b.val with
  | 1 => 102
  | 2 => 60
  | 3 => 24
  | 4 => 60
  | 5 => 102
  | 8 => 102
  | 9 => 60
  | 10 => 24
  | 11 => 60
  | 15 => 102
  | 16 => 60
  | 17 => 24
  | 22 => 102
  | 23 => 60
  | 29 => 102
  | _ => 0
private theorem packed : canChoose tab 7 (labels 6 7)=false := by decide +kernel
private def data (a b : Fin 6) (d : Fin 7) : Segment :=
  match 42*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 12 => ⟨5,1193040⟩
  | 13 => ⟨5,1193040⟩
  | 16 => ⟨2,528⟩
  | 17 => ⟨2,528⟩
  | 18 => ⟨4,144464⟩
  | 19 => ⟨4,144464⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨3,12816⟩
  | 30 => ⟨2,1104⟩
  | 31 => ⟨2,1104⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,80⟩
  | 37 => ⟨1,80⟩
  | 40 => ⟨5,5517840⟩
  | 41 => ⟨5,5517840⟩
  | 43 => ⟨1,1⟩
  | 44 => ⟨1,1⟩
  | 47 => ⟨5,344865⟩
  | 48 => ⟨5,344865⟩
  | 57 => ⟨1,33⟩
  | 58 => ⟨1,33⟩
  | 61 => ⟨5,2311425⟩
  | 62 => ⟨5,2311425⟩
  | 65 => ⟨2,801⟩
  | 66 => ⟨2,801⟩
  | 67 => ⟨4,214273⟩
  | 68 => ⟨4,214273⟩
  | 73 => ⟨3,17665⟩
  | 74 => ⟨3,17665⟩
  | 79 => ⟨2,1281⟩
  | 80 => ⟨2,1281⟩
  | 81 => ⟨4,344865⟩
  | 82 => ⟨4,344865⟩
  | 86 => ⟨2,18⟩
  | 87 => ⟨2,18⟩
  | 88 => ⟨4,21554⟩
  | 89 => ⟨4,21554⟩
  | 92 => ⟨1,18⟩
  | 93 => ⟨1,18⟩
  | 96 => ⟨5,1070130⟩
  | 97 => ⟨5,1070130⟩
  | 106 => ⟨1,50⟩
  | 107 => ⟨1,50⟩
  | 110 => ⟨5,3428370⟩
  | 111 => ⟨5,3428370⟩
  | 114 => ⟨2,1074⟩
  | 115 => ⟨2,1074⟩
  | 116 => ⟨4,282642⟩
  | 117 => ⟨4,282642⟩
  | 122 => ⟨3,20498⟩
  | 123 => ⟨3,20498⟩
  | 129 => ⟨3,291⟩
  | 130 => ⟨3,291⟩
  | 135 => ⟨2,291⟩
  | 136 => ⟨2,291⟩
  | 137 => ⟨4,66883⟩
  | 138 => ⟨4,66883⟩
  | 141 => ⟨1,35⟩
  | 142 => ⟨1,35⟩
  | 145 => ⟨5,2164035⟩
  | 146 => ⟨5,2164035⟩
  | 155 => ⟨1,67⟩
  | 156 => ⟨1,67⟩
  | 159 => ⟨5,4522275⟩
  | 160 => ⟨5,4522275⟩
  | 163 => ⟨2,1347⟩
  | 164 => ⟨2,1347⟩
  | 165 => ⟨4,327971⟩
  | 166 => ⟨4,327971⟩
  | 170 => ⟨2,84⟩
  | 171 => ⟨2,84⟩
  | 172 => ⟨4,4660⟩
  | 173 => ⟨4,4660⟩
  | 178 => ⟨3,4180⟩
  | 179 => ⟨3,4180⟩
  | 184 => ⟨2,564⟩
  | 185 => ⟨2,564⟩
  | 186 => ⟨4,135252⟩
  | 187 => ⟨4,135252⟩
  | 190 => ⟨1,52⟩
  | 191 => ⟨1,52⟩
  | 194 => ⟨5,3280980⟩
  | 195 => ⟨5,3280980⟩
  | 204 => ⟨1,84⟩
  | 205 => ⟨1,84⟩
  | 208 => ⟨5,5247540⟩
  | 209 => ⟨5,5247540⟩
  | 211 => ⟨1,5⟩
  | 212 => ⟨1,5⟩
  | 215 => ⟨5,74565⟩
  | 216 => ⟨5,74565⟩
  | 219 => ⟨2,261⟩
  | 220 => ⟨2,261⟩
  | 221 => ⟨4,74565⟩
  | 222 => ⟨4,74565⟩
  | 227 => ⟨3,8453⟩
  | 228 => ⟨3,8453⟩
  | 233 => ⟨2,837⟩
  | 234 => ⟨2,837⟩
  | 235 => ⟨4,205061⟩
  | 236 => ⟨4,205061⟩
  | 239 => ⟨1,69⟩
  | 240 => ⟨1,69⟩
  | 243 => ⟨5,4399365⟩
  | 244 => ⟨5,4399365⟩
  | _ => ⟨0,0⟩
private theorem ready : Certified (n:=5) 2 cyclic id tab data := by decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (growth : ¬ExtendsBy P 2)
    (edge : G.Adj (Q.vertex 0) (Q.vertex (Fin.last 5))) :
    (∑ i : Fin 6,contacts P (Q.vertex i))≤12 :=
  C16RingPressure.restrict (n:=5) (w:=7) (cap:=6) G P standard growth Q.vertex Q.injective apart
    cyclic (C16Rows.adjCyclic Q.vertex (C16Rows.forward Q) edge) id
    (by omega) (by decide) (by decide) tab packed data ready
#print axioms cap
end Whole

namespace Outer
private def tab (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 70
  | 2 => 108
  | 3 => 56
  | 4 => 108
  | 7 => 70
  | 8 => 108
  | 9 => 56
  | 13 => 70
  | 14 => 56
  | 19 => 108
  | _ => 0
private theorem packed : canChoose tab 7 (labels 5 7)=false := by decide +kernel
private def data (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,33⟩
  | 9 => ⟨1,33⟩
  | 13 => ⟨6,36984321⟩
  | 16 => ⟨2,801⟩
  | 17 => ⟨2,801⟩
  | 19 => ⟨5,3429889⟩
  | 20 => ⟨5,3429889⟩
  | 24 => ⟨3,17185⟩
  | 25 => ⟨4,284161⟩
  | 26 => ⟨4,284161⟩
  | 30 => ⟨2,1537⟩
  | 31 => ⟨2,1537⟩
  | 33 => ⟨5,6636321⟩
  | 34 => ⟨5,6636321⟩
  | 36 => ⟨1,18⟩
  | 37 => ⟨1,18⟩
  | 41 => ⟨6,17191986⟩
  | 50 => ⟨1,50⟩
  | 51 => ⟨1,50⟩
  | 55 => ⟨6,54878226⟩
  | 58 => ⟨2,1074⟩
  | 59 => ⟨2,1074⟩
  | 61 => ⟨5,4546578⟩
  | 62 => ⟨5,4546578⟩
  | 66 => ⟨3,24594⟩
  | 67 => ⟨3,24594⟩
  | 68 => ⟨4,414770⟩
  | 72 => ⟨2,291⟩
  | 73 => ⟨2,291⟩
  | 75 => ⟨5,1074499⟩
  | 76 => ⟨5,1074499⟩
  | 78 => ⟨1,35⟩
  | 79 => ⟨1,35⟩
  | 83 => ⟨6,34628931⟩
  | 92 => ⟨1,67⟩
  | 93 => ⟨1,67⟩
  | 97 => ⟨6,72745251⟩
  | 101 => ⟨3,25923⟩
  | 102 => ⟨4,393507⟩
  | 103 => ⟨4,393507⟩
  | 108 => ⟨3,4660⟩
  | 109 => ⟨4,67156⟩
  | 110 => ⟨4,67156⟩
  | 114 => ⟨2,564⟩
  | 115 => ⟨2,564⟩
  | 117 => ⟨5,2164308⟩
  | 118 => ⟨5,2164308⟩
  | 120 => ⟨1,52⟩
  | 121 => ⟨1,52⟩
  | 125 => ⟨6,52495956⟩
  | 135 => ⟨2,1620⟩
  | 136 => ⟨2,1620⟩
  | 138 => ⟨5,6296116⟩
  | 139 => ⟨5,6296116⟩
  | 142 => ⟨2,262⟩
  | 143 => ⟨2,262⟩
  | 145 => ⟨5,1193046⟩
  | 146 => ⟨5,1193046⟩
  | 150 => ⟨3,8454⟩
  | 151 => ⟨3,8454⟩
  | 152 => ⟨4,144470⟩
  | 157 => ⟨3,13398⟩
  | 158 => ⟨4,205062⟩
  | 159 => ⟨4,205062⟩
  | 163 => ⟨2,1110⟩
  | 164 => ⟨2,1110⟩
  | 166 => ⟨5,4399366⟩
  | 167 => ⟨5,4399366⟩
  | _ => ⟨0,0⟩
private theorem ready : Certified (n:=6) 2 cyclic C16Rows.middle tab data := by decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (growth : ¬ExtendsBy P 2)
    (z : Exterior P Q apart) (first : G.Adj (Q.vertex 0) z.val.val)
    (last : G.Adj (Q.vertex (Fin.last 5)) z.val.val) :
    (∑ i : Fin 5,contacts P (C16Rows.vertex z (C16Rows.middle i)))≤12 :=
  C16RingPressure.restrict (n:=6) (w:=7) (cap:=6) G P standard growth (C16Rows.vertex z)
    (C16Rows.once z) (C16Rows.outside z) cyclic (C16Rows.ring z first last) C16Rows.middle
    (by omega) (by decide) (by decide) tab packed data ready
#print axioms cap
end Outer

namespace Narrow
private def tab (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 102
  | 2 => 126
  | 3 => 60
  | 4 => 126
  | 7 => 102
  | 8 => 126
  | 9 => 60
  | 13 => 102
  | 14 => 60
  | 19 => 126
  | _ => 0
private theorem packed : canChoose tab 6 (labels 5 7)=false := by decide +kernel
private def data (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,33⟩
  | 9 => ⟨1,33⟩
  | 12 => ⟨6,36984321⟩
  | 13 => ⟨6,36984321⟩
  | 15 => ⟨2,801⟩
  | 16 => ⟨2,801⟩
  | 17 => ⟨2,801⟩
  | 18 => ⟨5,3429889⟩
  | 19 => ⟨5,3429889⟩
  | 20 => ⟨5,3429889⟩
  | 23 => ⟨3,17185⟩
  | 24 => ⟨4,284161⟩
  | 25 => ⟨4,284161⟩
  | 26 => ⟨4,284161⟩
  | 29 => ⟨2,1537⟩
  | 30 => ⟨2,1537⟩
  | 31 => ⟨2,1537⟩
  | 32 => ⟨5,6636321⟩
  | 33 => ⟨5,6636321⟩
  | 34 => ⟨5,6636321⟩
  | 36 => ⟨1,18⟩
  | 37 => ⟨1,18⟩
  | 40 => ⟨6,17191986⟩
  | 41 => ⟨6,17191986⟩
  | 50 => ⟨1,50⟩
  | 51 => ⟨1,50⟩
  | 54 => ⟨6,54878226⟩
  | 55 => ⟨6,54878226⟩
  | 57 => ⟨2,1074⟩
  | 58 => ⟨2,1074⟩
  | 59 => ⟨2,1074⟩
  | 60 => ⟨5,4546578⟩
  | 61 => ⟨5,4546578⟩
  | 62 => ⟨5,4546578⟩
  | 65 => ⟨3,24594⟩
  | 66 => ⟨3,24594⟩
  | 67 => ⟨3,24594⟩
  | 68 => ⟨4,414770⟩
  | 71 => ⟨2,291⟩
  | 72 => ⟨2,291⟩
  | 73 => ⟨2,291⟩
  | 74 => ⟨5,1074499⟩
  | 75 => ⟨5,1074499⟩
  | 76 => ⟨5,1074499⟩
  | 78 => ⟨1,35⟩
  | 79 => ⟨1,35⟩
  | 82 => ⟨6,34628931⟩
  | 83 => ⟨6,34628931⟩
  | 92 => ⟨1,67⟩
  | 93 => ⟨1,67⟩
  | 96 => ⟨6,72745251⟩
  | 97 => ⟨6,72745251⟩
  | 100 => ⟨3,25923⟩
  | 101 => ⟨4,393507⟩
  | 102 => ⟨4,393507⟩
  | 103 => ⟨4,393507⟩
  | 107 => ⟨3,4660⟩
  | 108 => ⟨4,67156⟩
  | 109 => ⟨4,67156⟩
  | 110 => ⟨4,67156⟩
  | 113 => ⟨2,564⟩
  | 114 => ⟨2,564⟩
  | 115 => ⟨2,564⟩
  | 116 => ⟨5,2164308⟩
  | 117 => ⟨5,2164308⟩
  | 118 => ⟨5,2164308⟩
  | 120 => ⟨1,52⟩
  | 121 => ⟨1,52⟩
  | 124 => ⟨6,52495956⟩
  | 125 => ⟨6,52495956⟩
  | 134 => ⟨2,1620⟩
  | 135 => ⟨2,1620⟩
  | 136 => ⟨2,1620⟩
  | 137 => ⟨5,6296116⟩
  | 138 => ⟨5,6296116⟩
  | 139 => ⟨5,6296116⟩
  | 141 => ⟨2,262⟩
  | 142 => ⟨2,262⟩
  | 143 => ⟨2,262⟩
  | 144 => ⟨5,1193046⟩
  | 145 => ⟨5,1193046⟩
  | 146 => ⟨5,1193046⟩
  | 149 => ⟨3,8454⟩
  | 150 => ⟨3,8454⟩
  | 151 => ⟨3,8454⟩
  | 152 => ⟨4,144470⟩
  | 156 => ⟨3,13398⟩
  | 157 => ⟨4,205062⟩
  | 158 => ⟨4,205062⟩
  | 159 => ⟨4,205062⟩
  | 162 => ⟨2,1110⟩
  | 163 => ⟨2,1110⟩
  | 164 => ⟨2,1110⟩
  | 165 => ⟨5,4399366⟩
  | 166 => ⟨5,4399366⟩
  | 167 => ⟨5,4399366⟩
  | _ => ⟨0,0⟩
private theorem ready : Certified (n:=6) 3 cyclic C16Rows.middle tab data := by decide +kernel

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (growth : ¬ExtendsBy P 3)
    (z : Exterior P Q apart) (first : G.Adj (Q.vertex 0) z.val.val)
    (last : G.Adj (Q.vertex (Fin.last 5)) z.val.val) :
    (∑ i : Fin 5,contacts P (C16Rows.vertex z (C16Rows.middle i)))≤10 :=
  C16RingPressure.restrict (n:=6) (w:=7) (cap:=5) G P standard growth (C16Rows.vertex z)
    (C16Rows.once z) (C16Rows.outside z) cyclic (C16Rows.ring z first last) C16Rows.middle
    (by omega) (by decide) (by decide) tab packed data ready
#print axioms cap
end Narrow
end Erdos556External.C16Ring5Data
