module
import all C16RingPressure
namespace Erdos556External.C14GeomBase
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 32768
universe u

namespace Triangle
def take (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 5
private def present (i j : Fin 6) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
  (i=4 ∧ j=5) ∨ (i=5 ∧ j=4))
private def tab (a b : Fin 6) : Nat :=
  match 6*a.val+b.val with
  | 1 => 54
  | 2 => 28
  | 3 => 28
  | 4 => 54
  | 5 => 44
  | 8 => 54
  | 9 => 28
  | 10 => 28
  | 11 => 56
  | 15 => 54
  | 16 => 28
  | 17 => 56
  | 22 => 54
  | 23 => 44
  | 29 => 6
  | _ => 0
private theorem packed : canChoose tab 7 (labels 6 6)=false := by decide +kernel
private def data (a b : Fin 6) (d : Fin 6) : Segment :=
  match 36*a.val+6*b.val+d.val with
  | 7 => ⟨1,16⟩
  | 8 => ⟨1,16⟩
  | 10 => ⟨4,74560⟩
  | 11 => ⟨4,74560⟩
  | 14 => ⟨2,528⟩
  | 15 => ⟨2,528⟩
  | 16 => ⟨3,9024⟩
  | 20 => ⟨2,832⟩
  | 21 => ⟨3,12816⟩
  | 22 => ⟨3,12816⟩
  | 25 => ⟨1,64⟩
  | 26 => ⟨1,64⟩
  | 28 => ⟨4,274960⟩
  | 29 => ⟨4,274960⟩
  | 32 => ⟨2,1344⟩
  | 33 => ⟨2,1344⟩
  | 35 => ⟨5,5517840⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨1,1⟩
  | 40 => ⟨4,17185⟩
  | 41 => ⟨4,17185⟩
  | 49 => ⟨1,33⟩
  | 50 => ⟨1,33⟩
  | 52 => ⟨4,144385⟩
  | 53 => ⟨4,144385⟩
  | 56 => ⟨2,801⟩
  | 57 => ⟨3,13313⟩
  | 58 => ⟨3,13313⟩
  | 62 => ⟨2,1025⟩
  | 63 => ⟨2,1025⟩
  | 64 => ⟨3,17185⟩
  | 69 => ⟨3,21505⟩
  | 70 => ⟨3,21505⟩
  | 71 => ⟨4,344865⟩
  | 74 => ⟨2,18⟩
  | 75 => ⟨2,18⟩
  | 76 => ⟨3,1074⟩
  | 79 => ⟨1,18⟩
  | 80 => ⟨1,18⟩
  | 82 => ⟨4,66610⟩
  | 83 => ⟨4,66610⟩
  | 91 => ⟨1,50⟩
  | 92 => ⟨1,50⟩
  | 94 => ⟨4,213010⟩
  | 95 => ⟨4,213010⟩
  | 98 => ⟨2,1074⟩
  | 99 => ⟨3,16402⟩
  | 100 => ⟨3,16402⟩
  | 105 => ⟨3,21554⟩
  | 106 => ⟨4,344082⟩
  | 107 => ⟨4,344082⟩
  | 110 => ⟨2,67⟩
  | 111 => ⟨3,291⟩
  | 112 => ⟨3,291⟩
  | 116 => ⟨2,291⟩
  | 117 => ⟨3,4163⟩
  | 118 => ⟨3,4163⟩
  | 121 => ⟨1,35⟩
  | 122 => ⟨1,35⟩
  | 124 => ⟨4,135235⟩
  | 125 => ⟨4,135235⟩
  | 133 => ⟨1,67⟩
  | 134 => ⟨1,67⟩
  | 136 => ⟨4,262435⟩
  | 137 => ⟨4,262435⟩
  | 140 => ⟨2,1347⟩
  | 141 => ⟨2,1347⟩
  | 143 => ⟨5,5505315⟩
  | 145 => ⟨1,4⟩
  | 146 => ⟨1,4⟩
  | 148 => ⟨4,4660⟩
  | 149 => ⟨4,4660⟩
  | 152 => ⟨2,260⟩
  | 153 => ⟨2,260⟩
  | 154 => ⟨3,4660⟩
  | 158 => ⟨2,564⟩
  | 159 => ⟨3,8452⟩
  | 160 => ⟨3,8452⟩
  | 163 => ⟨1,52⟩
  | 164 => ⟨1,52⟩
  | 166 => ⟨4,205060⟩
  | 167 => ⟨4,205060⟩
  | 175 => ⟨1,84⟩
  | 176 => ⟨1,84⟩
  | 182 => ⟨2,69⟩
  | 183 => ⟨2,69⟩
  | 185 => ⟨5,74565⟩
  | 189 => ⟨3,4165⟩
  | 190 => ⟨3,4165⟩
  | 191 => ⟨4,74565⟩
  | 195 => ⟨3,9029⟩
  | 196 => ⟨4,135237⟩
  | 197 => ⟨4,135237⟩
  | 200 => ⟨2,837⟩
  | 201 => ⟨2,837⟩
  | 203 => ⟨5,3280965⟩
  | 205 => ⟨1,69⟩
  | 206 => ⟨1,69⟩
  | _ => ⟨0,0⟩
private theorem certified : Certified 2 present take tab data := by decide +kernel

theorem cap {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12) (standard : ¬Extends P)
    (v : Fin 6→V) (once : Function.Injective v) (outside : ∀ i j,P.vertex i≠v j)
    (h01 : G.Adj (v 0) (v 1))
    (h04 : G.Adj (v 0) (v 4))
    (h12 : G.Adj (v 1) (v 2))
    (h23 : G.Adj (v 2) (v 3))
    (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5))
    : (∑ i : Fin 6,contacts P (v (take i)))≤12 := by
  have known (i j) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h04
    · exact h04.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h23.symm
    · exact h34
    · exact h34.symm
    · exact h45
    · exact h45.symm
  exact C16RingPressure.restrict (n:=5) (w:=6) (cap:=6) (upper:=2) G P standard standard
    v once outside present known take (by decide) (by decide) (by decide) tab packed data certified
#print axioms cap
end Triangle

namespace Center13
def take (i : Fin 6) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 6
private def present (i j : Fin 7) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=6) ∨ (i=6 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
  (i=4 ∧ j=5) ∨ (i=5 ∧ j=4))
private def tab (a b : Fin 6) : Nat :=
  match 6*a.val+b.val with
  | 1 => 6
  | 2 => 28
  | 3 => 56
  | 4 => 48
  | 5 => 56
  | 8 => 14
  | 9 => 28
  | 10 => 56
  | 11 => 28
  | 15 => 6
  | 16 => 12
  | 17 => 28
  | 22 => 6
  | 23 => 56
  | 29 => 48
  | _ => 0
private theorem packed : canChoose tab 8 (labels 6 6)=false := by decide +kernel
private def data (a b : Fin 6) (d : Fin 6) : Segment :=
  match 36*a.val+6*b.val+d.val with
  | 7 => ⟨1,16⟩
  | 8 => ⟨1,16⟩
  | 14 => ⟨2,784⟩
  | 15 => ⟨3,12816⟩
  | 16 => ⟨3,12816⟩
  | 21 => ⟨3,17168⟩
  | 22 => ⟨4,274960⟩
  | 23 => ⟨4,274960⟩
  | 28 => ⟨4,344848⟩
  | 29 => ⟨5,5517840⟩
  | 33 => ⟨3,25104⟩
  | 34 => ⟨3,25104⟩
  | 35 => ⟨4,402192⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨1,1⟩
  | 49 => ⟨1,49⟩
  | 50 => ⟨2,801⟩
  | 51 => ⟨2,801⟩
  | 56 => ⟨2,1073⟩
  | 57 => ⟨3,17185⟩
  | 58 => ⟨3,17185⟩
  | 63 => ⟨3,21553⟩
  | 64 => ⟨4,344865⟩
  | 65 => ⟨4,344865⟩
  | 68 => ⟨2,1569⟩
  | 69 => ⟨2,1569⟩
  | 70 => ⟨3,25137⟩
  | 74 => ⟨2,19⟩
  | 75 => ⟨3,291⟩
  | 76 => ⟨3,291⟩
  | 79 => ⟨1,19⟩
  | 80 => ⟨2,291⟩
  | 81 => ⟨2,291⟩
  | 91 => ⟨1,67⟩
  | 92 => ⟨1,67⟩
  | 98 => ⟨2,1347⟩
  | 99 => ⟨2,1347⟩
  | 104 => ⟨2,1571⟩
  | 105 => ⟨3,25107⟩
  | 106 => ⟨3,25107⟩
  | 111 => ⟨3,308⟩
  | 112 => ⟨4,4660⟩
  | 113 => ⟨4,4660⟩
  | 116 => ⟨2,308⟩
  | 117 => ⟨3,4660⟩
  | 118 => ⟨3,4660⟩
  | 121 => ⟨1,52⟩
  | 122 => ⟨1,52⟩
  | 133 => ⟨1,84⟩
  | 134 => ⟨1,84⟩
  | 141 => ⟨3,25140⟩
  | 142 => ⟨4,401716⟩
  | 143 => ⟨4,401716⟩
  | 148 => ⟨4,4933⟩
  | 149 => ⟨5,74565⟩
  | 153 => ⟨3,4933⟩
  | 154 => ⟨4,74565⟩
  | 155 => ⟨4,74565⟩
  | 158 => ⟨2,837⟩
  | 159 => ⟨2,837⟩
  | 163 => ⟨1,69⟩
  | 164 => ⟨1,69⟩
  | 178 => ⟨4,402245⟩
  | 179 => ⟨5,6427461⟩
  | 183 => ⟨3,294⟩
  | 184 => ⟨3,294⟩
  | 185 => ⟨4,4902⟩
  | 188 => ⟨2,294⟩
  | 189 => ⟨2,294⟩
  | 190 => ⟨3,4902⟩
  | 194 => ⟨2,806⟩
  | 195 => ⟨3,12582⟩
  | 196 => ⟨3,12582⟩
  | 201 => ⟨3,17190⟩
  | 202 => ⟨4,274726⟩
  | 203 => ⟨4,274726⟩
  | 208 => ⟨4,344870⟩
  | 209 => ⟨5,5517606⟩
  | _ => ⟨0,0⟩
private theorem certified : Certified 2 present take tab data := by decide +kernel

theorem cap {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12) (standard : ¬Extends P)
    (v : Fin 7→V) (once : Function.Injective v) (outside : ∀ i j,P.vertex i≠v j)
    (h01 : G.Adj (v 0) (v 1))
    (h12 : G.Adj (v 1) (v 2))
    (h13 : G.Adj (v 1) (v 3))
    (h23 : G.Adj (v 2) (v 3))
    (h26 : G.Adj (v 2) (v 6))
    (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5))
    : (∑ i : Fin 6,contacts P (v (take i)))≤14 := by
  have known (i j) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h13
    · exact h13.symm
    · exact h23
    · exact h23.symm
    · exact h26
    · exact h26.symm
    · exact h34
    · exact h34.symm
    · exact h45
    · exact h45.symm
  exact C16RingPressure.restrict (n:=6) (w:=6) (cap:=7) (upper:=2) G P standard standard
    v once outside present known take (by decide) (by decide) (by decide) tab packed data certified
#print axioms cap
end Center13

namespace Center14
def take (i : Fin 6) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 6
private def present (i j : Fin 7) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=1 ∧ j=4) ∨ (i=4 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=6) ∨ (i=6 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
  (i=4 ∧ j=5) ∨ (i=5 ∧ j=4))
private def tab (a b : Fin 6) : Nat :=
  match 6*a.val+b.val with
  | 1 => 6
  | 2 => 24
  | 3 => 60
  | 4 => 56
  | 5 => 56
  | 8 => 12
  | 9 => 30
  | 10 => 60
  | 11 => 60
  | 15 => 30
  | 16 => 60
  | 17 => 60
  | 22 => 6
  | 23 => 24
  | 29 => 48
  | _ => 0
private theorem packed : canChoose tab 8 (labels 6 6)=false := by decide +kernel
private def data (a b : Fin 6) (d : Fin 6) : Segment :=
  match 36*a.val+6*b.val+d.val with
  | 7 => ⟨1,16⟩
  | 8 => ⟨1,16⟩
  | 15 => ⟨3,12816⟩
  | 16 => ⟨3,12816⟩
  | 20 => ⟨2,1040⟩
  | 21 => ⟨2,1040⟩
  | 22 => ⟨4,274960⟩
  | 23 => ⟨4,274960⟩
  | 27 => ⟨3,21520⟩
  | 28 => ⟨3,21520⟩
  | 29 => ⟨5,5517840⟩
  | 33 => ⟨3,25104⟩
  | 34 => ⟨3,25104⟩
  | 35 => ⟨5,6435856⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨1,1⟩
  | 50 => ⟨2,801⟩
  | 51 => ⟨2,801⟩
  | 55 => ⟨1,65⟩
  | 56 => ⟨1,65⟩
  | 57 => ⟨3,17185⟩
  | 58 => ⟨3,17185⟩
  | 62 => ⟨2,1345⟩
  | 63 => ⟨2,1345⟩
  | 64 => ⟨4,344865⟩
  | 65 => ⟨4,344865⟩
  | 68 => ⟨2,1569⟩
  | 69 => ⟨2,1569⟩
  | 70 => ⟨4,402241⟩
  | 71 => ⟨4,402241⟩
  | 75 => ⟨3,291⟩
  | 76 => ⟨3,291⟩
  | 80 => ⟨2,291⟩
  | 81 => ⟨2,291⟩
  | 91 => ⟨1,67⟩
  | 92 => ⟨1,67⟩
  | 93 => ⟨3,16675⟩
  | 94 => ⟨3,16675⟩
  | 98 => ⟨2,1347⟩
  | 99 => ⟨2,1347⟩
  | 100 => ⟨4,344355⟩
  | 101 => ⟨4,344355⟩
  | 104 => ⟨2,1571⟩
  | 105 => ⟨2,1571⟩
  | 106 => ⟨4,401731⟩
  | 107 => ⟨4,401731⟩
  | 110 => ⟨2,20⟩
  | 111 => ⟨2,20⟩
  | 112 => ⟨4,4660⟩
  | 113 => ⟨4,4660⟩
  | 115 => ⟨1,20⟩
  | 116 => ⟨1,20⟩
  | 117 => ⟨3,4660⟩
  | 118 => ⟨3,4660⟩
  | 121 => ⟨1,52⟩
  | 122 => ⟨1,52⟩
  | 123 => ⟨3,12820⟩
  | 124 => ⟨3,12820⟩
  | 133 => ⟨1,84⟩
  | 134 => ⟨1,84⟩
  | 141 => ⟨3,25108⟩
  | 142 => ⟨3,25108⟩
  | 147 => ⟨3,325⟩
  | 148 => ⟨3,325⟩
  | 149 => ⟨5,74565⟩
  | 152 => ⟨2,325⟩
  | 153 => ⟨2,325⟩
  | 154 => ⟨4,74565⟩
  | 155 => ⟨4,74565⟩
  | 158 => ⟨2,837⟩
  | 159 => ⟨2,837⟩
  | 160 => ⟨4,205125⟩
  | 161 => ⟨4,205125⟩
  | 163 => ⟨1,69⟩
  | 164 => ⟨1,69⟩
  | 178 => ⟨4,401733⟩
  | 179 => ⟨4,401733⟩
  | 183 => ⟨3,294⟩
  | 184 => ⟨3,294⟩
  | 185 => ⟨5,82726⟩
  | 188 => ⟨2,294⟩
  | 189 => ⟨2,294⟩
  | 190 => ⟨4,82726⟩
  | 191 => ⟨4,82726⟩
  | 194 => ⟨2,806⟩
  | 195 => ⟨2,806⟩
  | 196 => ⟨4,213286⟩
  | 197 => ⟨4,213286⟩
  | 201 => ⟨3,16678⟩
  | 202 => ⟨3,16678⟩
  | 208 => ⟨4,344358⟩
  | 209 => ⟨4,344358⟩
  | _ => ⟨0,0⟩
private theorem certified : Certified 2 present take tab data := by decide +kernel

theorem cap {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12) (standard : ¬Extends P)
    (v : Fin 7→V) (once : Function.Injective v) (outside : ∀ i j,P.vertex i≠v j)
    (h01 : G.Adj (v 0) (v 1))
    (h12 : G.Adj (v 1) (v 2))
    (h14 : G.Adj (v 1) (v 4))
    (h23 : G.Adj (v 2) (v 3))
    (h26 : G.Adj (v 2) (v 6))
    (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5))
    : (∑ i : Fin 6,contacts P (v (take i)))≤14 := by
  have known (i j) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h14
    · exact h14.symm
    · exact h23
    · exact h23.symm
    · exact h26
    · exact h26.symm
    · exact h34
    · exact h34.symm
    · exact h45
    · exact h45.symm
  exact C16RingPressure.restrict (n:=6) (w:=6) (cap:=7) (upper:=2) G P standard standard
    v once outside present known take (by decide) (by decide) (by decide) tab packed data certified
#print axioms cap
end Center14

end Erdos556External.C14GeomBase
