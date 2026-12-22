module
import all C14Wide
namespace Erdos556External.C14GeomPair
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 32768
universe u

namespace Both
def take (i : Fin 5) : Fin 8 :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | _ => 7
private def present (i j : Fin 8) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=0 ∧ j=6) ∨ (i=6 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=7) ∨ (i=7 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
  (i=4 ∧ j=5) ∨ (i=5 ∧ j=4) ∨
  (i=5 ∧ j=6) ∨ (i=6 ∧ j=5))
private def tab (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 108
  | 2 => 56
  | 3 => 108
  | 4 => 396
  | 7 => 198
  | 8 => 56
  | 9 => 396
  | 13 => 108
  | 14 => 216
  | 19 => 112
  | _ => 0
open C14Wide
private def branch (a : Label 5 12) : Bool := search tab 13
  ((choices 5 12).filter (fun b=>decide (number a<number b) && near tab a b))

private def nextChoice (a b : Label 5 12) : Bool := search tab 12
  (((choices 5 12).filter (fun x=>decide (number a<number x) && near tab a x)).filter
     (fun x=>decide (number b<number x) && near tab b x))

private theorem row0_0 : branch (0,0)=false := by decide +kernel
private theorem row0_1 : branch (0,1)=false := by decide +kernel
private theorem row0_2 : branch (0,2)=false := by decide +kernel
private theorem row0_3 : branch (0,3)=false := by decide +kernel
private theorem row0_4 : branch (0,4)=false := by decide +kernel
private theorem row0_5 : branch (0,5)=false := by decide +kernel
private theorem row0_6 : branch (0,6)=false := by decide +kernel
private theorem row0_7 : branch (0,7)=false := by decide +kernel
private theorem row0_8 : branch (0,8)=false := by decide +kernel
private theorem row0_9 : branch (0,9)=false := by decide +kernel
private theorem row0_10 : branch (0,10)=false := by decide +kernel
private theorem row0_11 : branch (0,11)=false := by decide +kernel
private theorem row1_0 : branch (1,0)=false := by decide +kernel
private theorem row1_1 : branch (1,1)=false := by decide +kernel
private theorem row1_2 : branch (1,2)=false := by decide +kernel
private theorem row1_3 : branch (1,3)=false := by decide +kernel
private theorem row1_4 : branch (1,4)=false := by decide +kernel
private theorem row1_5 : branch (1,5)=false := by decide +kernel
private theorem row1_6 : branch (1,6)=false := by decide +kernel
private theorem row1_7 : branch (1,7)=false := by decide +kernel
private theorem row1_8 : branch (1,8)=false := by decide +kernel
private theorem row1_9 : branch (1,9)=false := by decide +kernel
private theorem row1_10 : branch (1,10)=false := by decide +kernel
private theorem row1_11 : branch (1,11)=false := by decide +kernel
private theorem row2_0 : branch (2,0)=false := by decide +kernel
private theorem row2_1 : branch (2,1)=false := by decide +kernel
private theorem row2_2 : branch (2,2)=false := by decide +kernel
private theorem row2_3 : branch (2,3)=false := by decide +kernel
private theorem row2_4 : branch (2,4)=false := by decide +kernel
private theorem row2_5 : branch (2,5)=false := by decide +kernel
private theorem row2_6 : branch (2,6)=false := by decide +kernel
private theorem row2_7 : branch (2,7)=false := by decide +kernel
private theorem row2_8 : branch (2,8)=false := by decide +kernel
private theorem row2_9 : branch (2,9)=false := by decide +kernel
private theorem row2_10 : branch (2,10)=false := by decide +kernel
private theorem row2_11 : branch (2,11)=false := by decide +kernel
private theorem row3_0 : branch (3,0)=false := by decide +kernel
private theorem row3_1 : branch (3,1)=false := by decide +kernel
private theorem row3_2 : branch (3,2)=false := by decide +kernel
private theorem row3_3 : branch (3,3)=false := by decide +kernel
private theorem row3_4 : branch (3,4)=false := by decide +kernel
private theorem row3_5 : branch (3,5)=false := by decide +kernel
private theorem row3_6 : branch (3,6)=false := by decide +kernel
private theorem row3_7 : branch (3,7)=false := by decide +kernel
private theorem row3_8 : branch (3,8)=false := by decide +kernel
private theorem row3_9 : branch (3,9)=false := by decide +kernel
private theorem row3_10 : branch (3,10)=false := by decide +kernel
private theorem row3_11 : branch (3,11)=false := by decide +kernel
private theorem row4_0 : branch (4,0)=false := by decide +kernel
private theorem row4_1 : branch (4,1)=false := by decide +kernel
private theorem row4_2 : branch (4,2)=false := by decide +kernel
private theorem row4_3 : branch (4,3)=false := by decide +kernel
private theorem row4_4 : branch (4,4)=false := by decide +kernel
private theorem row4_5 : branch (4,5)=false := by decide +kernel
private theorem row4_6 : branch (4,6)=false := by decide +kernel
private theorem row4_7 : branch (4,7)=false := by decide +kernel
private theorem row4_8 : branch (4,8)=false := by decide +kernel
private theorem row4_9 : branch (4,9)=false := by decide +kernel
private theorem row4_10 : branch (4,10)=false := by decide +kernel
private theorem row4_11 : branch (4,11)=false := by decide +kernel
private theorem every (a : Label 5 12) : branch a=false := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j
  · exact row0_0
  · exact row0_1
  · exact row0_2
  · exact row0_3
  · exact row0_4
  · exact row0_5
  · exact row0_6
  · exact row0_7
  · exact row0_8
  · exact row0_9
  · exact row0_10
  · exact row0_11
  · exact row1_0
  · exact row1_1
  · exact row1_2
  · exact row1_3
  · exact row1_4
  · exact row1_5
  · exact row1_6
  · exact row1_7
  · exact row1_8
  · exact row1_9
  · exact row1_10
  · exact row1_11
  · exact row2_0
  · exact row2_1
  · exact row2_2
  · exact row2_3
  · exact row2_4
  · exact row2_5
  · exact row2_6
  · exact row2_7
  · exact row2_8
  · exact row2_9
  · exact row2_10
  · exact row2_11
  · exact row3_0
  · exact row3_1
  · exact row3_2
  · exact row3_3
  · exact row3_4
  · exact row3_5
  · exact row3_6
  · exact row3_7
  · exact row3_8
  · exact row3_9
  · exact row3_10
  · exact row3_11
  · exact row4_0
  · exact row4_1
  · exact row4_2
  · exact row4_3
  · exact row4_4
  · exact row4_5
  · exact row4_6
  · exact row4_7
  · exact row4_8
  · exact row4_9
  · exact row4_10
  · exact row4_11
private theorem packed : search tab 14 (choices 5 12)=false := by
  unfold search
  have empty : (choices 5 12).any branch=false := by
    rw [Bool.eq_false_iff]
    intro yes
    obtain ⟨a,_,hit⟩ := List.any_eq_true.mp yes
    rw [every] at hit
    contradiction
  change (_ && (choices 5 12).any branch)=false
  rw [empty,Bool.and_false]
private def data (a b : Fin 5) (d : Fin 12) : Segment :=
  match 60*a.val+12*b.val+d.val with
  | 14 => ⟨2,801⟩
  | 15 => ⟨2,801⟩
  | 17 => ⟨5,3429889⟩
  | 18 => ⟨5,3429889⟩
  | 27 => ⟨3,17185⟩
  | 28 => ⟨4,284161⟩
  | 29 => ⟨4,284161⟩
  | 38 => ⟨2,1537⟩
  | 39 => ⟨2,1537⟩
  | 41 => ⟨5,6636321⟩
  | 42 => ⟨5,6636321⟩
  | 50 => ⟨2,1825⟩
  | 51 => ⟨2,1825⟩
  | 55 => ⟨7,1916032513⟩
  | 56 => ⟨7,1916032513⟩
  | 62 => ⟨2,291⟩
  | 63 => ⟨2,291⟩
  | 65 => ⟨5,1074499⟩
  | 66 => ⟨5,1074499⟩
  | 85 => ⟨1,67⟩
  | 86 => ⟨1,67⟩
  | 90 => ⟨6,72745251⟩
  | 91 => ⟨6,72745251⟩
  | 99 => ⟨3,25923⟩
  | 100 => ⟨4,393507⟩
  | 101 => ⟨4,393507⟩
  | 110 => ⟨2,1827⟩
  | 111 => ⟨2,1827⟩
  | 115 => ⟨7,1913677123⟩
  | 116 => ⟨7,1913677123⟩
  | 123 => ⟨3,4660⟩
  | 124 => ⟨4,67156⟩
  | 125 => ⟨4,67156⟩
  | 133 => ⟨1,52⟩
  | 134 => ⟨1,52⟩
  | 138 => ⟨6,52495956⟩
  | 139 => ⟨6,52495956⟩
  | 158 => ⟨2,1620⟩
  | 159 => ⟨2,1620⟩
  | 161 => ⟨5,6296116⟩
  | 162 => ⟨5,6296116⟩
  | 171 => ⟨3,29236⟩
  | 172 => ⟨3,29236⟩
  | 174 => ⟨6,119604820⟩
  | 175 => ⟨6,119604820⟩
  | 182 => ⟨2,262⟩
  | 183 => ⟨2,262⟩
  | 185 => ⟨5,1193046⟩
  | 186 => ⟨5,1193046⟩
  | 195 => ⟨3,13398⟩
  | 196 => ⟨4,205062⟩
  | 197 => ⟨4,205062⟩
  | 206 => ⟨2,1110⟩
  | 207 => ⟨2,1110⟩
  | 209 => ⟨5,4399366⟩
  | 210 => ⟨5,4399366⟩
  | 232 => ⟨4,467206⟩
  | 233 => ⟨4,467206⟩
  | 234 => ⟨5,7484502⟩
  | 242 => ⟨2,295⟩
  | 243 => ⟨2,295⟩
  | 247 => ⟨7,275071783⟩
  | 248 => ⟨7,275071783⟩
  | 254 => ⟨2,807⟩
  | 255 => ⟨2,807⟩
  | 259 => ⟨7,878051623⟩
  | 260 => ⟨7,878051623⟩
  | 267 => ⟨3,17191⟩
  | 268 => ⟨3,17191⟩
  | 270 => ⟨6,72745255⟩
  | 271 => ⟨6,72745255⟩
  | 280 => ⟨4,393511⟩
  | 281 => ⟨4,393511⟩
  | 282 => ⟨5,6636327⟩
  | _ => ⟨0,0⟩
private theorem certified : Certified 2 present take tab data := by decide +kernel

theorem cap {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 12) (standard : ¬Extends P)
    (v : Fin 8→V) (once : Function.Injective v) (outside : ∀ i j,P.vertex i≠v j)
    (h01 : G.Adj (v 0) (v 1))
    (h06 : G.Adj (v 0) (v 6))
    (h12 : G.Adj (v 1) (v 2))
    (h23 : G.Adj (v 2) (v 3))
    (h27 : G.Adj (v 2) (v 7))
    (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5))
    (h56 : G.Adj (v 5) (v 6))
    : (∑ i : Fin 5,contacts P (v (take i)))≤13 := by
  have known (i j) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h06
    · exact h06.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h23.symm
    · exact h27
    · exact h27.symm
    · exact h34
    · exact h34.symm
    · exact h45
    · exact h45.symm
    · exact h56
    · exact h56.symm
  exact C14Wide.restrict G P standard standard v once outside present known take tab packed data certified
#print axioms cap
end Both

end Erdos556External.C14GeomPair
