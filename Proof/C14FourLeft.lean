module
import all C14FourCover
namespace Erdos556External.C14FourLeft
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock C16RingPressure
open PathDoubleSweep (contacts)
open ShortExteriorSplice (ExtendsBy)
open C14FourCover
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
universe u

private def present (i j : Fin 6) : Bool := decide (
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨
  (i=0 ∧ j=5) ∨ (i=5 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=5) ∨ (i=5 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
private def tab3 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 30
  | 2 => 30
  | 3 => 28
  | 4 => 56
  | 7 => 14
  | 8 => 62
  | 9 => 124
  | 13 => 62
  | 14 => 124
  | 19 => 6
  | _ => 0
private def data3 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨3,4688⟩
  | 10 => ⟨3,4688⟩
  | 11 => ⟨3,4688⟩
  | 15 => ⟨1,80⟩
  | 16 => ⟨1,80⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 23 => ⟨3,12880⟩
  | 24 => ⟨3,12880⟩
  | 25 => ⟨3,12880⟩
  | 31 => ⟨4,275024⟩
  | 32 => ⟨4,275024⟩
  | 33 => ⟨4,275024⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨3,1313⟩
  | 38 => ⟨3,1313⟩
  | 39 => ⟨3,1313⟩
  | 50 => ⟨2,1313⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 57 => ⟨2,801⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 60 => ⟨4,206081⟩
  | 61 => ⟨4,206081⟩
  | 65 => ⟨3,17185⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 68 => ⟨5,4400385⟩
  | 69 => ⟨5,4400385⟩
  | 71 => ⟨1,5⟩
  | 72 => ⟨3,293⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨3,293⟩
  | 78 => ⟨2,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 92 => ⟨2,805⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 95 => ⟨4,205061⟩
  | 96 => ⟨4,205061⟩
  | 100 => ⟨3,17189⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨5,4399365⟩
  | 104 => ⟨5,4399365⟩
  | 107 => ⟨3,1315⟩
  | 108 => ⟨3,1315⟩
  | 109 => ⟨3,1315⟩
  | 113 => ⟨2,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨4,66851⟩
  | 116 => ⟨4,66851⟩
  | 117 => ⟨4,66851⟩
  | 120 => ⟨2,1315⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 123 => ⟨4,327971⟩
  | 124 => ⟨4,327971⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 143 => ⟨4,21044⟩
  | 144 => ⟨4,21044⟩
  | 145 => ⟨4,21044⟩
  | 149 => ⟨3,4660⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨5,1069620⟩
  | 152 => ⟨5,1069620⟩
  | 153 => ⟨5,1069620⟩
  | 156 => ⟨3,21044⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨5,5247540⟩
  | 160 => ⟨5,5247540⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert3 : Certified 3 present rows tab3 data3 := by decide +kernel
private def plan36 (i : Nat) : Nat :=
  match i with
  | 0 => 572634619273250406838197603855182469420878289063564313959565897712
  | 1 => 671364955467541452228332884238830036098880964980006561836567834623
  | 2 => 526545386003217302152271730689005699353232923927545150207209701363
  | 3 => 1680993912865561600403186973044407904013982384377186663922332073971
  | 4 => 128538970712161647654331010253220634140369573376765491954179899382
  | _ => 0
private theorem all36 : All 11 10 6 tab3 plan36 := by
  intro i
  fin_cases i <;> decide +kernel
private def tab2 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 30
  | 2 => 30
  | 3 => 24
  | 4 => 48
  | 7 => 12
  | 8 => 60
  | 9 => 120
  | 13 => 60
  | 14 => 120
  | 19 => 6
  | _ => 0
private def data2 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 10 => ⟨3,4688⟩
  | 11 => ⟨3,4688⟩
  | 15 => ⟨1,80⟩
  | 16 => ⟨1,80⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 24 => ⟨3,12880⟩
  | 25 => ⟨3,12880⟩
  | 32 => ⟨4,275024⟩
  | 33 => ⟨4,275024⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨3,1313⟩
  | 39 => ⟨3,1313⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 60 => ⟨4,206081⟩
  | 61 => ⟨4,206081⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 68 => ⟨5,4400385⟩
  | 69 => ⟨5,4400385⟩
  | 71 => ⟨1,5⟩
  | 72 => ⟨1,5⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨3,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 95 => ⟨4,205061⟩
  | 96 => ⟨4,205061⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨5,4399365⟩
  | 104 => ⟨5,4399365⟩
  | 108 => ⟨3,1315⟩
  | 109 => ⟨3,1315⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 116 => ⟨4,66851⟩
  | 117 => ⟨4,66851⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 123 => ⟨4,327971⟩
  | 124 => ⟨4,327971⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 144 => ⟨4,21044⟩
  | 145 => ⟨4,21044⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 152 => ⟨5,1069620⟩
  | 153 => ⟨5,1069620⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨5,5247540⟩
  | 160 => ⟨5,5247540⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert2 : Certified 2 present rows tab2 data2 := by decide +kernel
private def plan26 (i : Nat) : Nat :=
  match i with
  | 0 => 1042162697897650140454342451214738807405737672177785107662943787760762864
  | 1 => 821306814781116416750386677900215036795937003517062385646423060401893375
  | 2 => 724665566308868384212501503271644941993680321885448053862906609326632947
  | 3 => 438891079083045657516991227676907355914103068168576080449410288559783924
  | 4 => 1764053462700647197412238459575293997325380254836970937526965453958676468
  | 5 => 128799457907724071260875481286709840470161017976768167991373020475111540
  | _ => 0
private theorem all26 : All 12 13 6 tab2 plan26 := by
  intro i
  fin_cases i <;> decide +kernel
private def plan27 (i : Nat) : Nat :=
  match i with
  | 0 => 1055966414364030568975745307809716491390071869572850133052306494728848160
  | 1 => 841997044951960838531438520181440610549078893919138349983654203382640639
  | 2 => 659748648001382583377080630505175877882227723706752374023730349357547508
  | 3 => 1763595144404346855910806969342473677223751277366400912533936770116747253
  | 4 => 128342823423771841753661734701319600616624248141327587385427897176031221
  | _ => 0
private theorem all27 : All 12 13 7 tab2 plan27 := by
  intro i
  fin_cases i <;> decide +kernel

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (standard : ¬Extends P) (absent : ¬ExtendsBy P (13-p))
    (v : Fin 6→V) (once : Function.Injective v) (out : ∀ i j,P.vertex i≠v j)
    (start finish : Fin (p+1)) (lo : 8≤p) (hi : p≤11)
    (sep : start.val+6=finish.val ∨ (p=11 ∧ start.val+7=finish.val))
    (enter : G.Adj (P.vertex start) (v 0)) (leave : G.Adj (v 4) (P.vertex finish))
    (h01 : G.Adj (v 0) (v 1))
    (h05 : G.Adj (v 0) (v 5))
    (h12 : G.Adj (v 1) (v 2))
    (h23 : G.Adj (v 2) (v 3))
    (h25 : G.Adj (v 2) (v 5))
    (h34 : G.Adj (v 3) (v 4))
    : (∑ a : Fin 5,contacts P (v (rows a)))≤p+2 := by
  have known (i j : Fin 6) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h05
    · exact h05.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h23.symm
    · exact h25
    · exact h25.symm
    · exact h34
    · exact h34.symm
  by_cases short : p≤10
  · have bound := score G P standard (shorter absent (d:=3) (by omega)) v once out
      start finish (w:=11) (by omega) (g:=6) (by omega) enter leave present known tab3 data3 cert3 plan36 all36
    omega
  have two : ¬ExtendsBy P 2 := shorter absent (by omega)
  rcases sep with six|⟨_,seven⟩
  · have bound := score G P standard two v once out start finish (w:=12) (by omega)
      (g:=6) six enter leave present known tab2 data2 cert2 plan26 all26
    omega
  have bound := score G P standard two v once out start finish (w:=12) (by omega)
    (g:=7) seven enter leave present known tab2 data2 cert2 plan27 all27
  omega

#print axioms bound
end Erdos556External.C14FourLeft
