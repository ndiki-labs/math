module
import all C14FourCover
namespace Erdos556External.C14FourInside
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
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=5) ∨ (i=5 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
private def tab3 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 60
  | 3 => 30
  | 4 => 60
  | 7 => 30
  | 8 => 14
  | 9 => 30
  | 13 => 30
  | 14 => 60
  | 19 => 6
  | _ => 0
private def data3 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 16 => ⟨3,21008⟩
  | 17 => ⟨4,336656⟩
  | 18 => ⟨4,336656⟩
  | 19 => ⟨4,336656⟩
  | 22 => ⟨2,784⟩
  | 23 => ⟨2,784⟩
  | 24 => ⟨2,784⟩
  | 25 => ⟨3,12816⟩
  | 30 => ⟨3,17168⟩
  | 31 => ⟨3,17168⟩
  | 32 => ⟨3,17168⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 50 => ⟨2,1313⟩
  | 51 => ⟨3,21041⟩
  | 52 => ⟨3,21041⟩
  | 53 => ⟨3,21041⟩
  | 57 => ⟨1,49⟩
  | 58 => ⟨1,49⟩
  | 59 => ⟨2,801⟩
  | 64 => ⟨2,1073⟩
  | 65 => ⟨2,1073⟩
  | 66 => ⟨2,1073⟩
  | 67 => ⟨3,17185⟩
  | 72 => ⟨3,293⟩
  | 73 => ⟨4,4901⟩
  | 74 => ⟨4,4901⟩
  | 75 => ⟨4,4901⟩
  | 78 => ⟨2,293⟩
  | 79 => ⟨3,4901⟩
  | 80 => ⟨3,4901⟩
  | 81 => ⟨3,4901⟩
  | 92 => ⟨2,805⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 95 => ⟨3,12581⟩
  | 100 => ⟨3,17189⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨4,274725⟩
  | 106 => ⟨2,19⟩
  | 107 => ⟨3,291⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 113 => ⟨2,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 120 => ⟨2,1315⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 123 => ⟨3,21011⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 142 => ⟨3,308⟩
  | 143 => ⟨4,4660⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 148 => ⟨2,308⟩
  | 149 => ⟨3,4660⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 156 => ⟨3,21044⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨4,336180⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert3 : Certified 3 present rows tab3 data3 := by decide +kernel
private def plan36 (i : Nat) : Nat :=
  match i with
  | 0 => 796423452490585011199316287000151973077515315223717042248888959776
  | 1 => 671364955484398410651115955860226704135139232225175661239683248895
  | 2 => 1053122913922633756984530228488408705119278329781596078133712257014
  | 3 => 1679628019399029541402096315347702155160338124427030648060451487623
  | 4 => 132935556629446787503227800891359584593758981015678818081929428856
  | _ => 0
private theorem all36 : All 11 10 6 tab3 plan36 := by
  intro i
  fin_cases i <;> decide +kernel
private def tab2 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 56
  | 3 => 28
  | 4 => 56
  | 7 => 28
  | 8 => 14
  | 9 => 28
  | 13 => 28
  | 14 => 56
  | 19 => 6
  | _ => 0
private def data2 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨4,336656⟩
  | 19 => ⟨4,336656⟩
  | 23 => ⟨2,784⟩
  | 24 => ⟨2,784⟩
  | 25 => ⟨3,12816⟩
  | 31 => ⟨3,17168⟩
  | 32 => ⟨3,17168⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨3,21041⟩
  | 53 => ⟨3,21041⟩
  | 57 => ⟨1,49⟩
  | 58 => ⟨1,49⟩
  | 59 => ⟨2,801⟩
  | 65 => ⟨2,1073⟩
  | 66 => ⟨2,1073⟩
  | 67 => ⟨3,17185⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨4,4901⟩
  | 75 => ⟨4,4901⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨3,4901⟩
  | 81 => ⟨3,4901⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 95 => ⟨3,12581⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨4,274725⟩
  | 107 => ⟨2,19⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 113 => ⟨1,19⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 123 => ⟨3,21011⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 143 => ⟨3,308⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 149 => ⟨2,308⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨4,336180⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert2 : Certified 2 present rows tab2 data2 := by decide +kernel
private def plan26 (i : Nat) : Nat :=
  match i with
  | 0 => 1055750826954882076336025021529747554232574988400886979658911630037959456
  | 1 => 1049064668033308450807407479771167140022933652475356327335167565196698623
  | 2 => 1152591110866629008059639230492514985471982810792489467314537750599038965
  | 3 => 770388895450151880673360585144952887777574646909756844282820927463358298
  | 4 => 1760895782697853960841918711745185334621758396292084527657950778768752487
  | 5 => 132139123272830328834076170586773284417291464132772061367432328131866505
  | _ => 0
private theorem all26 : All 12 13 6 tab2 plan26 := by
  intro i
  fin_cases i <;> decide +kernel
private def plan27 (i : Nat) : Nat :=
  match i with
  | 0 => 1049064760181764140329198455832955739442124568853972016475629382643565344
  | 1 => 1152591215772365331490941735149145998923681240669897822197993925503046399
  | 2 => 1322968387762118330707128788577206367490081338981150234178864060006987766
  | 3 => 1760895782749274013598921548992506835104211850302092139602620156267724647
  | 4 => 132139117924940517540157721053230994965464757108451286234333363308593016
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
    (h12 : G.Adj (v 1) (v 2))
    (h13 : G.Adj (v 1) (v 3))
    (h23 : G.Adj (v 2) (v 3))
    (h25 : G.Adj (v 2) (v 5))
    (h34 : G.Adj (v 3) (v 4))
    : (∑ a : Fin 5,contacts P (v (rows a)))≤p+2 := by
  have known (i j : Fin 6) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h13
    · exact h13.symm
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
end Erdos556External.C14FourInside
