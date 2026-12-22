module
import all C14FourCover
namespace Erdos556External.C14FourPlain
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
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=5) ∨ (i=5 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
private def tab3 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 28
  | 3 => 28
  | 4 => 56
  | 7 => 14
  | 8 => 14
  | 9 => 28
  | 13 => 14
  | 14 => 28
  | 19 => 6
  | _ => 0
private def data3 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 16 => ⟨3,21008⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 23 => ⟨3,12816⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨3,12816⟩
  | 31 => ⟨4,274960⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 50 => ⟨2,1313⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 57 => ⟨2,801⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 65 => ⟨3,17185⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 72 => ⟨3,293⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨3,293⟩
  | 78 => ⟨2,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 92 => ⟨2,805⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 100 => ⟨3,17189⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 107 => ⟨3,291⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 113 => ⟨2,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 120 => ⟨2,1315⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 143 => ⟨4,4660⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 149 => ⟨3,4660⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 156 => ⟨3,21044⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert3 : Certified 3 present rows tab3 data3 := by decide +kernel
private def plan36 (i : Nat) : Nat :=
  match i with
  | 0 => 895153826363389345791203510429919176465956013296589487442641572640
  | 1 => 888571757902728724492954420241290918414283436441458604208635917567
  | 2 => 1053110057437472390237708501006528684984501364135487133694347640824
  | 3 => 1680527887147540521157006259344783256427844097548507907201142095719
  | 4 => 120256810091911458499473993166100819750602379196849411302037127047
  | _ => 0
private theorem all36 : All 11 12 6 tab3 plan36 := by
  intro i
  fin_cases i <;> decide +kernel
private def tab2 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 24
  | 3 => 24
  | 4 => 48
  | 7 => 12
  | 8 => 12
  | 9 => 24
  | 13 => 12
  | 14 => 24
  | 19 => 6
  | _ => 0
private def data2 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨3,12816⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨3,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | _ => ⟨0,0⟩
private theorem cert2 : Certified 2 present rows tab2 data2 := by decide +kernel
private def plan26 (i : Nat) : Nat :=
  match i with
  | 0 => 1169117731791331451646436592868346096815515099403303330847955840172249888
  | 1 => 952440633832934696511217961993736885723672843442568921833675053102020095
  | 2 => 938619911366753686842501164122608272902409372257946280477569055928264435
  | 3 => 1319372607197371058979244170596204366710494870660912032595871149759725430
  | 4 => 1762621214205015737591998326124720218925546973174270114119444685131874168
  | 5 => 126133790770602169764391834153405725803430969178431810729896521634887066
  | _ => 0
private theorem all26 : All 12 15 6 tab2 plan26 := by
  intro i
  fin_cases i <;> decide +kernel
private def plan27 (i : Nat) : Nat :=
  match i with
  | 0 => 952440238909733400983089425228206327982790713226988624080516198205571872
  | 1 => 1173284553930819463938918462467758712219831354801821823398415124071269375
  | 2 => 1431930383297019610430474699966052570935582962921101995461431917458642168
  | 3 => 1762189854841404691375833978753255371311771619802365185271462445945651096
  | 4 => 125668731163513083272748005176624169804440821558369916844781756839100280
  | _ => 0
private theorem all27 : All 12 15 7 tab2 plan27 := by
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
    (h23 : G.Adj (v 2) (v 3))
    (h25 : G.Adj (v 2) (v 5))
    (h34 : G.Adj (v 3) (v 4))
    : (∑ a : Fin 5,contacts P (v (rows a)))≤p+4 := by
  have known (i j : Fin 6) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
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
end Erdos556External.C14FourPlain
