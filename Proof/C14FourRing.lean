module
import all C14FourCover
namespace Erdos556External.C14FourRing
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
  (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨
  (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
  (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨
  (i=2 ∧ j=5) ∨ (i=5 ∧ j=2) ∨
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
private def tab3 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 62
  | 2 => 60
  | 3 => 30
  | 4 => 62
  | 7 => 126
  | 8 => 30
  | 9 => 30
  | 13 => 126
  | 14 => 60
  | 19 => 62
  | _ => 0
private def data3 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 10 => ⟨4,74560⟩
  | 11 => ⟨4,74560⟩
  | 12 => ⟨4,74560⟩
  | 16 => ⟨3,21008⟩
  | 17 => ⟨4,336704⟩
  | 18 => ⟨4,336704⟩
  | 19 => ⟨4,336704⟩
  | 22 => ⟨2,832⟩
  | 23 => ⟨2,832⟩
  | 24 => ⟨2,832⟩
  | 25 => ⟨3,12816⟩
  | 29 => ⟨1,64⟩
  | 30 => ⟨1,64⟩
  | 31 => ⟨4,274960⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 38 => ⟨4,17185⟩
  | 39 => ⟨4,17185⟩
  | 40 => ⟨4,17185⟩
  | 50 => ⟨2,1313⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 53 => ⟨5,5387265⟩
  | 54 => ⟨5,5387265⟩
  | 55 => ⟨5,5387265⟩
  | 57 => ⟨2,801⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 60 => ⟨3,13313⟩
  | 64 => ⟨2,1025⟩
  | 65 => ⟨3,17185⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 72 => ⟨3,293⟩
  | 73 => ⟨4,17189⟩
  | 74 => ⟨4,17189⟩
  | 75 => ⟨4,17189⟩
  | 78 => ⟨2,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 81 => ⟨5,1065765⟩
  | 82 => ⟨5,1065765⟩
  | 83 => ⟨5,1065765⟩
  | 92 => ⟨2,805⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 95 => ⟨5,3408165⟩
  | 96 => ⟨5,3408165⟩
  | 97 => ⟨5,3408165⟩
  | 100 => ⟨3,17189⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨4,262437⟩
  | 106 => ⟨2,67⟩
  | 107 => ⟨2,67⟩
  | 108 => ⟨2,67⟩
  | 109 => ⟨3,291⟩
  | 113 => ⟨2,291⟩
  | 114 => ⟨3,4163⟩
  | 115 => ⟨3,4163⟩
  | 116 => ⟨3,4163⟩
  | 120 => ⟨2,1315⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 123 => ⟨5,5378115⟩
  | 124 => ⟨5,5378115⟩
  | 125 => ⟨5,5378115⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 136 => ⟨4,262435⟩
  | 137 => ⟨4,262435⟩
  | 138 => ⟨4,262435⟩
  | 141 => ⟨1,4⟩
  | 142 => ⟨1,4⟩
  | 143 => ⟨4,4660⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 148 => ⟨2,260⟩
  | 149 => ⟨3,4660⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 156 => ⟨3,21044⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨4,336132⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | 164 => ⟨4,205060⟩
  | 165 => ⟨4,205060⟩
  | 166 => ⟨4,205060⟩
  | _ => ⟨0,0⟩
private theorem cert3 : Certified 3 present rows tab3 data3 := by decide +kernel
private def plan36 (i : Nat) : Nat :=
  match i with
  | 0 => 842497429444945569156721490923560013580066150106642389624987665712
  | 1 => 631872745675062463925951116361111815385199947770075146979304797183
  | 2 => 421249163141960965708413087316331552254509618802439076027851341810
  | 3 => 1680470156934059477334828948738882458229468240911578774804453392371
  | 4 => 239089883853118127136786371871072218222275566249983455393775353847
  | _ => 0
private theorem all36 : All 11 8 6 tab3 plan36 := by
  intro i
  fin_cases i <;> decide +kernel
private def tab2 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 54
  | 2 => 56
  | 3 => 28
  | 4 => 54
  | 7 => 108
  | 8 => 28
  | 9 => 28
  | 13 => 108
  | 14 => 56
  | 19 => 54
  | _ => 0
private def data2 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 11 => ⟨4,74560⟩
  | 12 => ⟨4,74560⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨4,336704⟩
  | 19 => ⟨4,336704⟩
  | 23 => ⟨2,832⟩
  | 24 => ⟨2,832⟩
  | 25 => ⟨3,12816⟩
  | 29 => ⟨1,64⟩
  | 30 => ⟨1,64⟩
  | 32 => ⟨4,274960⟩
  | 33 => ⟨4,274960⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 39 => ⟨4,17185⟩
  | 40 => ⟨4,17185⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 54 => ⟨5,5387265⟩
  | 55 => ⟨5,5387265⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 60 => ⟨3,13313⟩
  | 65 => ⟨2,1025⟩
  | 66 => ⟨3,17185⟩
  | 67 => ⟨3,17185⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨4,17189⟩
  | 75 => ⟨4,17189⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 82 => ⟨5,1065765⟩
  | 83 => ⟨5,1065765⟩
  | 93 => ⟨2,805⟩
  | 94 => ⟨2,805⟩
  | 96 => ⟨5,3408165⟩
  | 97 => ⟨5,3408165⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 103 => ⟨4,262437⟩
  | 107 => ⟨2,67⟩
  | 108 => ⟨2,67⟩
  | 109 => ⟨3,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨3,4163⟩
  | 116 => ⟨3,4163⟩
  | 121 => ⟨2,1315⟩
  | 122 => ⟨2,1315⟩
  | 124 => ⟨5,5378115⟩
  | 125 => ⟨5,5378115⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 137 => ⟨4,262435⟩
  | 138 => ⟨4,262435⟩
  | 141 => ⟨1,4⟩
  | 142 => ⟨1,4⟩
  | 144 => ⟨4,4660⟩
  | 145 => ⟨4,4660⟩
  | 149 => ⟨2,260⟩
  | 150 => ⟨3,4660⟩
  | 151 => ⟨3,4660⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 159 => ⟨4,336132⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | 165 => ⟨4,205060⟩
  | 166 => ⟨4,205060⟩
  | _ => ⟨0,0⟩
private theorem cert2 : Certified 2 present rows tab2 data2 := by decide +kernel
private def plan26 (i : Nat) : Nat :=
  match i with
  | 0 => 993607991918643508177590281879490046280439178142396399373913381844108592
  | 1 => 772994899716674329027906083179255797643942728142568513717533266674656511
  | 2 => 800586460978820624561129203297955872339529929565039080996431221244294642
  | 3 => 328695666344870571896222197246709876530339053102128428606255608136859444
  | 4 => 1762181436231192474012351040578000769841556983929910115279143588180525046
  | 5 => 250703914051167192131195174503654138671664732094920447583737741883441144
  | _ => 0
private theorem all26 : All 12 11 6 tab2 plan26 := by
  intro i
  fin_cases i <;> decide +kernel
private def plan27 (i : Nat) : Nat :=
  match i with
  | 0 => 883422847847341186592477126034130741420811186474106075804870363277575472
  | 1 => 1152581000081553152967897358760323233575286205676860770496818329668236543
  | 2 => 1100828538300717581641444991461555399294858848901016610524366307533518072
  | 3 => 1762181436231190242698844544625240429938793063654598449670673016710365048
  | 4 => 140277653051180363087711632874849911628808152472536910271383780241440759
  | _ => 0
private theorem all27 : All 12 11 7 tab2 plan27 := by
  intro i
  fin_cases i <;> decide +kernel

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (standard : ¬Extends P) (absent : ¬ExtendsBy P (13-p))
    (v : Fin 6→V) (once : Function.Injective v) (out : ∀ i j,P.vertex i≠v j)
    (start finish : Fin (p+1)) (lo : 8≤p) (hi : p≤11)
    (sep : start.val+6=finish.val ∨ (p=11 ∧ start.val+7=finish.val))
    (enter : G.Adj (P.vertex start) (v 0)) (leave : G.Adj (v 4) (P.vertex finish))
    (h01 : G.Adj (v 0) (v 1))
    (h04 : G.Adj (v 0) (v 4))
    (h12 : G.Adj (v 1) (v 2))
    (h23 : G.Adj (v 2) (v 3))
    (h25 : G.Adj (v 2) (v 5))
    (h34 : G.Adj (v 3) (v 4))
    : (∑ a : Fin 5,contacts P (v (rows a)))≤p+0 := by
  have known (i j : Fin 6) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01
    · exact h01.symm
    · exact h04
    · exact h04.symm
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
end Erdos556External.C14FourRing
