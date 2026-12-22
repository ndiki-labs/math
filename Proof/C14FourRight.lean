module
import all C14FourCover
namespace Erdos556External.C14FourRight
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
  (i=3 ∧ j=4) ∨ (i=4 ∧ j=3) ∨
  (i=4 ∧ j=5) ∨ (i=5 ∧ j=4))
private def tab3 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 124
  | 3 => 124
  | 4 => 56
  | 7 => 62
  | 8 => 62
  | 9 => 28
  | 13 => 14
  | 14 => 30
  | 19 => 30
  | _ => 0
private def data3 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 16 => ⟨3,21008⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 19 => ⟨5,5517840⟩
  | 20 => ⟨5,5517840⟩
  | 23 => ⟨3,12816⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨5,3428880⟩
  | 26 => ⟨5,3428880⟩
  | 27 => ⟨5,3428880⟩
  | 31 => ⟨4,283152⟩
  | 32 => ⟨4,283152⟩
  | 33 => ⟨4,283152⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 50 => ⟨2,1313⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 53 => ⟨4,344865⟩
  | 54 => ⟨4,344865⟩
  | 57 => ⟨2,801⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨4,214305⟩
  | 60 => ⟨4,214305⟩
  | 61 => ⟨4,214305⟩
  | 65 => ⟨3,17697⟩
  | 66 => ⟨3,17697⟩
  | 67 => ⟨3,17697⟩
  | 72 => ⟨3,293⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨5,74565⟩
  | 75 => ⟨5,74565⟩
  | 76 => ⟨5,74565⟩
  | 78 => ⟨2,293⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨4,74565⟩
  | 81 => ⟨4,74565⟩
  | 82 => ⟨4,74565⟩
  | 92 => ⟨2,837⟩
  | 93 => ⟨2,837⟩
  | 94 => ⟨2,837⟩
  | 99 => ⟨1,69⟩
  | 100 => ⟨1,69⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 107 => ⟨3,291⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨5,75075⟩
  | 110 => ⟨5,75075⟩
  | 111 => ⟨5,75075⟩
  | 113 => ⟨2,291⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨4,75075⟩
  | 116 => ⟨4,75075⟩
  | 117 => ⟨4,75075⟩
  | 120 => ⟨2,1347⟩
  | 121 => ⟨2,1347⟩
  | 122 => ⟨2,1347⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 136 => ⟨3,17699⟩
  | 137 => ⟨3,17699⟩
  | 143 => ⟨4,4692⟩
  | 144 => ⟨4,4692⟩
  | 145 => ⟨4,4692⟩
  | 149 => ⟨3,4692⟩
  | 150 => ⟨3,4692⟩
  | 151 => ⟨3,4692⟩
  | 155 => ⟨1,84⟩
  | 156 => ⟨1,84⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨3,12884⟩
  | 164 => ⟨3,12884⟩
  | 165 => ⟨3,12884⟩
  | _ => ⟨0,0⟩
private theorem cert3 : Certified 3 present rows tab3 data3 := by decide +kernel
private def plan36 (i : Nat) : Nat :=
  match i with
  | 0 => 737185037342664817765161778601341698151749532730576150723634169632
  | 1 => 526560353552957746439050491776241911497412580521360395426278499327
  | 2 => 421228276148825590810534128657738438109290508437207722177380876276
  | 3 => 1684641733919239964091235760014050298004383812114918300804252172118
  | 4 => 210272663569805112076340462150776593680199225606949450291103137637
  | _ => 0
private theorem all36 : All 11 10 6 tab3 plan36 := by
  intro i
  fin_cases i <;> decide +kernel
private def tab2 (a b : Fin 5) : Nat :=
  match 5*a.val+b.val with
  | 1 => 6
  | 2 => 120
  | 3 => 120
  | 4 => 48
  | 7 => 60
  | 8 => 60
  | 9 => 24
  | 13 => 12
  | 14 => 30
  | 19 => 30
  | _ => 0
private def data2 (a b : Fin 5) (d : Fin 7) : Segment :=
  match 35*a.val+7*b.val+d.val with
  | 8 => ⟨1,16⟩
  | 9 => ⟨1,16⟩
  | 17 => ⟨3,21008⟩
  | 18 => ⟨3,21008⟩
  | 19 => ⟨5,5517840⟩
  | 20 => ⟨5,5517840⟩
  | 24 => ⟨3,12816⟩
  | 25 => ⟨3,12816⟩
  | 26 => ⟨5,3428880⟩
  | 27 => ⟨5,3428880⟩
  | 32 => ⟨4,283152⟩
  | 33 => ⟨4,283152⟩
  | 36 => ⟨1,1⟩
  | 37 => ⟨1,1⟩
  | 51 => ⟨2,1313⟩
  | 52 => ⟨2,1313⟩
  | 53 => ⟨4,344865⟩
  | 54 => ⟨4,344865⟩
  | 58 => ⟨2,801⟩
  | 59 => ⟨2,801⟩
  | 60 => ⟨4,214305⟩
  | 61 => ⟨4,214305⟩
  | 66 => ⟨3,17697⟩
  | 67 => ⟨3,17697⟩
  | 73 => ⟨3,293⟩
  | 74 => ⟨3,293⟩
  | 75 => ⟨5,74565⟩
  | 76 => ⟨5,74565⟩
  | 79 => ⟨2,293⟩
  | 80 => ⟨2,293⟩
  | 81 => ⟨4,74565⟩
  | 82 => ⟨4,74565⟩
  | 93 => ⟨2,837⟩
  | 94 => ⟨2,837⟩
  | 99 => ⟨1,69⟩
  | 100 => ⟨1,69⟩
  | 101 => ⟨3,17189⟩
  | 102 => ⟨3,17189⟩
  | 108 => ⟨3,291⟩
  | 109 => ⟨3,291⟩
  | 110 => ⟨5,75075⟩
  | 111 => ⟨5,75075⟩
  | 114 => ⟨2,291⟩
  | 115 => ⟨2,291⟩
  | 116 => ⟨4,75075⟩
  | 117 => ⟨4,75075⟩
  | 121 => ⟨2,1347⟩
  | 122 => ⟨2,1347⟩
  | 134 => ⟨1,67⟩
  | 135 => ⟨1,67⟩
  | 136 => ⟨3,17699⟩
  | 137 => ⟨3,17699⟩
  | 144 => ⟨4,4692⟩
  | 145 => ⟨4,4692⟩
  | 150 => ⟨3,4692⟩
  | 151 => ⟨3,4692⟩
  | 155 => ⟨1,84⟩
  | 156 => ⟨1,84⟩
  | 157 => ⟨3,21044⟩
  | 158 => ⟨3,21044⟩
  | 162 => ⟨1,52⟩
  | 163 => ⟨1,52⟩
  | 164 => ⟨3,12884⟩
  | 165 => ⟨3,12884⟩
  | _ => ⟨0,0⟩
private theorem cert2 : Certified 2 present rows tab2 data2 := by decide +kernel
private def plan26 (i : Nat) : Nat :=
  match i with
  | 0 => 500052353595565332364569453475620719813478815196420540496691289715484960
  | 1 => 662566490836297436528745194047836587647002348531981148970194576882440447
  | 2 => 552116644002663799474007543486687768213173886738612155483992603908999155
  | 3 => 551769008145743097673932303487587543287669377084266827707203789770850166
  | 4 => 1766476575784374633260917731647570192058218426157949767864148892569304949
  | 5 => 220513828479888623760052245665701198105297786338198790112960603798634329
  | _ => 0
private theorem all26 : All 12 13 6 tab2 plan26 := by
  intro i
  fin_cases i <;> decide +kernel
private def plan27 (i : Nat) : Nat :=
  match i with
  | 0 => 883422689870671369043691923753341497200705400594629998769566856338839584
  | 1 => 662548060903539252751532046751084369384159350558645426400974788333307903
  | 2 => 551794283079600399685898696509814001771517258200591292947657495810578421
  | 3 => 1766532096395296042594040086212257820772465381387222828472073792911769495
  | 4 => 132115533396629305442021526770505666808709163575554888508624217654165385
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
    (h23 : G.Adj (v 2) (v 3))
    (h25 : G.Adj (v 2) (v 5))
    (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5))
    : (∑ a : Fin 5,contacts P (v (rows a)))≤p+2 := by
  have known (i j : Fin 6) (hit : present i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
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
    · exact h45
    · exact h45.symm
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
end Erdos556External.C14FourRight
