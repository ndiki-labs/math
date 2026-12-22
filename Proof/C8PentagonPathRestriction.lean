module
public meta import Lean.PrivateName
import all C8PentagonTightPacking

/-! Christian Hissibini, private. Two vertices with two attachments to a
pentagon cannot be joined outside it by a simple path of length three or four. -/
namespace Erdos556External.C8PentagonPathRestriction
open RamseyC9 ExteriorBlockReduction C8PentagonPair
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "doubleCertified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8PentagonDoubleHits h.getId))

private theorem typeSpacing :
    ∀ (gap : Fin 5) (a b : Fin 5),gap.val=2 ∨ gap.val=3 →
      ∃ i j : Fin 5,(i=a ∨ i=cycleStep a 2) ∧ (j=b ∨ j=cycleStep b 2) ∧
        (cycleStep j gap.val=i ∨ cycleStep i gap.val=j) := by decide +kernel

private theorem stepDistinct (i : Fin 5) (gap : Nat) (shape : gap=2 ∨ gap=3) :
    cycleStep i gap≠i := by
  have all : ∀ j : Fin 5,cycleStep j 2≠j ∧ cycleStep j 3≠j := by decide
  rcases shape with rfl|rfl
  · exact (all i).1
  exact (all i).2

private theorem join {n len : Nat} (G : Graph n) (P : Pentagon G) {x y : Fin n}
    (path : G.SimplePath len x y) (away : ∀ j,path.vertex j∉P.list)
    {gap : Nat} (shape : gap=2 ∨ gap=3) (total : gap+(len+2)=8) (anchor : Fin 5)
    (front : G.Adj (P.vertex (cycleStep anchor gap)) x) (back : G.Adj y (P.vertex anchor)) :
    ContainsExact G 8 := by
  let rimArc := G.path_along_cycle P.vertex P.once P.rim anchor (l:=gap) (by omega)
  obtain ⟨ear,fresh⟩ := G.attach_exterior_path P.vertex P.once (stepDistinct anchor gap shape)
    path (fun j k e=>away j (List.mem_map.mpr ⟨k,List.mem_finRange k,e.symm⟩)) front back
  have assembled := Graph.cycle_of_two_paths rimArc ear (by omega) (by omega) (by
    intro i j iEarly jEarly meet
    by_cases zero : j.val=0
    · have first : ear.vertex j=P.vertex (cycleStep anchor gap) :=
        (congrArg ear.vertex (Fin.ext zero)).trans ear.first
      have eq : rimArc.vertex i=rimArc.vertex (Fin.last gap) := meet.trans (first.trans rimArc.last.symm)
      have ages := congrArg Fin.val (rimArc.injective eq)
      change i.val=gap at ages
      omega
    exact fresh j (by omega) jEarly (cycleStep anchor i.val) meet.symm)
  have cycle : ContainsExact G (gap+(len+2)) := assembled
  rwa [total] at cycle

theorem no_path {n len : Nat} (G : Graph n) (P : Pentagon G)
    (nt : ¬ContainsExact G 3) (ne : ¬ContainsExact G 8)
    {x y : Fin n} (path : G.SimplePath len x y) (lenCase : len=3 ∨ len=4)
    (away : ∀ i,path.vertex i∉P.list)
    (atX : G.degreeIn P.list x=2) (atY : G.degreeIn P.list y=2) : False := by
  obtain ⟨i,xi,xi2⟩ := (doubleCertified% Erdos556External.C8PentagonDoubleHits.paired) G P nt x atX
  obtain ⟨j,yj,yj2⟩ := (doubleCertified% Erdos556External.C8PentagonDoubleHits.paired) G P nt y atY
  let gap : Fin 5 := ⟨6-len,by omega⟩
  have shape : gap.val=2 ∨ gap.val=3 := by
    change 6-len=2 ∨ 6-len=3
    omega
  have total : gap.val+(len+2)=8 := by change 6-len+(len+2)=8;omega
  obtain ⟨a,b,ha,hb,ordered⟩ := typeSpacing gap i j shape
  have xa : G.Adj x (P.vertex a) := ha.elim (fun e=>e.symm ▸ xi) (fun e=>e.symm ▸ xi2)
  have yb : G.Adj y (P.vertex b) := hb.elim (fun e=>e.symm ▸ yj) (fun e=>e.symm ▸ yj2)
  apply ne
  rcases ordered with first|second
  · exact join G P path away shape total b (first.symm ▸ G.symmetric xa) yb
  exact join G P path.reverse (fun k=>away k.rev) shape total a
    (second.symm ▸ G.symmetric yb) xa

def pathThree {n : Nat} (G : Graph n) (a b c d : Fin n) (once : [a,b,c,d].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) : G.SimplePath 3 a d := by
  refine ⟨fun i=>[a,b,c,d][i.val],?_,rfl,rfl,?_⟩
  · intro u v eq
    exact Fin.ext (once.eq_of_getElem_eq u.isLt v.isLt eq)
  intro i
  have split : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2 := by decide
  rcases split i with rfl|rfl|rfl
  · exact ab
  · exact bc
  exact cd

def pathFour {n : Nat} (G : Graph n) (a b c d e : Fin n) (once : [a,b,c,d,e].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) : G.SimplePath 4 a e := by
  refine ⟨fun i=>[a,b,c,d,e][i.val],?_,rfl,rfl,?_⟩
  · intro u v eq
    exact Fin.ext (once.eq_of_getElem_eq u.isLt v.isLt eq)
  intro i
  have split : ∀ j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases split i with rfl|rfl|rfl|rfl
  · exact ab
  · exact bc
  · exact cd
  exact de

#print axioms no_path
end Erdos556External.C8PentagonPathRestriction
