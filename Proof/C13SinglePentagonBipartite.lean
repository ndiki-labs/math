module
public meta import Lean.PrivateName
import all C13TerminalExclusion
import all C13PentagonChain
import all C13SinglePentagonRegularCut
import all C13SinglePentagonNumbers

/-! Christian Hissibini, private. Realize the single-pentagon terminal profiles on the actual graph. The sole remaining profile can occur only at order forty-five. -/
namespace Erdos556External.C13SinglePentagonBipartite

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13RimExterior
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalCutNumbers C13TerminalSafe C13TerminalMarking C13PentagonTerminalNumbers
set_option autoImplicit false
set_option maxRecDepth 16384

macro "singlePentagonRoutes%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalExclusion name.getId))

open C13SinglePentagonNumbers
open scoped BigOperators

theorem exceptional {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (lo : 43≤n) (hi : n≤45)
    (shorter : MissingShorterOdd G 5) (exactDense : floorAt n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount)
    (bipartite : (relation E.graph).Bipartite) :
    ∃ (part : Fin (n-5)→Bool) (c : Bool),
      (∀ i j,(relation E.graph).Adj i j→part i≠part j) ∧
      n=45 ∧ (side part c).card=20 ∧ (side part (!c)).card=20 ∧
      (weak (relation E.graph) part c 8).card=2 ∧ (weak (relation E.graph) part (!c) 8).card=2 ∧
      Routes (relation E.graph) (retained (relation E.graph) part c 8) [5] ∧
      Routes (relation E.graph) (retained (relation E.graph) part (!c) 8) [5] := by
  obtain ⟨part,proper⟩ := bipartite
  let e := frame n
  let terminalLabels := Function.Embedding.refl (Fin (n-5))
  let label := terminalLabels.trans E.label
  have seq : e.removed=[5] := rfl
  have tail : C13TerminalChain.Chain E.graph (n-5) terminalLabels [] :=
    C13TerminalChain.Chain.stop E.graph
  have chain : C13TerminalChain.Chain G e.left label e.removed :=
    C13TerminalChain.Chain.cut E (by decide) (by decide) shorter ledger tail
  have crossing := C13TerminalRemoval.cap E (by decide) (by decide) shorter
  have endDense : e.edges≤(G.induced label label.injective).edgeCount := by
    change floorAt n-5-2*(n-5)≤E.graph.edgeCount
    omega
  let H := relation (G.induced label label.injective)
  have parts (c : Bool) : Independent (G.induced label label.injective) (side part c) :=
    independent H part proper c
  have cap (c : Bool) : (side part c).card≤20 := by
    have count := stable ((side part c).map label) (by
      intro x hx y hy edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact parts c i hi j hj edge)
    simpa using count
  obtain ⟨c,order⟩ : ∃ c : Bool,(side part c).card≤(side part (!c)).card := by
    by_cases h : (side part false).card≤(side part true).card
    · exact ⟨false,h⟩
    exact ⟨true,by simpa using Nat.le_of_lt (Nat.lt_of_not_ge h)⟩
  let a := (side part c).card
  let b := (side part (!c)).card
  have size : a+b=e.left := size_sum part c
  have sides := oriented H part proper c
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have endBound : e.edges≤a*b := by
    rw [hEdges] at endDense
    change H.edgeCount+_ = a*b at sides
    omega
  obtain ⟨check,arithmetic⟩ := C13SinglePentagonNumbers.classify n lo hi a b size order (cap (!c)) endBound
  let debt := a*b-e.edges
  let m := lossBound e.removed b
  let k := lossBound e.removed a
  let xFloor := degreeFloor e.removed b
  let yFloor := degreeFloor e.removed a
  change (e.removed.all (fun j=>decide (5≤j ∧ j≤11)) &&
    decide (e.edges>0 ∧ 5≤a ∧ 5≤b ∧ 6+debt/(m+1)≤a ∧ 6+debt/(k+1)≤b ∧
      m+2≤xFloor ∧ k+2≤yFloor ∧ xFloor≤b ∧ yFloor≤a))=true at check
  obtain ⟨sizes,room⟩ := Bool.and_eq_true_iff.mp check
  have small (j : Nat) (hj : j∈e.removed) : j≤11 :=
    (of_decide_eq_true (List.all_eq_true.mp sizes j hj) : 5≤j ∧ j≤11).2
  obtain ⟨_,lowA,lowB,roomA,roomB,needA,needB,fitA,fitB⟩ : e.edges>0 ∧ 5≤a ∧ 5≤b ∧
      6+debt/(m+1)≤a ∧ 6+debt/(k+1)≤b ∧ m+2≤xFloor ∧ k+2≤yFloor ∧ xFloor≤b ∧ yFloor≤a :=
    of_decide_eq_true room
  let U := retained H part c xFloor
  let V := retained H part (!c) yFloor
  let p := (weak H part c xFloor).card
  let q := (weak H part (!c) yFloor).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have uCard : U.card=a-p := retained_card H part c xFloor
  have vCard : V.card=b-q := retained_card H part (!c) yFloor
  have apart : Disjoint U V := Finset.disjoint_left.mpr (by
    intro x hx hy
    have left := (C13BipartiteDefects.member part c x).mp (Finset.mem_filter.mp hx).1
    have right := (C13BipartiteDefects.member part (!c) x).mp (Finset.mem_filter.mp hy).1
    have impossible := left.symm.trans right
    cases c <;> cases impossible)
  have budget : a*b≤H.edgeCount+debt := by rw [hEdges] at endDense;omega
  have head : e.removed.head?=some 5 := by simp [seq]
  have gSmall : 5≤7 := by decide
  have uRoutes : Routes H U e.removed :=
    (singlePentagonRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper c e.removed head gSmall small debt budget roomA lowB needA
  have vRoutes : Routes H V e.removed := by
    have commBudget : b*a≤H.edgeCount+debt := by simpa only [Nat.mul_comm] using budget
    have result := (singlePentagonRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper (!c) e.removed head gSmall small debt
      (by simpa only [Bool.not_not] using commBudget)
      (by simpa only [Bool.not_not] using roomB)
      (by simpa only [Bool.not_not] using lowA)
      (by simpa only [Bool.not_not] using needB)
    simpa only [Bool.not_not] using result
  have mass : 3≤(e.removed.map (fun j=>j-2)).sum := by simp [seq]
  have triangleFree := triangle_free_of_no_three G (shorter 3 (by decide) (by omega))
  have triangle (x y z : Fin n) (xy : (relation G).Adj x y) (xz : (relation G).Adj x z) :
      ¬(relation G).Adj y z := by
    intro yz
    have zx := triangleFree x y z xy yz
    exact Bool.false_ne_true (zx.symm.trans ((relation G).symmetric xz))
  have uSide : U⊆side part c := Finset.filter_subset _ _
  have vSide : V⊆side part (!c) := Finset.filter_subset _ _
  have uStableRaw : U.card+stableNeed e.removed≤20 :=
    C13TerminalStableBudget.augmented chain U stable avoid small mass triangle
      (fun x hx y hy=>parts c x (uSide hx) y (uSide hy)) uRoutes
  have vStableRaw : V.card+stableNeed e.removed≤20 :=
    C13TerminalStableBudget.augmented chain V stable avoid small mass triangle
      (fun x hx y hy=>parts (!c) x (vSide hx) y (vSide hy)) vRoutes
  have uStable : a-p+stableNeed e.removed≤20 := uCard ▸ uStableRaw
  have vStable : b-q+stableNeed e.removed≤20 := vCard ▸ vStableRaw
  have paid : twoDebts e a b p q≤a*b-H.edgeCount :=
    bills H part proper c xFloor yFloor fitA fitB
  have bill : twoDebts e a b p q≤a*b-e.edges := by omega
  have cutBound := C13TerminalCharges.account chain U V apart avoid small uRoutes vRoutes
  have charged : C13TerminalCharges.shoreCharge e.left U.card V.card=
      a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0) := by
    unfold C13TerminalCharges.shoreCharge
    rw [uCard,vCard]
    omega
  change G.edgeCount≤(G.induced label label.injective).edgeCount+e.removed.sum+crossCycles e.removed+
    e.removed.length*C13TerminalCharges.shoreCharge e.left U.card V.card at cutBound
  rw [hEdges,charged] at cutBound
  have terminalCap : G.edgeCount≤totalCap e a b p q := by
    change G.edgeCount≤a*b-twoDebts e a b p q+e.removed.sum+crossCycles e.removed+
      e.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))
    change H.edgeCount+_ = a*b at sides
    have endCap : H.edgeCount≤a*b-twoDebts e a b p q := by omega
    exact cutBound.trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right endCap _) _) _)
  rcases arithmetic p q pFit qFit ⟨uStable,vStable,bill⟩ with impossible | residual
  · exact (Nat.not_lt_of_ge (exactDense.trans terminalCap) impossible).elim
  have firstPaths : Routes H (retained H part c 8) [5] := by
    simpa [U,xFloor,degreeFloor,seq] using uRoutes
  have secondPaths : Routes H (retained H part (!c) 8) [5] := by
    simpa [V,yFloor,degreeFloor,seq] using vRoutes
  obtain ⟨sizesLeft,normal|exception⟩ := residual
  · exact (C13SinglePentagonRegularCut.regular_closes G r E shorter exactDense ledger avoid terminalLabels
      tail e seq rfl part proper c sizesLeft normal firstPaths secondPaths).elim
  obtain ⟨order,sideA,sideB,numA,numB⟩ := exception
  exact ⟨part,c,proper,order,sideA,sideB,numA,numB,firstPaths,secondPaths⟩

theorem excludes_order43_or44 {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    (lo : 43≤n) (hi : n≤44)
    (shorter : MissingShorterOdd G 5) (exactDense : floorAt n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (ledger : G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount) :
    ¬(relation E.graph).Bipartite := by
  intro partition
  obtain ⟨_,_,_,same,_⟩ := exceptional G r E lo (by omega) shorter exactDense stable avoid ledger partition
  omega

set_option pp.fullNames true in
#check @exceptional
#print axioms exceptional
#print axioms excludes_order43_or44

end Erdos556External.C13SinglePentagonBipartite
