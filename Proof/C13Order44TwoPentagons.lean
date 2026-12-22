module
public meta import Lean.PrivateName
import all C13Order44TerminalFinish
import all C13Order43Ledger

/-! Christian Hissibini, private. The block of order 44 cannot end in a bipartite remainder after exactly two shortest pentagons. -/
namespace Erdos556External.C13Order44TwoPentagons

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalCutNumbers C13TerminalSafe C13TerminalMarking
set_option autoImplicit false
set_option maxRecDepth 16384

macro "twoPentagonRoutes%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalExclusion name.getId))

macro "twoPentagonPlain%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43Ledger name.getId))

theorem excludes (G : Graph 44) (label : Fin 34 ↪ Fin 44)
    (chain : C13TerminalChain.Chain G 34 label [5,5]) (shorter : MissingShorterOdd G 5)
    (dense : 377≤G.edgeCount) (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (bipartite : (relation (G.induced label label.injective)).Bipartite) : False := by
  classical
  obtain ⟨part,proper⟩ := bipartite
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
  have size : a+b=34 := size_sum part c
  have sides := oriented H part proper c
  have hEdges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have plain := (twoPentagonPlain% Erdos556External.C13Order43Ledger.plain_original) chain
  change G.edgeCount≤(G.induced label label.injective).edgeCount+156 at plain
  rw [hEdges] at plain
  let e := C13Order44TwoNumbers.f
  have endDense : e.edges≤H.edgeCount := by change 221≤H.edgeCount;omega
  have endBound : e.edges≤a*b := by
    change H.edgeCount+_ = a*b at sides
    omega
  obtain ⟨check,arithmetic⟩ := C13Order44TwoNumbers.terminal a b size order (cap (!c)) endBound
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
  have budget : a*b≤H.edgeCount+debt := by omega
  have head : e.removed.head?=some 5 := by rfl
  have gSmall : 5≤7 := by decide
  have uRoutes : Routes H U e.removed :=
    (twoPentagonRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper c e.removed head gSmall small debt budget roomA lowB needA
  have vRoutes : Routes H V e.removed := by
    have commBudget : b*a≤H.edgeCount+debt := by simpa only [Nat.mul_comm] using budget
    have result := (twoPentagonRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper (!c) e.removed head gSmall small debt
      (by simpa only [Bool.not_not] using commBudget)
      (by simpa only [Bool.not_not] using roomB)
      (by simpa only [Bool.not_not] using lowA)
      (by simpa only [Bool.not_not] using needB)
    simpa only [Bool.not_not] using result
  have mass : 3≤(e.removed.map (fun j=>j-2)).sum := by decide
  have triangleFree := triangle_free_of_no_three G (shorter 3 (by decide) (by omega))
  have triangle (x y z : Fin 44) (xy : (relation G).Adj x y) (xz : (relation G).Adj x z) :
      ¬(relation G).Adj y z := by
    intro yz
    have zx := triangleFree x y z xy yz
    exact Bool.false_ne_true (zx.symm.trans ((relation G).symmetric xz))
  have uStable := C13TerminalStableBudget.augmented chain U stable avoid small mass triangle
    (fun x hx y hy=>parts c x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) uRoutes
  have vStable := C13TerminalStableBudget.augmented chain V stable avoid small mass triangle
    (fun x hx y hy=>parts (!c) x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) vRoutes
  rw [uCard] at uStable
  rw [vCard] at vStable
  have paid : twoDebts e a b p q≤a*b-H.edgeCount :=
    bills H part proper c xFloor yFloor fitA fitB
  have valid : C13PentagonTerminalNumbers.Valid e a b p q :=
    ⟨uStable,vStable,by omega⟩
  have cutBound := C13TerminalCharges.account chain U V apart avoid small uRoutes vRoutes
  have charged : C13TerminalCharges.shoreCharge e.left U.card V.card=
      a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0) := by
    unfold C13TerminalCharges.shoreCharge
    rw [uCard,vCard]
    rw [show e.left=34 from rfl]
    omega
  change G.edgeCount≤(G.induced label label.injective).edgeCount+e.removed.sum+crossCycles e.removed+
    e.removed.length*C13TerminalCharges.shoreCharge e.left U.card V.card at cutBound
  rw [hEdges,charged] at cutBound
  have terminalCap : G.edgeCount≤totalCap e a b p q := by
    change G.edgeCount≤a*b-twoDebts e a b p q+e.removed.sum+crossCycles e.removed+
      e.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))
    have sideLimit : H.edgeCount≤a*b := by
      change H.edgeCount+_ = a*b at sides
      omega
    have endCap : H.edgeCount≤a*b-twoDebts e a b p q := by omega
    exact cutBound.trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right endCap _) _) _)
  rcases arithmetic p q pFit qFit valid with impossible|⟨aSize,bSize,pZero,qZero⟩
  · exact (Nat.not_lt_of_ge (dense.trans terminalCap)) impossible
  have allU : U=side part c := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have allV : V=side part (!c) := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have paths (W : Finset (Fin 34)) (R : Routes H W e.removed) : Routes H W [5] := by
    intro k hk
    have eq := List.mem_singleton.mp hk
    rw [eq]
    exact R 5 (by change (5 : Nat)∈[5,5];simp)
  exact C13Order44TerminalFinish.closes G label chain shorter dense avoid part c proper aSize bSize
    (allU ▸ paths U uRoutes) (allV ▸ paths V vRoutes)

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13Order44TwoPentagons
