module
public meta import Lean.PrivateName
import all C13Order44Chain

/-! Christian Hissibini, private. Consume the reflected mixed profiles
on the actual terminal bipartite cut at order 44. -/
namespace Erdos556External.C13Order44MixedPentagons

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalCutNumbers C13TerminalSafe C13TerminalMarking C13Order44MixedNumbers
set_option autoImplicit false
set_option maxRecDepth 16384

macro "mixedRoutes%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalExclusion name.getId))

private theorem ledger {m : Nat} (G : Graph 44) (label : Fin m ↪ Fin 44) (e : Frame)
    (shape : mix e) (chain : C13TerminalChain.Chain G m label e.removed)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced label label.injective)) U e.removed)
    (vRoutes : Routes (relation (G.induced label label.injective)) V e.removed) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      packing e+e.removed.length*C13TerminalCharges.shoreCharge m U.card V.card := by
  obtain ⟨positive,small,aligned⟩ := shape
  have h := C13MixedPentagonBudget.account G label (aligned ▸ chain) positive small shorter avoid
    U V apart (aligned ▸ uRoutes) (aligned ▸ vRoutes)
  have count : e.removed.length=pentagons e+1 := by
    rw [aligned]
    simp
  simpa only [count,packing] using h

theorem excludes (G : Graph 44) (e : Frame) (label : Fin e.left ↪ Fin 44)
    (chain : C13TerminalChain.Chain G e.left label e.removed)
    (head : e.removed.head?=some 5) (seen : e∈reachable 8 (C13TerminalChain.origin 44 5))
    (notPure : ¬pureRims e) (shape : mix e)
    (originalDense : e.edges≤(G.induced label label.injective).edgeCount)
    (shorter : MissingShorterOdd G 5) (dense : 377≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (part : Fin e.left→Bool)
    (proper : ∀ x y,(relation (G.induced label label.injective)).Adj x y → part x≠part y) : False := by
  classical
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
  have emptyRoutes : Routes H (∅ : Finset (Fin e.left)) e.removed :=
    fun _ _ x hx=>(Finset.notMem_empty x hx).elim
  have plain := ledger G label e shape chain shorter avoid ∅ ∅ (by simp) emptyRoutes emptyRoutes
  simp only [hEdges,Finset.card_empty,C13TerminalCharges.shoreCharge,Nat.sub_zero,zero_ne_one,
    ite_false,Nat.add_zero] at plain
  have original : e.edges≤H.edgeCount := hEdges ▸ originalDense
  have endDense : (effective e).edges≤H.edgeCount := by
    change max e.edges (377-packing e-2*e.left*e.removed.length)≤H.edgeCount
    have same : e.removed.length*(e.left+e.left)=2*e.left*e.removed.length := by
      rw [Nat.mul_comm,Nat.two_mul]
    rw [same] at plain
    exact max_le original (by omega)
  have endBound : (effective e).edges≤a*b := by
    change H.edgeCount+_ = a*b at sides
    omega
  obtain ⟨check,arithmetic⟩ := terminal e seen notPure a b size order (cap (!c)) endBound
  let debt := a*b-(effective e).edges
  let m := lossBound e.removed b
  let k := lossBound e.removed a
  let xFloor := degreeFloor e.removed b
  let yFloor := degreeFloor e.removed a
  change (e.removed.all (fun j=>decide (5≤j ∧ j≤11)) &&
    decide ((effective e).edges>0 ∧ 5≤a ∧ 5≤b ∧ 6+debt/(m+1)≤a ∧ 6+debt/(k+1)≤b ∧
      m+2≤xFloor ∧ k+2≤yFloor ∧ xFloor≤b ∧ yFloor≤a))=true at check
  obtain ⟨sizes,room⟩ := Bool.and_eq_true_iff.mp check
  have small (j : Nat) (hj : j∈e.removed) : j≤11 :=
    (of_decide_eq_true (List.all_eq_true.mp sizes j hj) : 5≤j ∧ j≤11).2
  obtain ⟨_,lowA,lowB,roomA,roomB,needA,needB,fitA,fitB⟩ : (effective e).edges>0 ∧ 5≤a ∧ 5≤b ∧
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
  have gSmall : 5≤7 := by decide
  have uRoutes : Routes H U e.removed :=
    (mixedRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper c e.removed head gSmall small debt budget roomA lowB needA
  have vRoutes : Routes H V e.removed := by
    have commBudget : b*a≤H.edgeCount+debt := by simpa only [Nat.mul_comm] using budget
    have result := (mixedRoutes% Erdos556External.C13TerminalExclusion.routes_for) H part proper (!c) e.removed head gSmall small debt
      (by simpa only [Bool.not_not] using commBudget)
      (by simpa only [Bool.not_not] using roomB)
      (by simpa only [Bool.not_not] using lowA)
      (by simpa only [Bool.not_not] using needB)
    simpa only [Bool.not_not] using result
  have mass : 3≤(e.removed.map (fun j=>j-2)).sum := by
    cases seq : e.removed with
    | nil => simp [seq] at head
    | cons first rest =>
      have hf : first=5 := by simpa [seq] using head
      simp only [List.map_cons,List.sum_cons,hf]
      omega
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
  have paid : twoDebts (effective e) a b p q≤a*b-H.edgeCount :=
    bills H part proper c xFloor yFloor fitA fitB
  have valid : C13PentagonTerminalNumbers.Valid (effective e) a b p q :=
    ⟨uStable,vStable,by omega⟩
  have impossible := arithmetic p q pFit qFit valid
  have cutBound := ledger G label e shape chain shorter avoid U V apart uRoutes vRoutes
  have charged : C13TerminalCharges.shoreCharge e.left U.card V.card=
      a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0) := by
    unfold C13TerminalCharges.shoreCharge
    rw [uCard,vCard]
    omega
  rw [hEdges,charged] at cutBound
  have terminalCap : G.edgeCount≤marked e a b p q := by
    change G.edgeCount≤a*b-twoDebts (effective e) a b p q+packing e+
      e.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))
    change H.edgeCount+_ = a*b at sides
    have endCap : H.edgeCount≤a*b-twoDebts (effective e) a b p q := by omega
    exact cutBound.trans (Nat.add_le_add_right (Nat.add_le_add_right endCap _) _)
  exact (Nat.not_lt_of_ge (dense.trans terminalCap)) impossible

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13Order44MixedPentagons
