module
import all C13TerminalCharges
import all C13TerminalShoreRoutes
import all C13TerminalMarking
import all C13TerminalStableBudget

/-! Christian Hissibini, private. Exclude the twelve terminal-cut
profiles in the manuscript on the actual dense colour block. -/
namespace Erdos556External.C13TerminalExclusion

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side sideList size_sum oriented independent)
open C13TerminalCutNumbers C13TerminalSafe C13TerminalMarking
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem exact_floor {n g : Nat}
    (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49)) :
    floorAt n≤manuscriptFloor n := by
  have keys : ∀ k : Fin 50,37≤k.val → floorAt k.val≤manuscriptFloor k.val := by decide +kernel
  have lo : 37≤n := by rcases domain with h|h <;> omega
  have hi : n<50 := by rcases domain with h|h <;> omega
  exact keys ⟨n,hi⟩ lo

private theorem routes_for {m g : Nat} (G : RamseyC9.Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,G.Adj x y→part x≠part y) (c : Bool) (cycles : List Nat)
    (head : cycles.head?=some g) (short : g≤7) (small : ∀ k∈cycles,k≤11)
    (debt : Nat) (budget : (side part c).card*(side part (!c)).card≤G.edgeCount+debt)
    (large : 6+debt/(lossBound cycles (side part (!c)).card+1)≤(side part c).card)
    (oppSize : 5≤(side part (!c)).card)
    (minimum : lossBound cycles (side part (!c)).card+2≤degreeFloor cycles (side part (!c)).card) :
    Routes G (retained G part c (degreeFloor cycles (side part (!c)).card)) cycles := by
  have loss : lossBound cycles (side part (!c)).card≤((side part (!c)).card-5)/2 := by
    unfold lossBound
    split
    · exact Nat.min_le_left _ _
    rfl
  have common : 2*lossBound cycles (side part (!c)).card+5≤(side part (!c)).card := by omega
  intro k hk x hx y hy apart l lower upper parity
  have xDegree := Finset.mem_filter.mp hx
  have yDegree := Finset.mem_filter.mp hy
  apply C13TerminalShoreRoutes.routes G part proper c debt
    (lossBound cycles (side part (!c)).card) (degreeFloor cycles (side part (!c)).card)
    budget large common minimum x y xDegree.1 yDegree.1 apart xDegree.2 yDegree.2 l
  · by_cases single : cycles.length=1
    · left
      obtain ⟨first,eq⟩ := List.length_eq_one_iff.mp single
      have hg : first=g := by simpa [eq] using head
      have same : k=first := List.mem_singleton.mp (eq ▸ hk)
      omega
    right
    unfold degreeFloor
    rw [ite_eq_right single]
    omega
  · have := small k hk
    omega
  · exact upper
  exact parity

theorem excludes {n g : Nat} (G : Graph n) (r : Rim G g)
    (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49))
    (shorter : MissingShorterOdd G g) (dense : manuscriptFloor n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13) : False := by
  classical
  have exactDense : floorAt n≤G.edgeCount := (exact_floor domain).trans dense
  obtain ⟨e,label,chain,head,seen,endDense,⟨part,proper⟩⟩ :=
    C13TerminalChain.recruit G r domain shorter exactDense avoid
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
  obtain ⟨check,arithmetic⟩ := terminal n g domain e seen a b size order (cap (!c)) endBound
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
  have gSmall : g≤7 := by rcases domain with h|h <;> omega
  have uRoutes : Routes H U e.removed :=
    routes_for H part proper c e.removed head gSmall small debt budget roomA lowB needA
  have vRoutes : Routes H V e.removed := by
    have commBudget : b*a≤H.edgeCount+debt := by simpa only [Nat.mul_comm] using budget
    have result := routes_for H part proper (!c) e.removed head gSmall small debt
      (by simpa only [Bool.not_not] using commBudget)
      (by simpa only [Bool.not_not] using roomB)
      (by simpa only [Bool.not_not] using lowA)
      (by simpa only [Bool.not_not] using needB)
    simpa only [Bool.not_not] using result
  have gLarge : 5≤g := by rcases domain with h|h <;> omega
  have mass : 3≤(e.removed.map (fun j=>j-2)).sum := by
    cases seq : e.removed with
    | nil => simp [seq] at head
    | cons first rest =>
      have eq : first=g := by simpa [seq] using head
      simp only [List.map_cons,List.sum_cons,eq]
      omega
  have triangleFree := triangle_free_of_no_three G (shorter 3 (by decide) (by omega))
  have triangle (x y z : Fin n) (xy : (relation G).Adj x y) (xz : (relation G).Adj x z) :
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
  have bill : twoDebts e a b p q≤a*b-e.edges := by omega
  have cutBound := C13TerminalCharges.account chain U V apart avoid small uRoutes vRoutes
  have charged : C13TerminalCharges.shoreCharge e.left U.card V.card=
      a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0) := by
    unfold C13TerminalCharges.shoreCharge
    rw [uCard,vCard]
    omega
  rw [hEdges,charged] at cutBound
  have terminalCap : G.edgeCount≤totalCap e a b p q := by
    change G.edgeCount≤a*b-twoDebts e a b p q+e.removed.sum+crossCycles e.removed+
      e.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))
    change H.edgeCount+_ = a*b at sides
    have endCap : H.edgeCount≤a*b-twoDebts e a b p q := by omega
    exact cutBound.trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right endCap _) _) _)
  exact (Nat.not_lt_of_ge (exactDense.trans terminalCap))
    (arithmetic p q pFit qFit uStable vStable bill)

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13TerminalExclusion
