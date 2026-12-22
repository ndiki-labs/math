module
import all Erdos556External.CliqueForestMaximal

/-! Private #556, Christian Hissibini.
Necessary consumer for r85 C11-STABLES and the large-order stable-set
bound: recruit both forests on the SAME full exterior. Their witnesses
may overlap; remove their union with its true budget. The physical
representatives remain in disjoint original cliques. No forests,
reserved families or exterior stock are supplied to the producer.
-/
namespace Erdos556External.CliqueKernelReserves
open Erdos556 CommonNeighbourPools CliqueWitnessForest
set_option autoImplicit false

structure Pair {N m : Nat} (colour : EdgeColouring N) (blue : Fin 3)
    (A B : List (Fin N)) where
  eligible : List (Fin N)
  eligibleExact : ∀ v,v∈eligible ↔ v∉A ∧ v∉B
  jA : Nat
  jB : Nat
  forestA : Forest colour blue A eligible jA
  forestB : Forest colour blue B eligible jB
  left : List (Fin N)
  right : List (Fin N)
  leftND : left.Nodup
  rightND : right.Nodup
  leftInside : left⊆A
  rightInside : right⊆B
  leftOrder : left.length+jA=A.length
  rightOrder : right.length+jB=B.length
  leftStock : 2*m-8≤left.length
  rightStock : 2*m-8≤right.length
  representativesApart : ∀ x∈left,∀ y∈right,x≠y
  coreWitnessBudget : A.length+B.length+jA+jB≤4*m
  remaining : List (Fin N)
  remainingND : remaining.Nodup
  remainingOrder : remaining.length=4*m+1
  remainingOutside : ∀ v∈remaining,v∉A ∧ v∉B
  remainingFresh : ∀ v∈remaining,v∉forestA.witnesses ∧ v∉forestB.witnesses
  leftBlue : ∀ v∈remaining,(neighbours left colour blue v).length≤1
  rightBlue : ∀ v∈remaining,(neighbours right colour blue v).length≤1

theorem recruit {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aLower : 2*m-4≤A.length) (aUpper : A.length≤2*m)
    (bLower : 2*m-4≤B.length) (bUpper : B.length≤2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Pair (m:=m) colour blue A B) := by
  let E := DistinctRepresentatives.available (List.finRange N) (A++B)
  have eND : E.Nodup := (List.nodup_finRange N).filter _
  have exactE : ∀ v,v∈E ↔ v∉A ∧ v∉B := by
    intro v
    rw [DistinctRepresentatives.mem_available]
    simp
  let aGap := 2*m+1-A.length
  let bGap := 2*m+1-B.length
  have aTarget : A.length+aGap=2*m+1 := by omega
  have bTarget : B.length+bGap=2*m+1 := by omega
  obtain ⟨ja,fa,a0,aSmall,a0ND,a0Inside,a0Order,aBlue⟩ :=
    CliqueForestMaximal.recruit_representatives colour symmetric blue A E aND aClique
      (by omega : 0<aGap) (by omega : 3≤A.length+aGap)
      (by simpa only [aTarget] using cycleFree)
  obtain ⟨jb,fb,b0,bSmall,b0ND,b0Inside,b0Order,bBlue⟩ :=
    CliqueForestMaximal.recruit_representatives colour symmetric blue B E bND bClique
      (by omega : 0<bGap) (by omega : 3≤B.length+bGap)
      (by simpa only [bTarget] using cycleFree)
  have aBound : A.length+ja≤2*m := by omega
  have bBound : B.length+jb≤2*m := by omega
  have aStock : 2*m-8≤a0.length := by omega
  have bStock : 2*m-8≤b0.length := by omega
  let banned := fa.witnesses++fb.witnesses
  let kept := DistinctRepresentatives.available E banned
  have outsideBudget := DistinctRepresentatives.available_budget (List.finRange N) (A++B) (List.nodup_finRange N)
  have removeBudget := DistinctRepresentatives.available_budget E banned eND
  have bannedOrder : banned.length=ja+jb := by simp [banned,fa.witnessOrder,fb.witnessOrder]
  have outsideCount : N≤E.length+(A.length+B.length) := by simpa using outsideBudget
  have removeCount : E.length≤kept.length+(ja+jb) := by simpa only [bannedOrder] using removeBudget
  have room : 4*m+1≤kept.length := by omega
  let chosen := kept.take (4*m+1)
  have chosenInfo : ∀ v∈chosen,v∈E ∧ v∉fa.witnesses ∧ v∉fb.witnesses := by
    intro v hv
    have info := (DistinctRepresentatives.mem_available v E banned).mp (List.mem_of_mem_take hv)
    refine ⟨info.1,?_,?_⟩
    · intro bad
      exact info.2 (List.mem_append_left _ bad)
    · intro bad
      exact info.2 (List.mem_append_right _ bad)
  refine ⟨{
    eligible := E
    eligibleExact := exactE
    jA := ja
    jB := jb
    forestA := fa
    forestB := fb
    left := a0
    right := b0
    leftND := a0ND
    rightND := b0ND
    leftInside := a0Inside
    rightInside := b0Inside
    leftOrder := a0Order
    rightOrder := b0Order
    leftStock := aStock
    rightStock := bStock
    representativesApart := fun x hx y hy => apart x (a0Inside hx) y (b0Inside hy)
    coreWitnessBudget := by omega
    remaining := chosen
    remainingND := (eND.filter _).take
    remainingOrder := by simp only [chosen,List.length_take,Nat.min_eq_left room]
    remainingOutside := fun v hv => (exactE v).mp (chosenInfo v hv).1
    remainingFresh := fun v hv => (chosenInfo v hv).2
    leftBlue := ?_
    rightBlue := ?_ }⟩
  · intro v hv
    exact aBlue v (chosenInfo v hv).1 ((exactE v).mp (chosenInfo v hv).1).1 (chosenInfo v hv).2.1
  · intro v hv
    exact bBlue v (chosenInfo v hv).1 ((exactE v).mp (chosenInfo v hv).1).2 (chosenInfo v hv).2.2

#print axioms Erdos556External.CliqueKernelReserves.recruit
end Erdos556External.CliqueKernelReserves
