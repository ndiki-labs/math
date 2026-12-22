module
import all Erdos556External.CliqueKernelReserves

/-! Christian Hissibini, private. Recruit representative pools for the
balanced C13 stable-set kernel. Charge each inserted vertex against
the size of its original clique to obtain the stronger stock bound. -/
namespace Erdos556External.C13BalancedReserves

open Erdos556 CommonNeighbourPools CliqueWitnessForest CliqueKernelReserves
set_option autoImplicit false

theorem recruit {N m : Nat} (six : 6≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aLower : 2*m-4≤A.length) (aStockFit : 3*m+2≤2*A.length) (aUpper : A.length≤2*m)
    (bLower : 2*m-4≤B.length) (bStockFit : 3*m+2≤2*B.length) (bUpper : B.length≤2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty { P : Pair (m:=m) colour blue A B // m+2≤P.left.length ∧ m+2≤P.right.length } := by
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
  refine ⟨⟨{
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
    rightBlue := ?_ }, ?_⟩⟩
  · intro v hv
    exact aBlue v (chosenInfo v hv).1 ((exactE v).mp (chosenInfo v hv).1).1 (chosenInfo v hv).2.1
  · intro v hv
    exact bBlue v (chosenInfo v hv).1 ((exactE v).mp (chosenInfo v hv).1).2 (chosenInfo v hv).2.2

  · change m+2≤a0.length ∧ m+2≤b0.length
    omega

#print axioms recruit
end Erdos556External.C13BalancedReserves
