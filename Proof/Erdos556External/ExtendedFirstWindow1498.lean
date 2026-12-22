module
import all Erdos556External.ExtendedReturnFactory1498

/-! Private necessary R65 first-window recruitment. Christian Hissibini.
The generic R64 FirstData and free-side helpers are reused. Only the
new finite path domain is supplied by the certified176-index profile.
No duplicated first-fan wrapper or generic data structure is introduced.
-/
namespace Erdos556External.ExtendedFirstWindow1498
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment CommonNeighbourPools
open ReserveWindow798 ActualTailReturnFactory FanPathReturns
open CoupledFirstWindow798 (freeVertices free_subset free_distinct)
open CoupledWindowProfiles798 (firstOrder)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem first_profile {m : Nat} (lowerM : 1323≤m) (upperM : m≤1498) :
    14≤firstOrder m ∧ m+2≤firstOrder m ∧ firstOrder m≤2*m+1 ∧
    max (2*firstOrder m-1) (2*m+firstOrder m/2)≤ReserveWindow798.freeOrder m ∧
    gap m<firstOrder m ∧ firstOrder m≤2*gap m ∧ gap m+2*witnessOrder m=2*m+1 := by
  have window := (ExtendedCoupledProfiles1498.valid_profile lowerM upperM).2.2.2
  have call := window.2.1
  obtain ⟨fourteen,low,high,stock⟩ := CoupledWindowProfiles798.q_domain (by omega) call.1 call.2.1
  have length : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  exact ⟨fourteen,low,high,stock,call.2.2.1,call.2.2.2,length⟩

private theorem recruit_each_first_fans {N m : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ other : Fin 3,((F.chosen=red ∧ other=green) ∨ (F.chosen=green ∧ other=red)) ∧
      ∀ side : Bool,
        ∃ p : OddWindows.Path (fun x y => colour x y=F.chosen) (firstOrder m),
          (∀ j,p.vertex j∈freeVertices F side) ∧
          ∃ anchors : Fin (firstOrder m-gap m) → Fin N,
            Function.Injective anchors ∧
            (∀ i,anchors i∈freeVertices F side) ∧
            (∀ i,¬OddWindows.TwoAttachments (fun x y => colour x y=F.chosen) F.W (anchors i)) ∧
            (∀ i,∃ exceptional : Fin (witnessOrder m),
              ∀ k,k≠exceptional → colour (anchors i) (F.W k)=other) := by
  classical
  let other := if F.chosen=red then green else red
  have choices : (F.chosen=red ∧ other=green) ∨ (F.chosen=green ∧ other=red) := by
    rcases F.choice with first | second
    · exact Or.inl ⟨first,by simp [other,first]⟩
    · exact Or.inr ⟨second,by simp [other,second,Ne.symm different]⟩
  have switch (x y : Fin N) (edge : colour x y=red ∨ colour x y=green) :
      colour x y=F.chosen ∨ colour x y=other := by
    rcases choices with ⟨chosen,opp⟩ | ⟨chosen,opp⟩
    · simpa [chosen,opp] using edge
    · simpa [chosen,opp] using edge.symm
  obtain ⟨fourteen,lower,upper,bound,window,short,length⟩ := first_profile lowerM upperM
  refine ⟨other,choices,?_⟩
  intro side
  have order : (freeVertices F side).length=ReserveWindow798.freeOrder m := F.freeSize side
  have palette : ∀ x∈freeVertices F side,∀ y∈freeVertices F side,x≠y →
      colour x y=F.chosen ∨ colour x y=other := by
    intro x hx y hy ne
    exact switch x y (frame.internalPalette side x (free_subset F side hx) y (free_subset F side hy) ne)
  obtain ⟨p,inside⟩ := PathCycleUsedDomain.path_on_actual_list (by omega) fourteen lower upper
    (freeVertices F side) (free_distinct F side) (by simpa only [order] using bound)
    colour symmetric F.chosen other palette cycleFree
  have returns : ∀ i : Fin (firstOrder m-gap m),
      OddWindows.TwoAttachments (fun x y => colour x y=F.chosen) F.W (p.vertex (OddWindows.left i)) →
      OddWindows.TwoAttachments (fun x y => colour x y=F.chosen) F.W (p.vertex (OddWindows.right i)) →
      Nonempty (OddReturn.ReturnFor colour F.chosen (p.window (D:=gap m) i) F.W) := by
    intro i left right
    obtain ⟨a,b,ab,enter,_⟩ := left
    obtain ⟨c,d,cd,exitC,exitD⟩ := right
    have supported : ∀ j,(p.window (D:=gap m) i).vertex j∈freeVertices F side := by
      intro j
      exact inside _
    have ends := p.window_ends (D:=gap m) i
    by_cases fresh : c≠a
    · apply F.returns side (p.window (D:=gap m) i) supported c a fresh
      · rw [ends.2];exact exitC
      · rw [ends.1];exact (symmetric _ _).trans enter
    · have same : c=a := Classical.not_not.mp fresh
      apply F.returns side (p.window (D:=gap m) i) supported d a
        (fun equal => cd (same.trans equal.symm))
      · rw [ends.2];exact exitD
      · rw [ends.1];exact (symmetric _ _).trans enter
  have cut : ∀ j k,colour (p.vertex j) (F.W k)=other ∨ colour (p.vertex j) (F.W k)=F.chosen := by
    intro j k
    obtain ⟨a,equal⟩ := F.inJ k
    rw [equal]
    exact (switch _ _ (frame.cutPalette side _ (free_subset F side (inside j)) a)).symm
  obtain ⟨anchors,injective,bad,fans,_,ends⟩ := OddReturn.redAnchorsOfCycleFree
    other F.chosen p F.W window short (by unfold witnessOrder;omega) length cycleFree returns cut
    (fun _ => False) (fun _ h => h)
  refine ⟨p,inside,anchors,injective,?_,bad,fans⟩
  intro i
  rcases ends i with first | last
  · rw [first];exact inside _
  · rw [last];exact inside _


theorem recruit {N m : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (CoupledFirstWindow798.FirstData F) := by
  classical
  obtain ⟨other,choice,each⟩ := recruit_each_first_fans lowerM upperM colour symmetric red green blue
    different sides exterior frame F cycleFree
  let paths := fun side => Classical.choose (each side)
  have pathSpec := fun side => Classical.choose_spec (each side)
  let anchors := fun side => Classical.choose (pathSpec side).2
  have anchorSpec := fun side => Classical.choose_spec (pathSpec side).2
  have fans := fun side => (anchorSpec side).2.2.2
  refine ⟨{
    other := other
    choice := choice
    paths := paths
    pathInside := fun side => (pathSpec side).1
    anchors := anchors
    injective := fun side => (anchorSpec side).1
    apart := ?_
    inside := fun side i => free_subset F side ((anchorSpec side).2.1 i)
    bad := fun side => (anchorSpec side).2.2.1
    fans := fans
    defects := ?_ }⟩
  · intro i j equal
    have left := free_subset F false ((anchorSpec false).2.1 i)
    have right := free_subset F true ((anchorSpec true).2.1 j)
    exact (List.nodup_append.mp frame.distinct).2.2 _ left _ right equal
  · intro side i
    obtain ⟨exceptional,fan⟩ := fans side i
    have subset : missing colour other F.W (anchors side i)⊆[exceptional] := by
      intro j hj
      have absent := (mem_missing colour other F.W _ j).mp hj
      have same : j=exceptional := by
        by_contra ne
        exact absent (fan j ne)
      simpa using same
    have count := ((List.nodup_finRange (witnessOrder m)).filter
      (fun j => decide (colour (anchors side i) (F.W j)≠other))).length_le_of_subset subset
    simpa [FanPathReturns.missing] using count


#check recruit
#print axioms recruit
end Erdos556External.ExtendedFirstWindow1498
