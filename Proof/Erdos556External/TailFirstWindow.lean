module
import all Erdos556External.ActualTailReturnFactory
import all Erdos556External.PathCycleUsedDomain

/-! Private #556, Christian Hissibini. r85
IMPAIRS-HALL-FERMETURE-UNIFORME.md, first variable-length window.
The source q(f) path, its failed windows and actual opposite-colour
fans are recruited together. No FLPS/path/attachment/return/fan premise
is introduced. Later red/green/weighted windows remain separate. -/
namespace Erdos556External.TailFirstWindow
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment CommonNeighbourPools
open ReserveWindow798 ActualTailReturnFactory
set_option autoImplicit false

def firstOrder (m : Nat) := 2*(TailReserveCounting.freeOrder m-2*m)+1

theorem first_profile {m : Nat} (tail : 1499≤m) :
    14≤firstOrder m ∧ m+2≤firstOrder m ∧ firstOrder m≤2*m+1 ∧
    max (2*firstOrder m-1) (2*m+firstOrder m/2)≤TailReserveCounting.freeOrder m ∧
    gap m<firstOrder m ∧ firstOrder m≤2*gap m ∧ gap m+2*witnessOrder m=2*m+1 := by
  unfold firstOrder TailReserveCounting.freeOrder gap witnessOrder
  omega

noncomputable def freeVertices {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    (F : Factory frame) (side : Bool) :=
  DistinctRepresentatives.available
    (freePool (pool frame.clean) F.banned (sideTest frame.clean side)) (F.reserve side)

theorem free_subset {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    (F : Factory frame) (side : Bool) : freeVertices F side ⊆ frame.clean side := by
  intro x hx
  have available := (DistinctRepresentatives.mem_available _ _ _).mp hx
  have member := (mem_freePool _ _ _ _).mp available.1
  exact of_decide_eq_true member.2.2

theorem free_distinct {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    (F : Factory frame) (side : Bool) : (freeVertices F side).Nodup :=
  (freePool_distinct _ _ _ frame.distinct).filter _

/-- Actual first-window recruitment on BOTH disjoint free sides of the
same return factory. There are q(f)-d injective bad endpoints per side,
each with an opposite-colour fan to all but at most one actual witness.
The input factory has already recruited W,R0 and the disjoint reserves;
this theorem supplies its first real paths and consumes its returns. -/
private theorem recruit_each_first_fans {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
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
  obtain ⟨fourteen,lower,upper,bound,window,short,length⟩ := first_profile tail
  refine ⟨other,choices,?_⟩
  intro side
  have order : (freeVertices F side).length=TailReserveCounting.freeOrder m := F.freeSize side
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


/-- Strong two-sided form: all first paths and fans are real witnesses
on the SAME factory, and the two fan families are explicitly disjoint.
Only this root is selected as a scientific result of the first-window lot. -/
theorem recruit_first_fans {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    7*m≤15*(firstOrder m-gap m)+270 ∧
    ∃ other : Fin 3,((F.chosen=red ∧ other=green) ∨ (F.chosen=green ∧ other=red)) ∧
    ∃ paths : (side : Bool) → OddWindows.Path (fun x y => colour x y=F.chosen) (firstOrder m),
      (∀ side j,(paths side).vertex j∈freeVertices F side) ∧
      ∃ anchors : Bool → Fin (firstOrder m-gap m) → Fin N,
        (∀ side,Function.Injective (anchors side)) ∧
        (∀ i j,anchors false i≠anchors true j) ∧
        (∀ side i,anchors side i∈freeVertices F side) ∧
        (∀ side i,¬OddWindows.TwoAttachments (fun x y => colour x y=F.chosen) F.W (anchors side i)) ∧
        (∀ side i,∃ exceptional : Fin (witnessOrder m),
          ∀ k,k≠exceptional → colour (anchors side i) (F.W k)=other) := by
  classical
  have number : 7*m≤15*(firstOrder m-gap m)+270 := by
    unfold firstOrder TailReserveCounting.freeOrder gap witnessOrder
    omega
  obtain ⟨other,choice,each⟩ := recruit_each_first_fans tail colour symmetric red green blue
    different sides exterior frame F cycleFree
  let paths := fun side => Classical.choose (each side)
  have pathSpec := fun side => Classical.choose_spec (each side)
  let anchors := fun side => Classical.choose (pathSpec side).2
  have anchorSpec := fun side => Classical.choose_spec (pathSpec side).2
  refine ⟨number,other,choice,paths,(fun side => (pathSpec side).1),anchors,
    (fun side => (anchorSpec side).1),?_,
    (fun side => (anchorSpec side).2.1),
    (fun side => (anchorSpec side).2.2.1),
    (fun side => (anchorSpec side).2.2.2)⟩
  intro i j equal
  have left := free_subset F false ((anchorSpec false).2.1 i)
  have right := free_subset F true ((anchorSpec true).2.1 j)
  exact (List.nodup_append.mp frame.distinct).2.2 _ left _ right equal

#print axioms Erdos556External.TailFirstWindow.recruit_first_fans

end Erdos556External.TailFirstWindow
