module
import all Erdos556External.TailFirstWindow

/-! Private #556, Christian Hissibini. Same actual stopping stage and J,
with the first variable-length paths, disjoint bad endpoints and fans
now recruited. No return factory is supplied to the main theorem.
Later windows, seeds, universal J closure and the master remain OPEN. -/
namespace Erdos556External.ActualTailFirstWindow
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment CommonNeighbourPools
open ReserveWindow798 ActualTailReturnFactory TailFirstWindow
set_option autoImplicit false

structure FirstWindowData {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    (F : Factory frame) where
  number : 7*m≤15*(firstOrder m-gap m)+270
  other : Fin 3
  choice : (F.chosen=red ∧ other=green) ∨ (F.chosen=green ∧ other=red)
  paths : (side : Bool) → OddWindows.Path (fun x y => colour x y=F.chosen) (firstOrder m)
  pathInside : ∀ side j,(paths side).vertex j∈freeVertices F side
  anchors : Bool → Fin (firstOrder m-gap m) → Fin N
  injective : ∀ side,Function.Injective (anchors side)
  apart : ∀ i j,anchors false i≠anchors true j
  inside : ∀ side i,anchors side i∈freeVertices F side
  bad : ∀ side i,¬OddWindows.TwoAttachments (fun x y => colour x y=F.chosen) F.W (anchors side i)
  fans : ∀ side i,∃ exceptional : Fin (witnessOrder m),
    ∀ k,k≠exceptional → colour (anchors side i) (F.W k)=other

theorem first_window_from_actual_factory {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    Nonempty (FirstWindowData F) := by
  obtain ⟨number,other,choice,paths,pathInside,anchors,injective,apart,inside,bad,fans⟩ :=
    TailFirstWindow.recruit_first_fans tail colour symmetric red green blue different sides exterior frame F cycleFree
  exact ⟨⟨number,other,choice,paths,pathInside,anchors,injective,apart,inside,bad,fans⟩⟩

open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse

theorem recruit_same_stage_first_window {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤TailLayerLengths.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
      ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order ∧
         ∃ F : Factory frame,Nonempty (FirstWindowData F) := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,⟨F⟩⟩ :=
    ActualTailReturnFactory.recruit_same_stage_return_factory tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  exact ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,
    first_window_from_actual_factory tail colour symmetric red green blue rg
      (stage initial colour blue j) (exterior (stage initial colour blue j)) frame F cycleFree⟩

#check Erdos556External.ActualTailFirstWindow.recruit_same_stage_first_window
#print axioms Erdos556External.ActualTailFirstWindow.recruit_same_stage_first_window
end Erdos556External.ActualTailFirstWindow
