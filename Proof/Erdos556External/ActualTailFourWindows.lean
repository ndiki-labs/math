module
import all Erdos556External.TailLastWindows

/-! Private #556, Christian Hissibini. All four following windows are
recruited on the SAME actual J and witnesses. The first q(f) window is
supplied by the already proved same-stage producer, not as a premise.
Seed/forest branches and the universal master remain separate OPEN work. -/
namespace Erdos556External.ActualTailFourWindows
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment CommonNeighbourPools
open ReserveWindow798 ActualTailReturnFactory ActualTailFirstWindow TailRedGreenWindows TailLastWindows
open FanPathReturns
set_option autoImplicit false

def marginOrder (m : Nat) := min (TailVariableWindows.f1 m (L m)) (TailVariableWindows.u1 m (L m))

/-- The full witness domain is partitioned by contact and missing-contact
predicates. No exclusivity between two different covering colours is
needed for this identity. -/
theorem contacts_missing_total {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (x : Fin N) :
    g=(contacts colour c W x).length+(missing colour c W x).length := by
  classical
  simpa [contacts,missing,List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (fun j : Fin g => decide (colour x (W j)=c)) (l:=List.finRange g))

structure FourWindowData {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    {F : Factory frame} (first : FirstWindowData F) where
  early : TwoWindowData first
  late : LateWindowData first
  marginLower : 3*m≤5*marginOrder m+5
  apartFinal : ∀ s t i j,late.redFamily s i≠late.greenFamily t j

theorem recruit_four_windows {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (FourWindowData first) := by
  obtain ⟨early⟩ := TailRedGreenWindows.recruit_red_and_green_windows tail colour symmetric red green blue sides exterior frame F first sizes cycleFree
  obtain ⟨late⟩ := TailLastWindows.recruit_weighted_and_last_windows tail colour symmetric red green blue sides exterior frame F first early sizes cycleFree
  have profile := TailVariableWindows.all_window_profiles tail (L:=L m) (Nat.le_refl _) (by unfold L;omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,margin,_⟩ := profile
  have gBig : 7≤witnessOrder m := by unfold witnessOrder;omega
  refine ⟨{
    early := early
    late := late
    marginLower := margin
    apartFinal := ?_ }⟩
  intro s t i j equal
  have bad := late.greenDefects s i
  have contact := late.greenContacts t j
  rw [←equal] at contact
  have total := contacts_missing_total colour F.chosen F.W (late.redFamily s i)
  omega

open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse

theorem recruit_same_stage_four_windows {m : Nat} (tail : 1499≤m)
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
         ∃ F : Factory frame,∃ first : FirstWindowData F,Nonempty (FourWindowData first) := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,⟨first⟩⟩ :=
    ActualTailFirstWindow.recruit_same_stage_first_window tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  exact ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,F,first,
    recruit_four_windows tail colour symmetric red green blue
      (stage initial colour blue j) (exterior (stage initial colour blue j)) frame F first sizes cycleFree⟩

#check Erdos556External.ActualTailFourWindows.recruit_same_stage_four_windows
#print axioms Erdos556External.ActualTailFourWindows.recruit_same_stage_four_windows
end Erdos556External.ActualTailFourWindows
