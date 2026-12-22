module
import all C13ColourAfterOrder42

/-! Christian Hissibini, private. Exclude the order-43 block by
carrying the real exterior, its contacts and its bipartite debt. -/
namespace Erdos556External.C13Order43ScalarChecks

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueProfileNumbers (ceiling)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

private abbrev widthAt (a : Fin 3) (q : Fin 12) : Nat := 43-clique a-(q.val+11)-1

private abbrev denseScore (a : Fin 3) (q : Fin 12) (s e : Nat) : Prop :=
  let w := widthAt a q
  let debt := (s*(w-s)-e)/2
  fixed a q+e+6*w+(clique a-3)*(2+2*debt)+8 <371+2*(w-2*debt)

private def denseRows (a : Fin 3) (q : Fin 12) : Bool :=
  let w := widthAt a q
  let boundary := C13SixLightCircumference.cap w
  if q.val+11≤ceiling a 43 ∧ w≤27 then
    (List.range (w+1)).all fun s=>
      (List.range (s*(w-s)-boundary)).all fun j=>decide (denseScore a q s (boundary+1+j))
  else true

private theorem denseChecked : ∀ a : Fin 3,∀ q : Fin 12,denseRows a q=true := by decide +kernel

theorem dense_numeric (a : Fin 3) (q : Fin 12) (fits : q.val+11≤ceiling a 43)
    (width : widthAt a q≤27) (s : Fin 28) (sFit : s.val≤widthAt a q) (e : Fin 183)
    (big : C13SixLightCircumference.cap (widthAt a q)<e.val)
    (small : e.val≤s.val*(widthAt a q-s.val)) : denseScore a q s.val e.val := by
  let boundary := C13SixLightCircumference.cap (widthAt a q)
  let j := e.val-(boundary+1)
  have row := denseChecked a q
  unfold denseRows at row
  dsimp only at row
  rw [ite_eq_left ⟨fits,width⟩] at row
  have atS := List.all_eq_true.mp row s.val (List.mem_range.mpr (by omega))
  have jFit : j<s.val*(widthAt a q-s.val)-boundary := by
    change boundary<e.val at big
    dsimp only [j]
    omega
  have proof := List.all_eq_true.mp atS j (List.mem_range.mpr jFit)
  have exactE : boundary+1+j=e.val := by
    change boundary<e.val at big
    dsimp only [j]
    omega
  change decide (denseScore a q s.val (boundary+1+j))=true at proof
  rw [exactE] at proof
  exact of_decide_eq_true proof

theorem costs : ∀ a : Fin 3,∀ q : Fin 12,q.val+11≤ceiling a 43 →
    let w := 43-clique a-(q.val+11)-1
    23≤w ∧ w≤28 ∧ q.val≤3 ∧ (w=28↔a=0 ∧ q=0) ∧
    ((a=0 ∧ q=1 ∨ a=1 ∧ q=0) → w=27 ∧ fixed a q≤49 ∧ C13SixLightCircumference.cap w≤170) ∧
    ((a=2 ∧ q=3) → w=23 ∧ C13SixLightCircumference.cap w≤122) ∧
    ((a=0 ∧ q=2 ∨ a=1 ∧ (q=1 ∨ q=2) ∨ a=2 ∧ (q=0 ∨ q=1 ∨ q=2)) →
      fixed a q+C13SixLightCircumference.cap w+(if a=2 ∧ q=2 then 7*w else 6*w)<371) := by
  decide +kernel


#print axioms dense_numeric
#print axioms costs
end Erdos556External.C13Order43ScalarChecks
