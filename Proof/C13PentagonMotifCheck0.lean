module
import all C13PentagonMotifWindows

/-! Christian Hissibini, private. Kernel reflection for the frozen
windows of a single fixed motif. -/
namespace Erdos556External.C13PentagonMotifCheck0
open C13PentagonMotifWindows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev pattern := List Nat × Nat
private def casesOfWindow : List pattern := [([0, 1, 2, 9, 10],4),([0, 1, 8, 9, 10],4),([0, 1, 9],2),([0, 8],1),([0, 8, 9],2)]

private theorem w0 : C13Order49WindowSearch.search (compatible 0) (rows 0 [0, 1, 2, 9, 10]) 7=false := by decide +kernel
private theorem w1 : C13Order49WindowSearch.search (compatible 0) (rows 0 [0, 1, 8, 9, 10]) 7=false := by decide +kernel
private theorem w2 : C13Order49WindowSearch.search (compatible 0) (rows 0 [0, 1, 9]) 5=false := by decide +kernel
private theorem w3 : C13Order49WindowSearch.search (compatible 0) (rows 0 [0, 8]) 4=false := by decide +kernel
private theorem w4 : C13Order49WindowSearch.search (compatible 0) (rows 0 [0, 8, 9]) 5=false := by decide +kernel

private theorem patternsChecked : casesOfWindow.all (fun w =>
    !(C13Order49WindowSearch.search (compatible 0) (rows 0 w.1)
      (cap 0*w.1.length-w.2+1)))=true := by
  simp [casesOfWindow,cap,w0,w1,w2,w3,w4]

private theorem verified : ∀ i : Fin 12,
    let q := i.val+18
    let pack := schedule 0 q
    decide ((pack.flatMap Prod.fst).Nodup)=true ∧
    pack.all (fun w => decide ((∀ x∈w.1,x<q) ∧ w.1.Pairwise (·<·) ∧
      w.2≤cap 0*w.1.length) &&
      casesOfWindow.contains (w.1.map (·-w.1.headD 0),w.2))=true := by
  decide +kernel

theorem checked (q : Nat) (lo : 18≤q) (hi : q≤29) : check 0 q=true := by
  have same : q-18+18=q := by omega
  obtain ⟨distinct,localOK⟩ := verified ⟨q-18,by omega⟩
  change decide (((schedule 0 (q-18+18)).flatMap Prod.fst).Nodup)=true at distinct
  change (schedule 0 (q-18+18)).all (fun w => _) = true at localOK
  rw [same] at distinct localOK
  unfold check
  apply Bool.and_eq_true_iff.mpr
  refine ⟨distinct,List.all_eq_true.mpr ?_⟩
  intro w hw
  obtain ⟨legal,has⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp localOK w hw)
  have hit := List.all_eq_true.mp patternsChecked _ (List.contains_iff_mem.mp has)
  simpa [legal] using hit

#print axioms checked
end Erdos556External.C13PentagonMotifCheck0
