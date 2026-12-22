module
import all C13PentagonTerminalNumbers
import all C13PentagonTerminalView

/-! Christian Hissibini, private. The actual two-pentagon deletion budget at
order 44 can be met only by a complete 17 by 17 terminal cut. -/
namespace Erdos556External.C13Order44TwoNumbers

open C13TerminalCutNumbers C13PentagonTerminalNumbers
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def f : Frame := ⟨34,221,[5,5]⟩

private def audit : Bool :=
  (List.range 21).all (fun a=>
    let b := 34-a
    if a+b=34 ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b then
      sideCheck f a b && (List.range (a+1)).all (fun p=>
        (List.range (b+1)).all (fun q=>decide (¬Valid f a b p q ∨ totalCap f a b p q<377 ∨
          (a=17 ∧ b=17 ∧ p=0 ∧ q=0))))
    else true)

private theorem checked : audit=true := by decide +kernel

theorem terminal (a b : Nat) (size : a+b=34) (order : a≤b) (cap : b≤20) (edges : f.edges≤a*b) :
    sideCheck f a b=true ∧ ∀ p q,p≤a → q≤b → Valid f a b p q →
      totalCap f a b p q<377 ∨ (a=17 ∧ b=17 ∧ p=0 ∧ q=0) := by
  have inA : a∈List.range 21 := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp checked a inA
  rw [show 34-a=b by omega,ite_eq_left ⟨size,order,cap,edges⟩] at row
  obtain ⟨first,checks⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨first,?_⟩
  intro p q low high proof
  have line := List.all_eq_true.mp checks p (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp line q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true cell : ¬Valid f a b p q ∨ _).resolve_left (fun no=>no proof)

#print axioms terminal

end Erdos556External.C13Order44TwoNumbers
