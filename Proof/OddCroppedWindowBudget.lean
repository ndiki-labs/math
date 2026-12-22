module
import all Odd33ChargedWindow

namespace Erdos556External.OddCroppedWindowBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem select {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (long : 7≤q) :
    ∃ h : Nat,∃ room : h+3≤q,
      fourSum (fun i : Fin 4=>contacts P (firstRows Q h room i))≤
        (p+4*((q+1)/4))/((q+1)/4) := by
  let k := (q+1)/4
  let r := 4*k-1
  have positive : 0<k := by dsimp [k];omega
  have rounded : 4*k≤q+1 := by dsimp [k]; omega
  have size : r+1=4*k := by dsimp [r];omega
  have short : r≤q := by omega
  have longPrefix : 7≤r := by dsimp [r,k];omega
  let cropped : Path G.Adj (r+1) :=
    { vertex := fun i=>Q.vertex ⟨i.val,by have := i.isLt;omega⟩
      injective := by
        intro i j same
        exact Fin.ext (congrArg (fun a : Fin (q+1) => a.val) (Q.injective same))
      step := by
        intro i
        have := i.isLt
        exact Q.step ⟨i.val,by omega⟩ }
  have croppedApart : ∀ i j,P.vertex i≠cropped.vertex j := fun i j=>apart i _
  obtain ⟨h,room,B,positions,bound⟩ :=
    FourBlockSelectionExact.select_exact (fun _ _ (e : G.Adj _ _)=>e.symm) P cropped croppedApart absent longPrefix
  have blocks : (r+1)/4=k := by rw [size];omega
  have estimate : (∑ i : Fin 4,contacts P (B.vertex i))≤(p+4*k)/k := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm]
    have checked : ((r+1)/4)*(∑ i : Fin 4,contacts P (B.vertex i))≤p+r+1 := bound
    rw [blocks,Nat.add_assoc,size] at checked
    exact checked
  have full : h+3≤q := room.trans short
  have same (i : Fin 4) : B.vertex i=firstRows Q h full i := positions i
  refine ⟨h,full,?_⟩
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,same,Nat.add_assoc,k] using estimate

#print axioms select
end Erdos556External.OddCroppedWindowBudget
