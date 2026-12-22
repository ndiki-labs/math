module
import all OddDiagonalGapBudget

namespace Erdos556External.OddReducedWindowBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def limit (p q : Nat) : Nat :=
  let k := (q+1)/4
  let length := 4*k
  (p+length-(p+length)/(length+1))/k

theorem select {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (long : 7≤q) :
    ∃ h : Nat,∃ room : h+3≤q,
      fourSum (fun i : Fin 4=>contacts P (firstRows Q h room i))≤limit p q := by
  classical
  let k := (q+1)/4
  let r := 4*k-1
  have positive : 0<k := by dsimp [k];omega
  have rounded : 4*k≤q+1 := by dsimp [k];omega
  have size : r+1=4*k := by dsimp [r];omega
  have short : r≤q := by omega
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
  have cap := OddDiagonalGapBudget.total G P cropped croppedApart absent
  let block (j : Fin k) (b : Fin 4) : Fin (r+1) := ⟨4*j.val+b.val,by
    have ja := j.isLt
    have ba := b.isLt
    omega⟩
  let value (j : Fin k) := ∑ b : Fin 4,contacts P (cropped.vertex (block j b))
  let A := {a : (Fin k×Fin 4)×Fin (p+1) //
    G.Adj (cropped.vertex (block a.1.1 a.1.2)) (P.vertex a.2)}
  let B := Σ j : Fin (r+1),{i : Fin (p+1) // G.Adj (cropped.vertex j) (P.vertex i)}
  let encode (a : A) : B := ⟨block a.val.1.1 a.val.1.2,⟨a.val.2,a.property⟩⟩
  have once : Function.Injective encode := by
    intro a b same
    have left := congrArg (fun s : B => s.1.val) same
    change 4*a.val.1.1.val+a.val.1.2.val=4*b.val.1.1.val+b.val.1.2.val at left
    have ar := a.val.1.2.isLt
    have br := b.val.1.2.isLt
    have right : a.val.2.val=b.val.2.val := congrArg (fun s : B=>s.2.val.val) same
    exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Fin.ext right))
  have count := Fintype.card_le_of_injective encode once
  let split : A ≃ (Σ j : Fin k,Σ b : Fin 4,{i : Fin (p+1) // G.Adj (cropped.vertex (block j b)) (P.vertex i)}) :=
    ⟨fun a=>⟨a.val.1.1,a.val.1.2,⟨a.val.2,a.property⟩⟩,
      fun a=>⟨((a.1,a.2.1),a.2.2.val),a.2.2.property⟩,
      by rintro ⟨⟨⟨j,b⟩,i⟩,h⟩;rfl,by rintro ⟨j,b,⟨i,h⟩⟩;rfl⟩
  have lhs : Fintype.card A=∑ j : Fin k,value j := by
    simpa only [Fintype.card_sigma,value,contacts] using Fintype.card_congr split
  have rhs : Fintype.card B=∑ j : Fin (r+1),contacts P (cropped.vertex j) := Fintype.card_sigma
  rw [lhs,rhs] at count
  have payment : (∑ j : Fin k,value j)+(p+4*k)/(4*k+1)≤p+4*k := by
    have base : p+r+1=p+4*k := by omega
    have step : r+2=4*k+1 := by omega
    rw [base,step] at cap
    omega
  have inhabit : ∃ v : Nat,∃ j : Fin k,value j=v := ⟨value ⟨0,positive⟩,⟨0,positive⟩,rfl⟩
  obtain ⟨j,equal⟩ := Nat.find_spec inhabit
  have best (i : Fin k) : value j≤value i := by
    rw [equal]
    exact Nat.find_min' inhabit ⟨i,rfl⟩
  have bounded : k*value j≤∑ i : Fin k,value i := by
    have compare := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin k)))=>best i)
    simpa using compare
  have windowBound : value j≤limit p q := by
    change value j≤(p+4*k-(p+4*k)/(4*k+1))/k
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.mul_comm]
    omega
  have room : 4*j.val+3≤q := by have has:=j.isLt;omega
  have same (i : Fin 4) : cropped.vertex (block j i)=firstRows Q (4*j.val) room i := rfl
  refine ⟨4*j.val,room,?_⟩
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,value,same,Nat.add_assoc] using windowBound

#print axioms select
end Erdos556External.OddReducedWindowBudget
