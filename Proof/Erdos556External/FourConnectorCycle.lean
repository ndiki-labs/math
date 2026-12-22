module
import all Erdos556External.FreshChainClosure
import all RamseyC9.DensityReduction

/-! Private #556, Christian Hissibini. One shared actual four-vertex
connector constructor for KR4.4, not one proof per local template.
Candidate, not admitted.
-/
namespace Erdos556External.FourConnectorCycle
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cycle_from_four_fresh_vertices {N d : Nat} (G : Graph N) {a b : Fin N}
    (P : G.SimplePath d a b) (positive : 1≤d) (v0 v1 v2 v3 : Fin N)
    (n01 : v0≠v1) (n02 : v0≠v2) (n03 : v0≠v3)
    (n12 : v1≠v2) (n13 : v1≠v3) (n23 : v2≠v3)
    (o0 : ∀ i,v0≠P.vertex i) (o1 : ∀ i,v1≠P.vertex i)
    (o2 : ∀ i,v2≠P.vertex i) (o3 : ∀ i,v3≠P.vertex i)
    (start : G.Adj b v0) (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2)
    (e23 : G.Adj v2 v3) (finish : G.Adj v3 a) : ContainsExact G (d+5) := by
  let f1 : Fin 1 → Fin N := fun _ => v0
  let f2 : Fin 2 → Fin N := Fin.lastCases v1 f1
  let f3 : Fin 3 → Fin N := Fin.lastCases v2 f2
  let f4 : Fin 4 → Fin N := Fin.lastCases v3 f3
  have d1 : Function.Injective f1 := by
    intro i j _
    exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have d2 : Function.Injective f2 := injective_lastCases v1 d1 (fun _ => n01)
  have a2 : ∀ i,f2 i≠v2 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [f2,Fin.lastCases_last] using n12
    | cast i => simpa only [f2,f1,Fin.lastCases_castSucc] using n02
  have d3 : Function.Injective f3 := injective_lastCases v2 d2 a2
  have a3 : ∀ i,f3 i≠v3 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [f3,Fin.lastCases_last] using n23
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa only [f3,f2,Fin.lastCases_castSucc,Fin.lastCases_last] using n13
      | cast i => simpa only [f3,f2,f1,Fin.lastCases_castSucc] using n03
  have d4 : Function.Injective f4 := injective_lastCases v3 d3 a3
  have outside : ∀ i j,f4 i≠P.vertex j := by
    intro i j
    induction i using Fin.lastCases with
    | last => simpa only [f4,Fin.lastCases_last] using o3 j
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa only [f4,f3,Fin.lastCases_castSucc,Fin.lastCases_last] using o2 j
      | cast i =>
        induction i using Fin.lastCases with
        | last => simpa only [f4,f3,f2,Fin.lastCases_castSucc,Fin.lastCases_last] using o1 j
        | cast i => simpa only [f4,f3,f2,f1,Fin.lastCases_castSucc] using o0 j
  have inner : ∀ i : Fin (4-1),G.Adj (f4 ⟨i.val,by have := i.isLt;omega⟩)
      (f4 ⟨i.val+1,by have := i.isLt;omega⟩) := by
    intro i
    have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by have := i.isLt;omega
    rcases cases with zero | one | two
    · have index : i=0 := Fin.ext zero
      subst i;exact e01
    · have index : i=1 := Fin.ext one
      subst i;exact e12
    · have index : i=2 := Fin.ext two
      subst i;exact e23
  have firstValue : f4 (⟨0,by decide⟩ : Fin 4)=v0 := rfl
  have lastValue : f4 (⟨4-1,by decide⟩ : Fin 4)=v3 := rfl
  exact FreshChainClosure.cycle_by_adjoining_fresh_chain (t:=4) G P positive (by decide)
    f4 d4 outside (by rw [firstValue];exact start) inner (by rw [lastValue];exact finish)

#check cycle_from_four_fresh_vertices
end Erdos556External.FourConnectorCycle
