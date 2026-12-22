module
import all Erdos556External.BipartiteEvenPaths291
import all Erdos556External.MajorityCutSixPath
import Mathlib.Tactic.Ring

/-! Private R70 necessary even packet recruitment, Christian Hissibini.
Source r85 F/U two-colour cut. Recruit a colour, an actual dense core and
a simple 2h-edge path in the requested endpoint part. The same argument
uses stocks4h+1 for six and eight edges, retaining per-part loss h+1.
No majority colour/core/path is supplied. Consumer coupled packet packing
-> CoupledOddBand291, still OPEN. No helper admission or Ramsey claim.
-/
namespace Erdos556External.MajorityCutEvenPaths291
open Erdos556 Erdos556Splices
open MajorityCutSixPath (cutGraph actual_cut_partition deletion_budget_le chain_colour)
set_option autoImplicit false

theorem product_margin {h a b : Nat} (left : 4*h+1≤a) (right : 4*h+1≤b) :
    2*h*(a+b)<a*b := by
  have ae : 4*h+1+(a-(4*h+1))=a := by omega
  have be : 4*h+1+(b-(4*h+1))=b := by omega
  have polynomial (x y : Nat) :
      (4*h+1+x)*(4*h+1+y)=2*h*((4*h+1+x)+(4*h+1+y))+
        (4*h+1+(2*h+1)*(x+y)+x*y) := by ring
  have identity := polynomial (a-(4*h+1)) (b-(4*h+1))
  rw [ae,be] at identity
  omega

theorem recruit {N : Nat} (h : Nat) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green)
    (left right : List (Fin N)) (distinct : (left++right).Nodup)
    (leftPart : ∀ x∈left,part x=true) (rightPart : ∀ x∈right,part x=false)
    (palette : ∀ x∈left,∀ y∈right,colour x y=red ∨ colour x y=green)
    (leftStock : 4*h+1≤left.length) (rightStock : 4*h+1≤right.length)
    (preferred : Fin 3 → Bool) :
    ∃ (c : Fin 3) (vertices : List (Fin N)) (start : Fin N),
      (c=red ∨ c=green) ∧ Simple (fun x y=>colour x y=c) vertices ∧
      vertices.length=2*h+1 ∧ vertices.head?=some start ∧ part start=preferred c ∧
      vertices⊆left++right ∧
      (∀ b,(vertices.filter (fun x=>decide (part x=b))).length≤h+1) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then preferred c else !(preferred c)) := by
  have partition := actual_cut_partition colour symmetric part red green different left right leftPart rightPart palette
  have margin := product_margin leftStock rightStock
  have budget := deletion_budget_le h (left++right).length
  simp only [List.length_append] at budget
  have majority : ∃ c,(c=red ∨ c=green) ∧
      RamseyC9.deletionBudget h (left++right).length<(cutGraph colour symmetric part c).edgeCountIn (left++right) := by
    by_cases redMany : h*(left.length+right.length)<(cutGraph colour symmetric part red).edgeCountIn (left++right)
    · exact ⟨red,Or.inl rfl,by simpa only [List.length_append] using lt_of_le_of_lt budget redMany⟩
    · refine ⟨green,Or.inr rfl,?_⟩
      simp only [List.length_append]
      have doubled : 2*h*(left.length+right.length)=h*(left.length+right.length)+h*(left.length+right.length) := by ring
      omega
  obtain ⟨c,choice,surplus⟩ := majority
  obtain ⟨vertices,start,simple,size,first,correct,inside,loss,alternates⟩ := BipartiteEvenPaths291.from_edge_surplus
    h (cutGraph colour symmetric part c) part (fun _ _ h=>h.1) (left++right) distinct surplus (preferred c)
  exact ⟨c,vertices,start,choice,⟨simple.1,chain_colour colour symmetric part c vertices simple.2⟩,
    size,first,correct,inside,loss,alternates⟩

#print axioms product_margin
#print axioms recruit
end Erdos556External.MajorityCutEvenPaths291
