module
import all C13AugmentedSameColour
import all C13AugmentedOppositeColour
import all C13Bipartite39AtFrontier

/-! Christian Hissibini, private. Close the two augmented sides and their common reserve,
with the extra vertex in the smaller side allowed to lie outside the block. -/
namespace Erdos556External.C13CleanAugmentedClosure

open Erdos556 C13AugmentedKernel
open RamseyC9 (colourGraph VertexSubset)
set_option autoImplicit false

private def flip {colour : EdgeColouring 49} {a b : Fin 3} {base aux : Finset (Fin 49)}
    (S : C13SingleHoleShore.Shore colour a b base aux) :
    C13SingleHoleShore.Shore colour b a base aux :=
  ⟨S.vertex,S.within,S.a,S.b,fun i j ne h=>(S.palette i j ne h).symm⟩

structure Input (G : RamseyC9.Graph 49) where
  a : Finset (Fin 49)
  b : Finset (Fin 49)
  auxA : Finset (Fin 49)
  auxB : Finset (Fin 49)
  witnesses : Finset (Fin 49)
  sizeA : (a∪auxA).card=19
  sizeB : (b∪auxB).card=19
  fewA : auxA.card≤2
  fewB : auxB.card≤2
  supply : 8≤witnesses.card
  sidesApart : Disjoint (a∪auxA) (b∪auxB)
  freshA : Disjoint witnesses (a∪auxA)
  freshB : Disjoint witnesses (b∪auxB)
  cleanA : ∀ u∈a,∀ v∈a∪auxA∪witnesses,¬G.Adj u v
  cleanB : ∀ u∈b,∀ v∈b∪auxB∪witnesses,¬G.Adj u v

theorem excludes (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (avoid : ¬MonochromaticCycle 13 colour)
    (S : Input (colourGraph colour symm blue)) : False := by
  classical
  let red := blue+1
  let green := blue+2
  have rg : red≠green := by
    intro eq
    have h := congrArg Fin.val eq
    change (blue.val+1)%3=(blue.val+2)%3 at h
    have := blue.isLt
    omega
  have rb : red≠blue := by
    intro eq
    have h := congrArg Fin.val eq
    change (blue.val+1)%3=blue.val at h
    have := blue.isLt
    omega
  have gb : green≠blue := by
    intro eq
    have h := congrArg Fin.val eq
    change (blue.val+2)%3=blue.val at h
    have := blue.isLt
    omega
  let H := colourGraph colour symm blue
  have clearA (x : Fin 49) (hx : x∈S.a) (y : Fin 49) (hy : y∈S.a∪S.auxA) :
      ¬H.Adj x y := S.cleanA x hx y (Finset.mem_union_left _ hy)
  have clearB (x : Fin 49) (hx : x∈S.b) (y : Fin 49) (hy : y∈S.b∪S.auxB) :
      ¬H.Adj x y := S.cleanB x hx y (Finset.mem_union_left _ hy)
  obtain ⟨L⟩ := C13SingleHoleShore.recruit colour symm red green blue rg rb gb S.a S.auxA S.sizeA S.fewA clearA
  obtain ⟨R⟩ := C13SingleHoleShore.recruit colour symm red green blue rg rb gb S.b S.auxB S.sizeB S.fewB clearB
  have stability := C13StabilityOnColourBlocks.stability C13Order15Kernel.order15 C13StabilityStop.stability_stop
  have nucleus {base aux : Finset (Fin 49)}
      (T : C13SingleHoleShore.Shore colour red green base aux) (few : aux.card≤2)
      (clean : ∀ x∈base,∀ y∈base∪aux,¬H.Adj x y) :
      Nonempty (Nucleus colour symm red green base aux) ∨ Nonempty (Nucleus colour symm green red base aux) := by
    obtain ⟨c,P,choice,rim⟩ := C13SingleHoleShore.cycle14 stability colour symm red green rg avoid T
    rcases choice with eq|eq
    · exact Or.inl (recruit colour symm red green blue rg rb gb avoid T few clean P (fun i=>(rim i).trans eq))
    exact Or.inr (recruit colour symm green red blue rg.symm gb rb avoid (flip T) few clean P (fun i=>(rim i).trans eq))
  have palette (base aux : Finset (Fin 49)) (apart : Disjoint S.witnesses (base∪aux))
      (clean : ∀ x∈base,∀ w∈S.witnesses,¬H.Adj x w) :
      ∀ w∈S.witnesses,∀ x∈base,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rcases CliqueKernelClosure.colour_palette red green blue (colour w x) rg rb gb with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    have different : w≠x := fun eq=>Finset.disjoint_left.mp apart hw (eq.symm ▸ Finset.mem_union_left _ hx)
    exact (clean x hx w hw (H.symmetric ⟨different,h⟩)).elim
  have paintA := palette S.a S.auxA S.freshA
    (fun x hx w hw=>S.cleanA x hx w (Finset.mem_union_right _ hw))
  have paintB := palette S.b S.auxB S.freshB
    (fun x hx w hw=>S.cleanB x hx w (Finset.mem_union_right _ hw))
  have enough := S.supply
  rcases nucleus L S.fewA clearA with ⟨⟨A⟩⟩|⟨⟨A⟩⟩ <;> rcases nucleus R S.fewB clearB with ⟨⟨B⟩⟩|⟨⟨B⟩⟩
  · exact C13AugmentedSameColour.excludes colour symm red green A B S.witnesses enough S.sidesApart S.freshA S.freshB paintA paintB avoid
  · exact C13AugmentedOppositeColour.excludes colour symm green red A B S.witnesses enough S.sidesApart S.freshA S.freshB
      paintA (fun w hw x hx=>(paintB w hw x hx).symm) avoid
  · exact C13AugmentedOppositeColour.excludes colour symm red green A B S.witnesses enough S.sidesApart S.freshA S.freshB
      (fun w hw x hx=>(paintA w hw x hx).symm) paintB avoid
  exact C13AugmentedSameColour.excludes colour symm green red A B S.witnesses enough S.sidesApart S.freshA S.freshB
    (fun w hw x hx=>(paintA w hw x hx).symm) (fun w hw x hx=>(paintB w hw x hx).symm) avoid

#print axioms excludes
end Erdos556External.C13CleanAugmentedClosure
