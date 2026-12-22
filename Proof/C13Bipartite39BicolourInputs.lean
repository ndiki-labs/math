module
import all C13Bipartite39CleanSides
import all C13NineteenColourFrontier
import all Erdos556External.CliqueKernelClosure

/-! Christian Hissibini, private. The order-19 subproblems for a real
blue block of order 39, in C13-BIPARTITE37-39. -/
namespace Erdos556External.C13Bipartite39BicolourInputs

open Erdos556 (EdgeColouring MonochromaticCycle)
open RamseyC9
open ExteriorBlockReduction (ContainsExact)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

private noncomputable def labelSet {n m : Nat} (S : Finset (Fin n)) (size : S.card=m) :
    Fin m ↪ Fin n := by
  classical
  have count : Fintype.card (↥(S : Set (Fin n)))=m := by simpa using size
  let index := (finCongr count.symm).trans (Fintype.equivFin (↥(S : Set (Fin n)))).symm
  exact ⟨fun i=>(index i).val,fun _ _ e=>index.injective (Subtype.ext e)⟩

private theorem label_mem {n m : Nat} (S : Finset (Fin n)) (size : S.card=m) (i : Fin m) :
    labelSet S size i∈S := by
  classical
  exact ((Fintype.equivFin (↥(S : Set (Fin n)))).symm _).property

structure Input (colour : Erdos556.EdgeColouring 49) (red green : Fin 3) where
  A : Fin 19 ↪ Fin 49
  B : Fin 19 ↪ Fin 49
  witnesses : Finset (Fin 49)
  count : witnesses.card=10
  apart : ∀ i j,A i≠B j
  freshA : ∀ i,A i∉witnesses
  freshB : ∀ i,B i∉witnesses
  insideA : ∀ i j,i≠j→colour (A i) (A j)=red ∨ colour (A i) (A j)=green
  insideB : ∀ i j,i≠j→colour (B i) (B j)=red ∨ colour (B i) (B j)=green
  intoA : ∀ w∈witnesses,∀ i,colour w (A i)=red ∨ colour w (A i)=green
  intoB : ∀ w∈witnesses,∀ i,colour w (B i)=red ∨ colour w (B i)=green

theorem recruit (colour : Erdos556.EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (b : Fin 39 ↪ Fin 49)
    (stable : StableCap (colourGraph colour symm blue) 20)
    (two : ((colourGraph colour symm blue).induced b).IsTwoConnected)
    (bip : ((colourGraph colour symm blue).induced b).Bipartite)
    (dense : 337≤((colourGraph colour symm blue).induced b).edgeCount)
    (one : ∀ x,(∀ i,b i≠x) → ∀ i j,(colourGraph colour symm blue).Adj x (b i) →
      (colourGraph colour symm blue).Adj x (b j) → i=j)
    (no13 : ¬MonochromaticCycle 13 colour) : Nonempty (Input colour red green) := by
  classical
  let G := colourGraph colour symm blue
  have avoid : ¬ContainsExact G 13 := by
    rintro ⟨f,distinct,links⟩
    exact no13 ⟨f,distinct,blue,fun i=>(links i).2⟩
  obtain ⟨S⟩ := C13Bipartite39CleanSides.recruit G b stable two bip dense avoid one
  let A := labelSet S.A S.aSize
  let B := labelSet S.B S.bSize
  have a (i : Fin 19) : A i∈S.A := label_mem _ _ _
  have z (i : Fin 19) : B i∈S.B := label_mem _ _ _
  have apartA (i : Fin 19) : A i∉S.W :=
    fun h=>Finset.disjoint_left.mp S.wA h (a i)
  have apartB (i : Fin 19) : B i∉S.W :=
    fun h=>Finset.disjoint_left.mp S.wB h (z i)
  have paint (u v : Fin 49) (different : u≠v) (none : ¬G.Adj u v) :
      colour u v=red ∨ colour u v=green := by
    rcases CliqueKernelClosure.colour_palette red green blue (colour u v) rg rb gb with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    exact (none ⟨different,h⟩).elim
  refine ⟨⟨A,B,S.W,S.wSize,?_,apartA,apartB,?_,?_,?_,?_⟩⟩
  · intro i j eq
    exact Finset.disjoint_left.mp S.apart (a i) (eq.symm ▸ z j)
  · exact fun i j ne=>paint _ _ (fun h=>ne (A.injective h)) (S.noInsideA _ (a i) _ (a j))
  · exact fun i j ne=>paint _ _ (fun h=>ne (B.injective h)) (S.noInsideB _ (z i) _ (z j))
  · exact fun w hw i=>paint _ _ (fun eq=>apartA i (eq ▸ hw)) (S.noAcrossA w hw _ (a i))
  exact fun w hw i=>paint _ _ (fun eq=>apartB i (eq ▸ hw)) (S.noAcrossB w hw _ (z i))

theorem account (colour : Erdos556.EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (rg : red≠green) (no13 : ¬MonochromaticCycle 13 colour)
    (S : Input colour red green) :
    ∀ paint : Erdos556.EdgeColouring 19,
    (paint=(fun i j=>colour (S.A i) (S.A j)) ∨ paint=(fun i j=>colour (S.B i) (S.B j))) →
    MonochromaticCycle 14 paint ∨
      ∃ c, (c=red ∨ c=green) ∧
        ∃ H : Graph 19,∃ D : H.BlockDecomposition,∃ B∈D.blocks,
          (∀ i j,H.Adj i j ↔ i≠j ∧ paint i j=c) ∧
          18≤B.order ∧ (H.induced B.vertex).IsTwoConnected ∧
          66+B.order≤(H.induced B.vertex).edgeCount ∧ ¬(H.induced B.vertex).HasCycleAtLeast 13 := by
  intro paint description
  by_cases has : MonochromaticCycle 14 paint
  · exact Or.inl has
  right
  have localReduce (label : Fin 19 ↪ Fin 49) (assigned : paint=fun i j=>colour (label i) (label j))
      (palette : ∀ i j,i≠j→colour (label i) (label j)=red ∨ colour (label i) (label j)=green) :
      ∃ c, (c=red ∨ c=green) ∧
        ∃ H : Graph 19,∃ D : H.BlockDecomposition,∃ B∈D.blocks,
          (∀ i j,H.Adj i j ↔ i≠j ∧ paint i j=c) ∧
          18≤B.order ∧ (H.induced B.vertex).IsTwoConnected ∧
          66+B.order≤(H.induced B.vertex).edgeCount ∧ ¬(H.induced B.vertex).HasCycleAtLeast 13 := by
    have symmetric (i j : Fin 19) : paint i j=paint j i := by rw [assigned];exact symm _ _
    have noLocal13 : ¬MonochromaticCycle 13 paint := by
      rintro ⟨vertices,once,c,edges⟩
      refine no13 ⟨label∘vertices,label.injective.comp once,c,fun i=>?_⟩
      change colour (label (vertices i)) (label (vertices (Erdos556.next i)))=c
      simpa only [assigned] using edges i
    obtain ⟨c,inPalette,D,B,mem,ord,two,dense,small⟩ :=
      C13NineteenColourFrontier.reduce paint symmetric red green rg 0 0
        (fun i j ne _=>by rw [assigned];exact palette i j ne) noLocal13 has
    exact ⟨c,inPalette,colourGraph paint symmetric c,D,B,mem,fun _ _=>Iff.rfl,ord,two,dense,small⟩
  rcases description with redOrder|greenOrder
  · exact localReduce S.A redOrder S.insideA
  exact localReduce S.B greenOrder S.insideB

#print axioms recruit
#print axioms account
end Erdos556External.C13Bipartite39BicolourInputs
