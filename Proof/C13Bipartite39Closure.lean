module
import all C13Bipartite39SameColour
import all Erdos556External.GreenNucleusBridge

/-! Christian Hissibini, private. Close the actual order-39 two-kernel
branch. The opposite colours use the qualified five-witness bridge. -/
namespace Erdos556External.C13Bipartite39Closure

open Erdos556 C13Bipartite39TwoKernels
open C13Bipartite39BicolourInputs (Input)
set_option autoImplicit false

private theorem select (D : Finset (Fin 49)) {n : Nat} (budget : n≤D.card) :
    ∃ f : Fin n↪Fin 49,∀ i,f i∈D := by
  classical
  let T := ↥(D : Set (Fin 49))
  have card : Fintype.card T=D.card := by simp [T]
  let idx := (finCongr card.symm).trans (Fintype.equivFin T).symm
  let f (i : Fin n) : T := idx (Fin.castLE budget i)
  exact ⟨⟨fun i=>(f i).val,fun i j eq=>Fin.ext (congrArg (fun j : Fin D.card=>j.val)
    (idx.injective (Subtype.ext eq)))⟩,fun i=>(f i).property⟩

private def flip {colour : EdgeColouring 49} {red green : Fin 3}
    (S : Input colour red green) : Input colour green red :=
  ⟨S.A,S.B,S.witnesses,S.count,S.apart,S.freshA,S.freshB,
    fun i j ne=>(S.insideA i j ne).symm,fun i j ne=>(S.insideB i j ne).symm,
    fun w mem i=>(S.intoA w mem i).symm,fun w mem i=>(S.intoB w mem i).symm⟩

private theorem opposite (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (S : Input colour red green)
    (K : Kernel colour green red (Set.range S.A)) (L : Kernel colour red green (Set.range S.B)) :
    MonochromaticCycle 13 colour := by
  obtain ⟨A,onA⟩ := select K.small (n:=6) (by simp [K.sizeSmall])
  obtain ⟨B,onB⟩ := select K.large (n:=6) (by simp [K.sizeLarge])
  obtain ⟨P,onP⟩ := select L.small (n:=5) (by simp [L.sizeSmall])
  obtain ⟨Q,onQ⟩ := select L.large (n:=6) (by simp [L.sizeLarge])
  obtain ⟨W,onW⟩ := select S.witnesses (n:=5) (by simp [S.count])
  have atA (i : Fin 6) : A i∈Set.range S.A := K.inSmall _ (onA i)
  have atB (i : Fin 6) : B i∈Set.range S.A := K.inLarge _ (onB i)
  have atP (i : Fin 5) : P i∈Set.range S.B := L.inSmall _ (onP i)
  have atQ (i : Fin 6) : Q i∈Set.range S.B := L.inLarge _ (onQ i)
  have apart {u v : Fin 49} (uB : u∈Set.range S.B) (vA : v∈Set.range S.A) : u≠v := by
    obtain ⟨i,rfl⟩ := uB
    obtain ⟨j,rfl⟩ := vA
    exact (S.apart j i).symm
  have aFresh {u : Fin 49} (uA : u∈Set.range S.A) (i : Fin 5) : u≠W i := by
    obtain ⟨j,rfl⟩ := uA
    exact fun eq=>S.freshA j (eq.symm ▸ onW i)
  have bFresh {u : Fin 49} (uB : u∈Set.range S.B) (i : Fin 5) : u≠W i := by
    obtain ⟨j,rfl⟩ := uB
    exact fun eq=>S.freshB j (eq.symm ▸ onW i)
  have aPaint (i : Fin 5) {u : Fin 49} (uA : u∈Set.range S.A) :
      colour (W i) u=red ∨ colour (W i) u=green := by
    obtain ⟨j,rfl⟩ := uA
    exact S.intoA _ (onW i) j
  have bPaint (i : Fin 5) {u : Fin 49} (uB : u∈Set.range S.B) :
      colour (W i) u=red ∨ colour (W i) u=green := by
    obtain ⟨j,rfl⟩ := uB
    exact S.intoB _ (onW i) j
  apply GreenNucleusBridge.cycle_from_two_opposite_nuclei_and_five_witnesses
    (m:=6) (by decide) colour symm red green A B Q P W
    A.injective B.injective P.injective Q.injective W.injective
    (fun i j eq=>Finset.disjoint_left.mp K.separate (onA i) (eq.symm ▸ onB j))
    (fun i j eq=>Finset.disjoint_left.mp L.separate (onP i) (eq.symm ▸ onQ j))
    (fun i j=>apart (atP i) (atA j)) (fun i j=>apart (atQ i) (atA j))
    (fun i j=>apart (atP i) (atB j)) (fun i j=>apart (atQ i) (atB j))
    (fun i j ne=>K.insideSmall _ (onA i) _ (onA j) (fun eq=>ne (A.injective eq)))
    (fun i j ne=>K.insideLarge _ (onB i) _ (onB j) (fun eq=>ne (B.injective eq)))
    (fun i j ne=>L.insideSmall _ (onP i) _ (onP j) (fun eq=>ne (P.injective eq)))
    (fun i j ne=>L.insideLarge _ (onQ i) _ (onQ j) (fun eq=>ne (Q.injective eq)))
    (fun i j=>K.across _ (onA i) _ (onB j)) (fun i j=>L.across _ (onP i) _ (onQ j))
    (fun i=>⟨fun j=>aFresh (atA j) i,fun j=>aFresh (atB j) i,
      fun j=>bFresh (atP j) i,fun j=>bFresh (atQ j) i⟩)
  intro i u hu
  rcases hu with (⟨j,rfl⟩ | ⟨j,rfl⟩) | (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact aPaint i (atA j)
  · exact aPaint i (atB j)
  · exact bPaint i (atP j)
  exact bPaint i (atQ j)

theorem cycle_from_input (stability : C13StableClosesNineteen.Stability)
    (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (different : red≠green) (S : Input colour red green) :
    MonochromaticCycle 13 colour := by
  classical
  by_contra absent
  obtain ⟨cA,dA,cB,dB,pA,pB,⟨K⟩,⟨L⟩⟩ := both stability colour symm red green different absent S
  rcases pA with ⟨ca,da⟩|⟨ca,da⟩ <;> rcases pB with ⟨cb,db⟩|⟨cb,db⟩
    <;> rw [ca,da] at K <;> rw [cb,db] at L
  · exact C13Bipartite39SameColour.excludes colour symm red green red red green S
      (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) K L absent
  · exact absent (opposite colour symm green red (flip S) K L)
  · exact absent (opposite colour symm red green S K L)
  exact C13Bipartite39SameColour.excludes colour symm red green green green red S
    (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) K L absent

theorem cycle_at_block (stability : C13StableClosesNineteen.Stability)
    (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (b : Fin 39 ↪ Fin 49)
    (stable : C13BipartiteBlock.StableCap (RamseyC9.colourGraph colour symm blue) 20)
    (two : ((RamseyC9.colourGraph colour symm blue).induced b).IsTwoConnected)
    (bip : ((RamseyC9.colourGraph colour symm blue).induced b).Bipartite)
    (dense : 337≤((RamseyC9.colourGraph colour symm blue).induced b).edgeCount)
    (one : ∀ x,(∀ i,b i≠x) → ∀ i j,(RamseyC9.colourGraph colour symm blue).Adj x (b i) →
      (RamseyC9.colourGraph colour symm blue).Adj x (b j) → i=j) :
    MonochromaticCycle 13 colour := by
  classical
  by_contra absent
  obtain ⟨S⟩ := C13Bipartite39BicolourInputs.recruit colour symm red green blue rg rb gb
    b stable two bip dense one absent
  exact absent (cycle_from_input stability colour symm red green rg S)

#check cycle_at_block
#print axioms cycle_at_block

end Erdos556External.C13Bipartite39Closure
