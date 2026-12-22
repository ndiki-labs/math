module
import all C13NearCliqueCutPaths
import all Erdos556External.CliqueKernelWeakClass

/-! Christian Hissibini, private. Use the actual prescribed green
paths from a nearly complete cut to recruit the same exterior classes. -/
namespace Erdos556External.C13NearCutExterior

open Erdos556 CommonNeighbourPools CliqueKernelPreparation CliqueKernelWeakClass
open C13NearCliqueCutPaths (On)
set_option autoImplicit false

def Across {N : Nat} (G : RamseyC9.Graph N) (A B : List (Fin N)) : Prop :=
  ∀ x∈A,∀ y∈B,Nonempty (On (k:=11) G x y A B)

def Within {N : Nat} (G : RamseyC9.Graph N) (A B : List (Fin N)) : Prop :=
  ∀ x∈B,∀ y∈B,x≠y → Nonempty (On (k:=10) G x y A B)

theorem sides {N : Nat} (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (A B : List (Fin N)) (paths : Across (RamseyC9.colourGraph colour symm green) A B)
    (avoid : ¬MonochromaticCycle 13 colour) (z : Fin N) (za : z∉A) (zb : z∉B) :
    (∀ x∈A,colour z x≠green) ∨ (∀ y∈B,colour z y≠green) := by
  classical
  by_contra! both
  obtain ⟨x,hx,first⟩ := both.1
  obtain ⟨y,hy,last⟩ := both.2
  let G := RamseyC9.colourGraph colour symm green
  obtain ⟨P⟩ := paths x hx y hy
  have fresh (i : Fin 12) : P.val.vertex i≠z := fun eq=>
    (P.property i).elim (fun h=>za (eq ▸ h)) (fun h=>zb (eq ▸ h))
  let Q := P.val.snoc z fresh (show G.Adj y z from ⟨fun eq=>zb (eq ▸ hy),(symm y z).trans last⟩)
  apply avoid
  exact ⟨Q.vertex,Q.injective,green,fun i=>
    (G.cycle_embedding_of_closed_path Q ⟨fun eq=>za (eq.symm ▸ hx),first⟩ i).2⟩

theorem strong_not_green {N : Nat} (colour : EdgeColouring N)
    (symm : ∀ x y,colour x y=colour y x) (green : Fin 3)
    (A B : List (Fin N)) (bND : B.Nodup) (paths : Within (RamseyC9.colourGraph colour symm green) A B)
    (avoid : ¬MonochromaticCycle 13 colour)
    {x y : Fin N} (different : x≠y) (xOut : x∉A ∧ x∉B) (yOut : y∉A ∧ y∉B)
    (xMany : 2≤(neighbours B colour green x).length)
    (yMany : 2≤(neighbours B colour green y).length) : colour x y≠green := by
  intro edge
  obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours B colour green x) []
    (bND.filter _) (by simp;omega)
  obtain ⟨v,hv,fresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour green y) [u]
    (bND.filter _) (by simp;omega)
  have uData : u∈B ∧ colour x u=green := by simpa [neighbours] using hu
  have vData : v∈B ∧ colour y v=green := by simpa [neighbours] using hv
  have uv : u≠v := by intro eq;exact fresh (by simp [eq])
  let G := RamseyC9.colourGraph colour symm green
  obtain ⟨P⟩ := paths u uData.1 v vData.1 uv
  have outsider {z : Fin N} (out : z∉A ∧ z∉B) (i : Fin 11) : P.val.vertex i≠z := fun eq=>
    (P.property i).elim (fun h=>out.1 (eq ▸ h)) (fun h=>out.2 (eq ▸ h))
  let Q := P.val.snoc y (outsider yOut) (show G.Adj v y from
    ⟨fun eq=>yOut.2 (eq ▸ vData.1),(symm v y).trans vData.2⟩)
  have Qfresh (i : Fin 12) : Q.vertex i≠x := by
    induction i using Fin.lastCases with
    | last => rw [Q.last];exact different.symm
    | cast i =>
      change Fin.lastCases y P.val.vertex i.castSucc≠x
      rw [Fin.lastCases_castSucc]
      exact outsider xOut i
  let W := Q.snoc x Qfresh (show G.Adj y x from ⟨different.symm,(symm y x).trans edge⟩)
  apply avoid
  exact ⟨W.vertex,W.injective,green,fun i=>
    (G.cycle_embedding_of_closed_path W ⟨fun eq=>xOut.2 (eq.symm ▸ uData.1),uData.2⟩ i).2⟩

theorem weak_recruit {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue)
    (A B : List (Fin N)) (bND : B.Nodup)
    (paths : Within (RamseyC9.colourGraph colour symmetric green) A B)
    (cycleFree : ¬MonochromaticCycle 13 colour)
    (P : Prepared (m:=6) colour red green blue A B) (largeX : 13≤P.X.length) :
    Nonempty (Weak P) := by
  classical
  have xND := (List.nodup_append.mp P.partitionND).1
  have xOutside : ∀ x∈P.X,x∉A ∧ x∉B := fun x hx=>P.reserves.remainingOutside x (P.xInside hx)
  have outsideLeft : ∀ x∈P.X,∀ a∈P.reserves.left,x≠a := by
    intro x hx a ha eq
    exact (xOutside x hx).1 (eq.symm ▸ P.reserves.leftInside ha)
  have noRedX := CliqueForestRedPools.red_independent (by decide : 0<6) colour symmetric red
    P.reserves.left P.X P.reserves.leftND xND (by omega) outsideLeft
    (fun x hx y hy _=>P.commonX x hx y hy) cycleFree
  let W := P.X.filter (fun x=>decide ((neighbours B colour green x).length≤1))
  let T := DistinctRepresentatives.available P.X W
  have wData : ∀ x,x∈W ↔ x∈P.X ∧ (neighbours B colour green x).length≤1 := by
    intro x;simp [W]
  have tData : ∀ x,x∈T ↔ x∈P.X ∧ x∉W := fun x=>DistinctRepresentatives.mem_available x P.X W
  have tInside : T⊆P.X := fun x hx=>((tData x).mp hx).1
  have strong (x : Fin N) (hx : x∈T) : 2≤(neighbours B colour green x).length := by
    by_contra! small
    exact ((tData x).mp hx).2 ((wData x).mpr ⟨tInside hx,by omega⟩)
  have blueClique : ∀ x∈T,∀ y∈T,x≠y→colour x y=blue := by
    intro x hx y hy ne
    exact ((palette (colour x y)).resolve_left (noRedX x (tInside hx) y (tInside hy) ne)).resolve_left
      (strong_not_green colour symmetric green A B bND paths cycleFree ne
        (xOutside x (tInside hx)) (xOutside y (tInside hy)) (strong x hx) (strong y hy))
  have blueCap := CliqueInsertion.clique_length_lt (by decide : 3≤13) T (xND.filter _)
    colour blue blueClique cycleFree
  have budget := DistinctRepresentatives.available_budget P.X W xND
  change P.X.length≤T.length+W.length at budget
  exact ⟨{
    W := W
    distinct := xND.filter _
    inside := fun x hx=>((wData x).mp hx).1
    exactMembers := wData
    positive := by omega
    redFreeX := noRedX
    singleton := by intro small;have order := P.order;constructor <;> omega }⟩

#print axioms sides
#print axioms weak_recruit
end Erdos556External.C13NearCutExterior
