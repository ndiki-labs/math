module
import all Erdos556External.CliqueKernelPreparation
import all Erdos556External.CliqueKernelExterior
import all Erdos556External.CliqueInsertion

/-! Private #556, Christian Hissibini.
r85 C11-STABLES, "Fermeture sur les sommets extérieurs".
Recruit W from the actual larger class, prove its nonemptiness and the
exact singleton sizes. No independent-class or blue-clique premise is
supplied: they follow from the recruited red pools and real green paths.
The two final branches and the global stable-set bound remain OPEN.
-/
namespace Erdos556External.CliqueKernelWeakClass
open Erdos556 CommonNeighbourPools CliqueKernelPreparation
set_option autoImplicit false

structure Weak {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {A B : List (Fin N)} (P : Prepared (m:=m) colour red green blue A B) where
  W : List (Fin N)
  distinct : W.Nodup
  inside : W⊆P.X
  exactMembers : ∀ x,x∈W ↔ x∈P.X ∧ (neighbours B colour green x).length≤1
  positive : 1≤W.length
  redFreeX : ∀ x∈P.X,∀ y∈P.X,x≠y → colour x y≠red
  singleton : W.length≤1 → P.X.length=2*m+1 ∧ P.Y.length=2*m

theorem recruit {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : m-1≤A.length) (roomB : m≤B.length)
    (apart : ∀ a∈A,∀ b∈B,a≠b)
    (cut : ∀ a∈A,∀ b∈B,colour a b=green)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (P : Prepared (m:=m) colour red green blue A B) (largeX : 2*m+1≤P.X.length) :
    Nonempty (Weak P) := by
  classical
  have xND := (List.nodup_append.mp P.partitionND).1
  have xOutside : ∀ x∈P.X,x∉A ∧ x∉B := fun x hx => P.reserves.remainingOutside x (P.xInside hx)
  have outsideLeft : ∀ x∈P.X,∀ a∈P.reserves.left,x≠a := by
    intro x hx a ha eq
    exact (xOutside x hx).1 (eq.symm ▸ P.reserves.leftInside ha)
  have noRedX := CliqueForestRedPools.red_independent (by omega : 0<m) colour symmetric red
    P.reserves.left P.X P.reserves.leftND xND (by omega) outsideLeft
    (fun x hx y hy _ => P.commonX x hx y hy) cycleFree
  let W := P.X.filter (fun x => decide ((neighbours B colour green x).length≤1))
  let T := DistinctRepresentatives.available P.X W
  have wData : ∀ x,x∈W ↔ x∈P.X ∧ (neighbours B colour green x).length≤1 := by
    intro x;simp [W]
  have tData : ∀ x,x∈T ↔ x∈P.X ∧ x∉W := fun x => DistinctRepresentatives.mem_available x P.X W
  have tInside : T⊆P.X := fun x hx => ((tData x).mp hx).1
  have strong : ∀ x∈T,2≤(neighbours B colour green x).length := by
    intro x hx
    by_cases small : (neighbours B colour green x).length≤1
    · exact False.elim (((tData x).mp hx).2 ((wData x).mpr ⟨tInside hx,small⟩))
    · omega
  have blueClique := CliqueKernelExterior.blue_clique two colour symmetric red green blue A B T aND bND
    roomA roomB apart cut (fun x hx => xOutside x (tInside hx)) strong
    (fun x hx y hy ne => noRedX x (tInside hx) y (tInside hy) ne)
    (fun x _ y _ _ => palette (colour x y)) cycleFree
  have blueCap := CliqueInsertion.clique_length_lt (by omega : 3≤2*m+1) T (xND.filter _)
    colour blue blueClique cycleFree
  have budget := DistinctRepresentatives.available_budget P.X W xND
  change P.X.length≤T.length+W.length at budget
  exact ⟨{
    W := W
    distinct := xND.filter _
    inside := fun x hx => ((wData x).mp hx).1
    exactMembers := wData
    positive := by omega
    redFreeX := noRedX
    singleton := by intro small;have order := P.order;constructor <;> omega }⟩

#print axioms Erdos556External.CliqueKernelWeakClass.recruit
end Erdos556External.CliqueKernelWeakClass
