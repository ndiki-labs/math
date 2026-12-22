module
import all OddSingleShore
import all C13TriangleBook
import all Erdos556External.CutEdgeBudget

namespace Erdos556External.OddWideShore
open Erdos556 RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev V (m : Nat):=Fin (8*m+1)
variable {m : Nat}
variable {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph (8*m+1)} {A B E : Finset (V m)} {f : V m→V m}

def Free (G : Graph (8*m+1)) (A : Finset (V m)) := ∀ x∈A,∀ y∈A,¬G.Adj x y

structure Frame (G : Graph (8*m+1)) (A B E : Finset (V m)) (f : V m→V m) : Prop where
  left : Free G A
  right : Free G B
  sep : Disjoint A B
  off : Disjoint (A∪B) E
  total : A.card+B.card+E.card=8*m+1
  anchored : ∀ x∈E,∀ y∈E,G.Adj x y→f x=f y
  touch : ∀ x∈E,∀ a∈A∪B,G.Adj x a→a=f x
  stable : ∀ X : Finset (V m),Free G X → X.card≤4*m-4
  clear : ∀ U W : Finset (V m),Free G U → Disjoint U W →
    (∀ x∈W,∀ y∈U,¬G.Adj x y) → 3*m+1≤U.card → U.card+W.card≤4*m

theorem clear (six : 6≤m) (no : ¬MonochromaticCycle (2*m+1) colour)
    (U W : Finset (V m)) (stable : Free (colourGraph colour sym blue) U) (apart : Disjoint U W)
    (away : ∀ x∈W,∀ y∈U,¬(colourGraph colour sym blue).Adj x y)
    (large : 3*m+1≤U.card) : U.card+W.card≤4*m := by
  by_contra! few
  have eq := Finset.card_union_of_disjoint apart
  exact OddSingleShore.impossible six sym blue U.toList (U∪W).toList
    (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ hx=>Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp hx)))
    (by simpa) (by rw [Finset.length_toList];omega) (by
      intro x hx y hy ne edge
      rcases Finset.mem_union.mp (Finset.mem_toList.mp hx) with good|good
      · exact stable _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩
      exact away _ good y (Finset.mem_toList.mp hy) ⟨ne,edge⟩) no

section
variable (F : Frame G A B E f)
include F

theorem flip : Frame G B A E f where
  left := F.right
  right := F.left
  sep := F.sep.symm
  off := by rw [Finset.union_comm];exact F.off
  total := by rw [add_comm B.card];exact F.total
  anchored := F.anchored
  touch := by rw [Finset.union_comm];exact F.touch
  stable := F.stable
  clear := F.clear

theorem avoid (U W : Finset (V m)) (sub : U⊆A) (ext : W⊆E)
    (safe : ∀ x∈W,f x∉U) (large : 3*m+1≤U.card) : U.card+W.card≤4*m := by
  exact F.clear U W (fun _ hx _ hy=>F.left _ (sub hx) _ (sub hy))
    (F.off.mono (sub.trans Finset.subset_union_left) ext) (by
      intro x hx y hy e
      exact safe x hx ((F.touch _ (ext hx) _ (Finset.mem_union_left _ (sub hy)) e) ▸ hy)) large

end

#print axioms clear
#print axioms flip
#print axioms avoid
end Erdos556External.OddWideShore
