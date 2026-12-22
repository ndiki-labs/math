module
import all Erdos556External.SmallDominatingCore
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Private #556 structural recruitment, Christian Hissibini.
r85, IMPAIRS-HALL-ORDRE-A-112-TRANSITIONS.md: every connected induced
subgraph of the codegree graph with independence <=2 has diameter <=3.
The proof checks the shortcut in a shortest walk and its literal vertices.
-/
namespace Erdos556External.ShortAlphaTwoPaths

open SimpleGraph
open scoped Classical
universe u

theorem shortest_no_long_chord {V : Type u} (G : SimpleGraph V) {a b : V}
    (p : G.Walk a b) (shortest : p.length=G.dist a b)
    (i j : Nat) (gap : i+2 ≤ j) (inside : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro chord
  let shortcut := (p.take i).append (Walk.cons chord (p.drop j))
  have bound := G.dist_le shortcut
  have left : i ≤ p.length := by omega
  simp only [shortcut,Walk.length_append,Walk.length_cons,Walk.take_length,
    Walk.drop_length,Nat.min_eq_left left] at bound
  omega

theorem exists_short_path {V : Type u} (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (connected : G.Connected) (a b : V) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length ≤ 3 := by
  classical
  obtain ⟨p,path,shortest⟩ := (connected a b).exists_path_of_dist
  refine ⟨p,path,?_⟩
  by_contra long
  have four : 4 ≤ p.length := by omega
  let vertex := fun i : Fin 3 => p.getVert (2*i.val)
  have injective : Function.Injective vertex := by
    intro i j equal
    have indices := path.getVert_injOn (show 2*i.val ≤ p.length by omega)
      (show 2*j.val ≤ p.length by omega) equal
    apply Fin.ext
    omega
  have independent : G.IsIndepSet (Set.range vertex) := by
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ different adjacent
    have ne : i ≠ j := fun h => different (congrArg vertex h)
    by_cases ordered : i.val < j.val
    · exact shortest_no_long_chord G p shortest (2*i.val) (2*j.val) (by omega) (by omega) adjacent
    · have reverse : j.val < i.val := by
        have notEq : i.val ≠ j.val := fun h => ne (Fin.ext h)
        omega
      exact shortest_no_long_chord G p shortest (2*j.val) (2*i.val) (by omega) (by omega) adjacent.symm
  have bound := independenceTwo (Set.range vertex) independent
  rw [Set.ncard_range_of_injective injective,Nat.card_eq_fintype_card,Fintype.card_fin] at bound
  omega

theorem independence_induce {V : Type u} (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2) (U : Set V) :
    ∀ S : Set U, (G.induce U).IsIndepSet S → S.ncard ≤ 2 := by
  intro S independent
  have original : G.IsIndepSet (Subtype.val '' S) := by
    rintro x ⟨x',hx,rfl⟩ y ⟨y',hy,rfl⟩ different adjacent
    exact independent hx hy (fun h => different (congrArg Subtype.val h)) adjacent
  have bound := independenceTwo (Subtype.val '' S) original
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at bound

#check exists_short_path
#print axioms exists_short_path
#check independence_induce
#print axioms independence_induce

end Erdos556External.ShortAlphaTwoPaths
