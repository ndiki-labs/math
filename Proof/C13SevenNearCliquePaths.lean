module
import all C13LongChordHole
import Mathlib.Data.Fintype.Basic

/-! Christian Hissibini, private. For each pair of prescribed
endpoints, five rotations of the interior suffice in a seven-vertex
clique with at most one missing edge. -/
namespace Erdos556External.C13SevenNearCliquePaths

open RamseyC9
open C13LongChordHole (isEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def labels (a b : Fin 7) (r : Fin 5) (n : Fin 2) : List (Fin 7) :=
  let middle := (List.finRange 7).filter (fun x=>x != a && x != b)
  a::(((middle.drop r.val++middle.take r.val).take (4+n.val))++[b])

private def schedule (a b : Fin 7) (r : Fin 5) (n : Fin 2) (i : Fin (5+n.val+1)) : Fin 7 :=
  (labels a b r n)[i.val]?.getD 0

private def good (a b h j : Fin 7) (r : Fin 5) (n : Fin 2) : Prop :=
  Function.Injective (schedule a b r n) ∧
    schedule a b r n 0=a ∧ schedule a b r n (Fin.last (5+n.val))=b ∧
    ∀ i : Fin (5+n.val),¬isEdge h j (schedule a b r n i.castSucc) (schedule a b r n i.succ)

private instance (a b h j : Fin 7) (r : Fin 5) (n : Fin 2) : Decidable (good a b h j r n) := by
  unfold good
  infer_instance

private theorem covered : ∀ (n : Fin 2) (a b h j : Fin 7),a≠b→∃ r : Fin 5,good a b h j r n := by
  decide +kernel

theorem linked {N : Nat} (G : Graph N) (f : Fin 7↪Fin N)
    (a b h j : Fin 7) (different : a≠b)
    (clique : ∀ u v,u≠v→¬isEdge h j u v→G.Adj (f u) (f v)) (n : Fin 2) :
    ∃ p : G.SimplePath (5+n.val) (f a) (f b),∀ i,p.vertex i∈Set.range f := by
  obtain ⟨r,inj,first,last,straight⟩ := covered n a b h j different
  let w := schedule a b r n
  refine ⟨⟨f ∘ w,f.injective.comp inj,congrArg f first,congrArg f last,?_⟩,?_⟩
  · intro i
    apply clique _ _ _ (straight i)
    intro eq
    have same := congrArg Fin.val (inj eq)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) same
  exact fun i=>⟨w i,rfl⟩

#print axioms linked
end Erdos556External.C13SevenNearCliquePaths
