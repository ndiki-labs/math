module
import all Erdos556External.C6ShortCyclePaths
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini. The complementary paths for the fan blocks
reduce to five small samples. Search is confined to the at most three
interior vertices of these paths. The kernel checks the returned lists
and their transport through a map injective on the active labels. -/
namespace Erdos556External.C6FanTemplates

open Erdos556.OddWindows Erdos556.IndexedPaths Erdos556Splices
set_option autoImplicit false
universe u

/-- Sample numbers 0 and 1 are triangle cores with leaves in both fans.
Numbers 2, 3 and 4 are the four-vertex clique with zero, one or two leaves. -/
abbrev Shape := Fin 5

def coreSize (shape : Shape) : Nat := if shape.val < 2 then 3 else 4

def total (shape : Shape) : Nat :=
  if shape.val = 0 then 5 else if shape.val = 1 then 6 else shape.val + 2

def active (shape : Shape) (v : Fin 6) : Prop := v.val < total shape

def other (shape : Shape) (leaf : Fin 6) : Fin 6 :=
  if (shape.val = 0 ∧ leaf.val = 4) ∨ (shape.val = 1 ∧ leaf.val = 5) then 2 else 1

private def attached (shape : Shape) (anchor leaf : Fin 6) : Prop :=
  coreSize shape ≤ leaf.val ∧ (anchor = 0 ∨ anchor = other shape leaf)

def adj (shape : Shape) (v w : Fin 6) : Prop :=
  v ≠ w ∧ active shape v ∧ active shape w ∧
    ((v.val < coreSize shape ∧ w.val < coreSize shape) ∨
      attached shape v w ∨ attached shape w v)

instance (shape : Shape) (v : Fin 6) : Decidable (active shape v) := by
  unfold active
  infer_instance

instance (shape : Shape) : DecidableRel (adj shape) := by
  intro v w
  unfold adj attached
  infer_instance

private def pair (v w x y : Fin 6) : Prop :=
  (v = x ∧ w = y) ∨ (v = y ∧ w = x)

/-- The exceptional requests for four-edge paths. Shorter paths have
no exception. The bare K₄ uses the separate square absorption lemma. -/
def exceptional (shape : Shape) (length : Fin 3) (v w : Fin 6) : Prop :=
  length.val = 2 ∧
    (shape.val = 2 ∨ (shape.val < 2 ∧ (pair v w 0 1 ∨ pair v w 0 2)) ∨
      (2 < shape.val ∧ pair v w 0 1))

instance (shape : Shape) (length : Fin 3) (v w : Fin 6) : Decidable (exceptional shape length v w) := by
  unfold exceptional pair
  infer_instance

private def walkOk (shape : Shape) (xs : List (Fin 6)) : Bool :=
  (xs.zip xs.tail).all (fun edge => decide (adj shape edge.1 edge.2))

private theorem walk_sound (shape : Shape) (xs : List (Fin 6)) (ok : walkOk shape xs = true) :
    Chain (adj shape) xs := by
  induction xs with
  | nil => exact .nil
  | cons v rest ih =>
    cases rest with
    | nil => exact .single v
    | cons w tail =>
      have both : (decide (adj shape v w) && walkOk shape (w :: tail)) = true := ok
      obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp both
      exact .cons (of_decide_eq_true first) (ih remaining)

private def interiors (length : Fin 3) : List (List (Fin 6)) :=
  let vertices := List.finRange 6
  if length.val = 0 then vertices.map (fun v => [v])
  else if length.val = 1 then vertices.flatMap (fun v => vertices.map (fun w => [v,w]))
  else vertices.flatMap (fun v => vertices.flatMap (fun w => vertices.map (fun x => [v,w,x])))

private def route (shape : Shape) (length : Fin 3) (v w : Fin 6) : List (Fin 6) :=
  let candidates := (interiors length).map (fun tail => v :: (tail ++ [w]))
  let winner := candidates.find? (fun xs => decide xs.Nodup && walkOk shape xs)
  winner.getD []

private theorem checked :
    ∀ (shape : Shape) (length : Fin 3) (v w : Fin 6),
      active shape v → active shape w → v ≠ w → ¬ exceptional shape length v w →
      (route shape length v w).Nodup ∧ walkOk shape (route shape length v w) = true ∧
      (route shape length v w).length = length.val+3 ∧
      (route shape length v w).head? = some v ∧ (route shape length v w).getLast? = some w ∧
      (∀ u : Fin 6, u ∈ route shape length v w → active shape u) := by
  decide

/-- Transport the exact selected path to the actual sampled vertices. -/
theorem paths {V : Type u} (B : SimpleGraph V) (shape : Shape) (f : Fin 6 → V)
    (oneToOne : ∀ {v w}, active shape v → active shape w → f v = f w → v = w)
    (edges : ∀ {v w}, adj shape v w → B.Adj (f v) (f w))
    (length : Fin 3) (v w : Fin 6) (hv : active shape v) (hw : active shape w)
    (different : v ≠ w) (usual : ¬ exceptional shape length v w) :
    ∃ p : Path B.Adj (length.val+3),
      p.vertex ⟨0, by omega⟩ = f v ∧
      p.vertex ⟨length.val+3-1, by omega⟩ = f w ∧
      ∀ i, ∃ j : Fin 6, active shape j ∧ p.vertex i = f j := by
  obtain ⟨distinct, ok, size, first, last, valid⟩ := checked shape length v w hv hw different usual
  let xs := route shape length v w
  let simple : Simple (adj shape) xs := ⟨distinct, walk_sound shape xs ok⟩
  let base := ofList xs simple size
  have present (i : Fin (length.val+3)) : active shape (base.vertex i) :=
    valid _ (List.getElem_mem _)
  let p : Path B.Adj (length.val+3) :=
    { vertex := f ∘ base.vertex
      injective := fun i j equal => base.injective (oneToOne (present i) (present j) equal)
      step := fun i => edges (base.step i) }
  refine ⟨p, ?_, ?_, fun i => ⟨base.vertex i, present i, rfl⟩⟩
  · exact congrArg f (ofList_first xs simple size (by omega) v first)
  · exact congrArg f (ofList_last xs simple size (by omega) w last)

#check paths
#print axioms paths

end Erdos556External.C6FanTemplates
