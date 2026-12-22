module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. A balanced data view serves repeated
kernel-reduced lookups. Its stored offsets are checked against the flat list. -/
namespace Erdos556External.FiniteLookupTree

set_option autoImplicit false
universe u v

inductive Tree (α : Type u) where
  | empty
  | leaf (value : α)
  | fork (leftSize : Nat) (left right : Tree α)

def Tree.entries {α : Type u} : Tree α → List α
  | .empty => []
  | .leaf value => [value]
  | .fork _ left right => left.entries ++ right.entries

def Tree.valid {α : Type u} : Tree α → Bool
  | .empty | .leaf _ => true
  | .fork leftSize left right =>
    (leftSize == left.entries.length) && left.valid && right.valid

def Tree.lookup {α : Type u} : Tree α → Nat → Option α
  | .empty, _ => none
  | .leaf value, i => if i=0 then some value else none
  | .fork leftSize left right, i =>
    if i<leftSize then left.lookup i else right.lookup (i-leftSize)

theorem Tree.lookup_eq {α : Type u} (tree : Tree α) (good : tree.valid = true) :
    ∀ i, tree.lookup i = tree.entries[i]? := by
  induction tree with
  | empty => intro i; simp [Tree.lookup,Tree.entries]
  | leaf value =>
    intro i
    cases i <;> simp [Tree.lookup,Tree.entries]
  | fork leftSize left right leftIH rightIH =>
    intro i
    simp only [Tree.valid,Bool.and_eq_true,beq_iff_eq] at good
    rw [good.1.1]
    by_cases earlier : i < left.entries.length
    · rw [Tree.lookup,if_pos earlier,leftIH good.1.2,Tree.entries,
        List.getElem?_append_left earlier]
    · have after : left.entries.length ≤ i := Nat.le_of_not_gt earlier
      rw [Tree.lookup,if_neg earlier,rightIH good.2,Tree.entries,
        List.getElem?_append_right after]

def Tree.map {α : Type u} {β : Type v} (f : α → β) : Tree α → Tree β
  | .empty => .empty
  | .leaf value => .leaf (f value)
  | .fork leftSize left right => .fork leftSize (left.map f) (right.map f)

@[simp] theorem Tree.map_entries {α : Type u} {β : Type v} (f : α → β) (tree : Tree α) :
    (tree.map f).entries = tree.entries.map f := by
  induction tree <;> simp_all [Tree.map,Tree.entries]

theorem Tree.map_valid {α : Type u} {β : Type v} (f : α → β) (tree : Tree α)
    (good : tree.valid = true) : (tree.map f).valid = true := by
  induction tree <;> simp_all [Tree.map,Tree.valid,Bool.and_eq_true,beq_iff_eq]

def Tree.pairMap {α : Type u} {β : Type v} (f g : α → β) : Tree α → Tree β
  | .empty => .empty
  | .leaf value => .fork 1 (.leaf (f value)) (.leaf (g value))
  | .fork leftSize left right => .fork (2*leftSize) (left.pairMap f g) (right.pairMap f g)

@[simp] theorem Tree.pairMap_entries {α : Type u} {β : Type v} (f g : α → β) (tree : Tree α) :
    (tree.pairMap f g).entries = tree.entries.flatMap (fun x => [f x,g x]) := by
  induction tree <;> simp_all [Tree.pairMap,Tree.entries]

private theorem two_entries {α : Type u} {β : Type v} (f g : α → β) (xs : List α) :
    (xs.flatMap (fun x => [f x,g x])).length = 2*xs.length := by
  induction xs <;> simp_all
  omega

theorem Tree.pairMap_valid {α : Type u} {β : Type v} (f g : α → β) (tree : Tree α)
    (good : tree.valid = true) : (tree.pairMap f g).valid = true := by
  induction tree with
  | empty => rfl
  | leaf value => rfl
  | fork leftSize left right leftIH rightIH =>
    simp only [Tree.valid,Bool.and_eq_true,beq_iff_eq] at good
    simp only [Tree.pairMap,Tree.valid,Bool.and_eq_true,beq_iff_eq,
      Tree.pairMap_entries,two_entries]
    exact ⟨⟨congrArg (2*·) good.1.1,leftIH good.1.2⟩,rightIH good.2⟩

end Erdos556External.FiniteLookupTree
