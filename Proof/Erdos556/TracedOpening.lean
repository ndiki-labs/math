module
import all Erdos556.SevenPivotOrder

/-! Private #556, Christian Hissibini.
Source r85, odd return / threshold 798: retain the provenance of every
transition after the pivot move. Only the two links to the cut ends and the
old-neighbour bypass are new. Reversals of retained old steps stay explicit.
-/
namespace Erdos556.TracedOpening

open Erdos556Splices OddWindows

def Pair (a b x y : V) : Prop := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

theorem pair_symm {a b x y : V} (h : Pair a b x y) : Pair a b y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

def Trace (old : V → V → Prop) (a b z before after x y : V) : Prop :=
  (old x y ∨ old y x) ∨ Pair a z x y ∨ Pair z b x y ∨ Pair before after x y

theorem trace_symm {old : V → V → Prop} {a b z before after x y : V}
    (h : Trace old a b z before after x y) : Trace old a b z before after y x := by
  rcases h with old | first | second | bypass
  · exact Or.inl old.symm
  · exact Or.inr (Or.inl (pair_symm first))
  · exact Or.inr (Or.inr (Or.inl (pair_symm second)))
  · exact Or.inr (Or.inr (Or.inr (pair_symm bypass)))

/-- Cut the actual cycle before v after rotating to u. The returned path
records precisely which of its transitions are retained (possibly reversed)
and which are the three replacement pairs. a and b are the actual cut ends.
-/
theorem openCycleTraced {V : Type u} {old : V → V → Prop}
    (vertices : List V) (first last u v z before after : V)
    (simple : Simple old vertices) (start : vertices.head?=some first)
    (finish : vertices.getLast?=some last) (closed : old last first)
    (memberU : u ∈ vertices) (memberV : v ∈ vertices) (different : u ≠ v)
    (memberZ : z ∈ vertices) (notU : z ≠ u) (notV : z ≠ v)
    (notBeforeU : ∀ x, old x u → z ≠ x) (notBeforeV : ∀ x, old x v → z ≠ x)
    (neighbours : ∀ x y, old x z → old z y → x=before ∧ y=after) :
    ∃ a b opened,
      old a v ∧ old b u ∧ z ≠ a ∧ z ≠ b ∧ a ≠ b ∧
      Simple (Trace old a b z before after) opened ∧
      opened.head?=some u ∧ opened.getLast?=some v ∧ opened.Perm vertices := by
  obtain ⟨rotated, last', good, first', end', closed', perm⟩ :=
    CyclicOpening.rotateAt vertices first last u simple start finish closed memberU
  obtain ⟨left, right, a, b, eq, leftOk, rightOk, leftStart, leftEnd,
    rightStart, rightEnd⟩ := CyclicOpening.cutAt rotated u v good first' different
      (perm.mem_iff.mpr memberV)
  have distinct : (left++right).Nodup := by simpa [← eq] using good.1
  have incomingV : old a v := CyclicOpening.chain_boundary left right a v
    (by simpa [← eq] using good.2) leftEnd rightStart
  have endB : rotated.getLast?=some b := by
    rw [eq, List.getLast?_append, rightEnd]
    rfl
  have bEq : b=last' := Option.some.inj (endB.symm.trans end')
  have incomingU : old b u := by simpa [bEq] using closed'
  have notA := notBeforeV a incomingV
  have notB := notBeforeU b incomingU
  have ab : a ≠ b := by
    exact (List.nodup_append.mp distinct).2.2 a (List.mem_of_getLast? leftEnd)
      b (List.mem_of_getLast? rightEnd)
  have zIn : z ∈ left++right := by simpa [← eq] using perm.mem_iff.mpr memberZ
  let edge := Trace old a b z before after
  have preserve : ∀ {x y}, old x y → edge x y := fun h => Or.inl (Or.inl h)
  have bypass : ∀ x y, old x z → old z y → x ≠ y → edge x y := by
    intro x y into out _
    obtain ⟨rfl, rfl⟩ := neighbours x y into out
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨opened, simple', start', finish', perm'⟩ :=
    CyclicOpening.openTwoPathsAtPivot (fun h => trace_symm h) preserve
      left right u v a b z distinct leftOk rightOk leftStart leftEnd rightStart rightEnd
      zIn notU notV notA notB
      (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))) bypass
  exact ⟨a, b, opened, incomingV, incomingU, notA, notB, ab,
    simple', start', finish', perm'.trans (by simpa [eq] using perm)⟩

/-- Unordered consecutive pairs cannot repeat on a simple indexed path.
This is the precise uniqueness needed for reservations on USED transitions;
it requires no injective reservation on the whole pivot catalogue.
-/
theorem path_pair_unique {V : Type u} {edge : V → V → Prop} {g : Nat}
    (order : Path edge g) (i j : Fin (g-1))
    (same : Pair (order.vertex ⟨i.val, by omega⟩)
      (order.vertex ⟨i.val+1, by omega⟩)
      (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩)) : i=j := by
  rcases same with ⟨first, _⟩ | ⟨first, last⟩
  · apply Fin.ext
    have equal := congrArg (fun x : Fin g => x.val) (order.injective first.symm)
    exact equal
  · have h := congrArg Fin.val (order.injective first)
    have h' := congrArg Fin.val (order.injective last)
    dsimp at h h'
    omega

end Erdos556.TracedOpening
