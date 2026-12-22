module
import Lean

namespace Erdos556Splices

inductive Chain {V : Type u} (edge : V → V → Prop) : List V → Prop where
  | nil : Chain edge []
  | single (x : V) : Chain edge [x]
  | cons {x y : V} {tail : List V} :
      edge x y → Chain edge (y :: tail) → Chain edge (x :: y :: tail)

def Simple {V : Type u} (edge : V → V → Prop) (vertices : List V) : Prop :=
  vertices.Nodup ∧ Chain edge vertices

def Disjoint {V : Type u} (left right : List V) : Prop :=
  ∀ x ∈ left, ∀ y ∈ right, x ≠ y

def SimpleCycle {V : Type u} (edge : V → V → Prop) (length : Nat) : Prop :=
  ∃ (vertices : List V) (first last : V),
    Simple edge vertices ∧ vertices.length = length ∧ 3 ≤ length ∧
    vertices.head? = some first ∧ vertices.getLast? = some last ∧ edge last first

theorem joinChain {V : Type u} {edge : V → V → Prop}
    {left right : List V} {a b : V}
    (leftOk : Chain edge left) (rightOk : Chain edge right)
    (last : left.getLast? = some a) (first : right.head? = some b)
    (join : edge a b) : Chain edge (left ++ right) := by
  induction leftOk with
  | nil => simp at last
  | single x =>
    have xeq : x = a := by simpa using last
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp first
    exact Chain.cons (by simpa [xeq] using join) rightOk
  | @cons x y tail xy _ ih =>
    have lastTail : (y :: tail).getLast? = some a := by simpa using last
    exact Chain.cons xy (ih lastTail)

theorem joinSimple {V : Type u} {edge : V → V → Prop}
    {left right : List V} {a b : V}
    (leftOk : Simple edge left) (rightOk : Simple edge right)
    (last : left.getLast? = some a) (first : right.head? = some b)
    (join : edge a b) (disjoint : Disjoint left right) :
    Simple edge (left ++ right) := by
  exact ⟨List.nodup_append.mpr ⟨leftOk.1, rightOk.1, disjoint⟩,
    joinChain leftOk.2 rightOk.2 last first join⟩

/-- Replace the interior of one segment. Both attachments, simplicity,
    the original endpoints and the exact length gain are certified. -/
theorem splice {V : Type u} {edge : V → V → Prop}
    (pre removed suffix detour : List V) (start finish a x y b : V) (gain : Nat)
    (originalDistinct : (pre ++ removed ++ suffix).Nodup)
    (prefixOk : Simple edge pre) (suffixOk : Simple edge suffix)
    (detourOk : Simple edge detour)
    (startEq : pre.head? = some start) (finishEq : suffix.getLast? = some finish)
    (prefixEnd : pre.getLast? = some a) (suffixStart : suffix.head? = some b)
    (detourStart : detour.head? = some x) (detourEnd : detour.getLast? = some y)
    (attachIn : edge a x) (attachOut : edge y b)
    (leftFresh : Disjoint pre detour) (rightFresh : Disjoint detour suffix)
    (size : detour.length = removed.length + gain) :
    let joined := pre ++ detour ++ suffix
    Simple edge joined ∧ joined.head? = some start ∧ joined.getLast? = some finish ∧
      joined.length - 1 = (pre ++ removed ++ suffix).length - 1 + gain := by
  have h1 := joinSimple prefixOk detourOk prefixEnd detourStart attachIn leftFresh
  have last1 : (pre ++ detour).getLast? = some y := by
    simp [List.getLast?_append, detourEnd]
  have h2 : Disjoint (pre ++ detour) suffix := by
    intro v hv w hw
    rcases List.mem_append.mp hv with hp | hd
    · exact (List.nodup_append.mp originalDistinct).2.2 v
        (List.mem_append.mpr (Or.inl hp)) w hw
    · exact rightFresh v hd w hw
  refine ⟨joinSimple h1 suffixOk last1 suffixStart attachOut h2, ?_, ?_, ?_⟩
  · simp [List.head?_append, startEq]
  · simp [List.getLast?_append, finishEq]
  · have nonempty : 1 ≤ pre.length := by
      obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp startEq
      simp
    simp only [List.length_append, size]
    omega

/-- Two disjoint paths and two actual edges close a simple cycle. -/
theorem closeTwo {V : Type u} {edge : V → V → Prop}
    (left right : List V) (a b c d : V)
    (leftOk : Simple edge left) (rightOk : Simple edge right)
    (leftStart : left.head? = some a) (leftEnd : left.getLast? = some b)
    (rightStart : right.head? = some c) (rightEnd : right.getLast? = some d)
    (one : edge b c) (two : edge d a)
    (disjoint : Disjoint left right) (atLeastThree : 3 ≤ left.length + right.length) :
    SimpleCycle edge (left.length + right.length) := by
  refine ⟨left ++ right, a, d, joinSimple leftOk rightOk leftEnd rightStart one disjoint,
    List.length_append, atLeastThree, ?_, ?_, two⟩
  · simp [List.head?_append, leftStart]
  · simp [List.getLast?_append, rightEnd]

/-- Both possible increments stay below the allowed upper endpoint at the
    first step that reaches a window with at least two permitted lengths. -/
theorem firstEntry (length lo hi increment : Nat)
    (below : length < lo) (room : lo + 1 ≤ hi)
    (step : increment = 1 ∨ increment = 2) (arrived : lo ≤ length + increment) :
    lo ≤ length + increment ∧ length + increment ≤ hi := by omega

theorem earLengths (clique outside : Nat) (size : 3 ≤ clique ∧ clique ≤ 5)
    (low : 12-clique ≤ outside) (high : outside ≤ 10) :
    ∃ inside, 1 ≤ inside ∧ inside ≤ clique-1 ∧ outside+inside+2 = 13 := by
  exact ⟨11-outside, by omega, by omega, by omega⟩

theorem trianglePentagonRemoval (degree order residualDegree residualOrder : Nat)
    (removed : Nat)
    (hdegree : residualDegree + (removed + 1) / 2 ≥ degree)
    (horder : residualOrder + removed = order) :
    4 * degree + residualOrder ≤
      4 * residualDegree + (4 * ((removed + 1)/2) - removed) + order := by omega

/-- Under inextensibility there is an unoccupied anti-diagonal between paths.
    `forbiddenPair` is the splice at distance one less in the detour. -/
theorem missingDiagonal (q : Nat) (attached : Nat → Nat → Prop)
    (forbiddenPair : ∀ s i j, 0 < i → i + j = s + 1 →
      attached 0 s → ¬ attached i j) :
    ∃ s, s ≤ q+1 ∧ ¬ (∃ i j, j ≤ q ∧ i+j=s ∧ attached i j) := by
  by_cases occupied : ∀ s ≤ q+1, ∃ i j, j ≤ q ∧ i+j=s ∧ attached i j
  · have column : ∀ s ≤ q, attached 0 s := by
      intro s
      induction s with
      | zero =>
        intro hs
        obtain ⟨i,j,hj,sum,edge⟩ := occupied 0 (by omega)
        have hi : i = 0 := by omega
        have hj' : j = 0 := by omega
        simpa [hi, hj'] using edge
      | succ s ih =>
        intro hs
        obtain ⟨i,j,hj,sum,edge⟩ := occupied (s+1) (by omega)
        by_cases hi : i = 0
        · have ej : j = s+1 := by omega
          simpa [hi, ej] using edge
        · exact False.elim (forbiddenPair s i j (by omega) sum (ih (by omega)) edge)
    obtain ⟨i,j,hj,sum,edge⟩ := occupied (q+1) (by omega)
    exact False.elim (forbiddenPair q i j (by omega) sum (column q (by omega)) edge)
  · apply Classical.byContradiction
    intro noneMissing
    apply occupied
    intro s hs
    apply Classical.byContradiction
    intro h
    exact noneMissing ⟨s, hs, h⟩

#print axioms joinChain
#print axioms joinSimple
#print axioms splice
#print axioms closeTwo
#print axioms firstEntry
#print axioms earLengths
#print axioms trianglePentagonRemoval
#print axioms missingDiagonal

end Erdos556Splices
