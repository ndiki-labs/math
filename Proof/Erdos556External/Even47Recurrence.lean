module
import all Erdos556External.Even47Numerics
import Init.Data.Array.Lemmas

/-! Christian Hissibini, private. The executable recurrence and its
mathematical invariant. The finite replay need only prove the terminal
inequality, since all earlier inequalities follow from how the array is
built. -/
namespace Erdos556External.Even47Recurrence

open Even47Numerics
set_option autoImplicit false

private def entry (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 0

private def firstSide (s : Nat) : Nat := max 26 (quarterCeil s+7)

private def cutValues (a : Array Nat) (s : Nat) : List Nat :=
  let lo := firstSide s
  let hi := (s+25)/2
  ((List.range (hi+1-lo)).map fun j=>
    let i := lo+j
    entry a i+entry a (s+25-i))

private def row (k : Nat) (a : Array Nat) (s : Nat) : Nat :=
  let previous := entry a (s-1)
  if s≤base k then max previous (smallCap k s)
  else max (previous+quarterCeil s+5)
      (max (triangleCap k s) ((cutValues a s).foldl max 0))

private def table (k : Nat) : Nat → Array Nat
  | 0 => #[]
  | n+1 =>
    let a := table k n
    a.push (row k a n)

def cap (k s : Nat) : Nat := entry (table k (s+1)) s

private theorem size {k n : Nat} : (table k n).size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [table,Array.size_push,ih]

private theorem stored {k s n : Nat} (earlier : s<n) : entry (table k n) s=cap k s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases atEnd : s=n
    · subst s
      rfl
    calc
      entry (table k (n+1)) s = entry (table k n) s := by
        have inside : s<(table k n).size := by rw [size];omega
        simp only [table,entry]
        rw [Array.getElem?_push_lt inside,Array.getElem?_eq_getElem inside]
      _ = _ := ih (by omega)

private theorem at_row (k s : Nat) : cap k s=row k (table k s) s := by
  unfold cap entry
  simp only [table,Array.getElem?_push,size,if_true,Option.getD_some]

private theorem each_le_maximum (values : List Nat) (initial : Nat) :
    initial≤values.foldl max initial ∧ ∀ x∈values,x≤values.foldl max initial := by
  induction values generalizing initial with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons]
    have bound := ih (max initial a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) bound.1,?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_trans (Nat.le_max_right _ _) bound.1
    exact bound.2 x tail

private theorem monotone_step (k s : Nat) : cap k s≤cap k (s+1) := by
  have previous := stored (k := k) (s := s) (n := s+1) (by omega)
  rw [at_row k (s+1),row,show s+1-1=s by omega,previous]
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (by omega : cap k s≤cap k s+quarterCeil (s+1)+5) (Nat.le_max_left _ _)

private theorem increasing (k s t : Nat) (ordered : s≤t) : cap k s≤cap k t := by
  induction t with
  | zero =>
    have equal : s=0 := by omega
    rw [equal]
    exact Nat.le_refl _
  | succ t ih =>
    by_cases same : s=t+1
    · subst s
      exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (monotone_step k t)

/-- The only computational premise supplied to the graph proof.
Every ordinary inequality in this profile follows from the executable recurrence. -/
theorem profile {k : Nat} (terminal : 3*cap k (order k)<pairs (order k)) :
    Nonempty (Profile k) := by
  refine ⟨⟨cap k,?_,fun s t ordered _=>increasing k s t ordered,?_,?_,?_,terminal⟩⟩
  · intro s small
    rw [at_row k s,row,if_pos small]
    exact Nat.le_max_right _ _
  · intro s above _
    have positive : 0<s := by omega
    have previous := stored (k := k) (s := s-1) (n := s) (by omega)
    rw [at_row k s,row,if_neg (by omega : ¬s≤base k),previous]
    exact Nat.le_max_left _ _
  · intro s above _
    rw [at_row k s,row,if_neg (by omega : ¬s≤base k)]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · intro s i above _ lower upper
    have left : i<s := by unfold base at above;omega
    have right : s+25-i<s := by
      have enough := Nat.le_trans (Nat.le_max_left 26 (quarterCeil s+7)) lower
      omega
    have p := stored (k := k) (s := i) left
    have q := stored (k := k) (s := s+25-i) right
    have member : cap k i+cap k (s+25-i)∈cutValues (table k s) s := by
      unfold cutValues
      apply List.mem_map.mpr
      have lo : firstSide s≤i := lower
      refine ⟨i-firstSide s,List.mem_range.mpr (by omega),?_⟩
      rw [show firstSide s+(i-firstSide s)=i by omega]
      dsimp only
      rw [p,q]
    have maximum := (each_le_maximum (cutValues (table k s) s) 0).2 _ member
    rw [at_row k s,row,if_neg (by omega : ¬s≤base k)]
    exact Nat.le_trans maximum (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

#print axioms profile

end Erdos556External.Even47Recurrence
