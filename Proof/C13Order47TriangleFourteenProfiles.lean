module
import all C13Order47TriangleFourteenChordDebits
import all C13Order46TriangleFourteenAnchors
import all C13Order45TuranReturn

/-! Joint budgets for the actual active positions and the marked returns.
Each branch fixes one contact position and each leaf checks the resulting bounds. -/
namespace Erdos556External.C13Order47TriangleFourteenProfiles

open C13Order45MarkedSlotFee (lengthsAt)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Budget where
  q : Nat
  fixed : Nat
  anyMark : Nat
  reached : Nat

def budget : Fin 9 → Budget
  | 0 => ⟨1,44,5,5⟩
  | 1 => ⟨1,45,3,3⟩
  | 2 => ⟨1,46,5,2⟩
  | 3 => ⟨2,40,6,4⟩
  | 4 => ⟨4,33,6,2⟩
  | 5 => ⟨5,29,6,2⟩
  | 6 => ⟨6,28,6,2⟩
  | 7 => ⟨7,28,6,2⟩
  | _ => ⟨8,25,6,3⟩

def address (c : Nat) : Option (Nat × Nat) := if c=64 then none else some (c/8,14-c%8)

def chordBudget (c : Nat) : Nat :=
  if c=64 then 0
  else if C13Order47TriangleFourteenChordDebits.relevant c then C13Order47TriangleFourteenChordDebits.cap c
  else min (C13SmallCliqueTightChords.cap 0 3) (C13Order45MaxChord.candidates 9 14 c).length

def anchorBudget (c : Nat) : Nat := C13Order46TriangleFourteenAnchors.cap c

def denied (c q : Nat) (i j : Fin 15) : Bool :=
  (lengthsAt (address c) i.val j.val).any (fun d=>decide (9≤q+d ∧ q+d<14))

def allows (c : Nat) (low : Finset (Fin 15)) (q : Nat) : Finset (Fin 15) :=
  Finset.univ.filter (fun i=>∀ j∈low,denied c 1 i j=false ∧ denied c (q+1) i j=false)

def price (c : Nat) (low : Finset (Fin 15)) (i : Fin 15) : Nat :=
  if ∃ j∈low,denied c 0 i j=true then 1 else 2

def bounds (c : Nat) (low high : Finset (Fin 15)) (b : Budget) : Prop :=
  17+chordBudget c+min (anchorBudget c) (∑ i∈high,price c low i) ≤ b.fixed ∧
  2+min 4 (allows c low 0).card ≤ b.anyMark ∧
  2+min 4 (allows c low b.q).card ≤ b.reached

private instance (c : Nat) (low high : Finset (Fin 15)) (b : Budget) :
    Decidable (bounds c low high b) := by unfold bounds;infer_instance

def exteriorBound (q m u : Nat) : Nat :=
  let l := 29-m
  let marked := min (4*m) (min (SimpleGraph.turanNumber m 3)
    ((q-1)*(m-u)/2+(if q=2 then u else u*(m-u))+(RamseyC9.edgePairs u).length))
  let cut := min (m*l) (max 100 (96+l))
  let paid := if q=2 then min cut (max 1 u*l) else if q=4 ∧ u=0 then min cut (m+2*l) else cut
  min 197 (marked+paid+SimpleGraph.turanNumber l 3)

def score (b : Budget) (m u : Nat) : Nat :=
  b.fixed+exteriorBound b.q m u+b.anyMark*(m-u)+b.reached*u+5*(29-m)

theorem strict (m : Fin 30) (i : Fin 9) :
    ∀ (u : Fin (m.val+1)),u.val≠1→score (budget i) m.val u.val<389 := by
  fin_cases i <;> fin_cases m <;>
    simp only [score,budget,exteriorBound,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem positive (i : Fin 9) : 1≤(budget i).q := by fin_cases i <;> decide

private inductive Tree
  | leaf (i : Fin 9)
  | fork (j : Fin 15) (hasContact noContact : Tree)

private def tree : Nat → Tree
  | 64 => (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.fork 6 (.leaf 3) (.fork 7 (.leaf 3) (.leaf 8)))))))))))
  | 0 => (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.leaf 7)))))))))
  | 1 => (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 7 (.leaf 0) (.fork 8 (.leaf 0) (.leaf 7)))))))))))
  | 2 => (.leaf 0)
  | 3 => (.leaf 0)
  | 4 => (.leaf 0)
  | 5 => (.fork 1 (.leaf 0) (.fork 7 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.leaf 3)))))))
  | 6 => (.fork 1 (.leaf 0) (.fork 8 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.leaf 3)))))
  | 7 => (.fork 1 (.fork 6 (.fork 7 (.fork 8 (.fork 9 (.leaf 2) (.fork 10 (.leaf 1) (.leaf 2))) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.fork 6 (.fork 7 (.fork 8 (.fork 9 (.leaf 2) (.fork 10 (.leaf 2) (.leaf 2))) (.leaf 2)) (.leaf 2)) (.leaf 2)))
  | 8 => (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.fork 13 (.leaf 0) (.fork 6 (.leaf 0) (.fork 7 (.leaf 0) (.leaf 7)))))))))))
  | 9 => (.fork 1 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 2 (.leaf 0) (.fork 6 (.leaf 0) (.fork 8 (.leaf 0) (.fork 12 (.leaf 0) (.fork 7 (.leaf 0) (.leaf 6)))))))))))))
  | 10 => (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 2 (.leaf 0) (.fork 7 (.leaf 0) (.fork 8 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 1 (.leaf 0) (.fork 6 (.leaf 0) (.fork 12 (.leaf 0) (.fork 13 (.leaf 0) (.leaf 5))))))))))))))
  | 11 => (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 1 (.leaf 0) (.fork 5 (.leaf 0) (.fork 6 (.leaf 0) (.fork 7 (.leaf 0) (.fork 8 (.leaf 0) (.fork 11 (.leaf 0) (.leaf 4))))))))))))
  | 12 => (.fork 2 (.leaf 1) (.fork 3 (.leaf 0) (.fork 9 (.leaf 0) (.fork 1 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 6 (.leaf 0) (.leaf 3))))))))
  | 13 => (.fork 2 (.leaf 0) (.fork 1 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.leaf 3)))))
  | 14 => (.fork 1 (.fork 8 (.fork 9 (.leaf 2) (.leaf 2)) (.leaf 2)) (.fork 2 (.leaf 2) (.leaf 2)))
  | 16 => (.leaf 0)
  | 17 => (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 6 (.leaf 0) (.fork 7 (.leaf 0) (.fork 12 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 8 (.leaf 0) (.fork 13 (.leaf 0) (.leaf 5))))))))))))))
  | 18 => (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 6 (.leaf 0) (.fork 8 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 7 (.leaf 0) (.fork 12 (.leaf 0) (.leaf 4)))))))))))))
  | 19 => (.fork 5 (.leaf 2) (.fork 3 (.leaf 2) (.fork 4 (.leaf 1) (.fork 7 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 6 (.leaf 0) (.leaf 3))))))))))
  | 20 => (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 9 (.leaf 0) (.fork 1 (.leaf 0) (.leaf 3)))))
  | 21 => (.leaf 2)
  | 24 => (.leaf 0)
  | 25 => (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 6 (.leaf 0) (.fork 7 (.leaf 0) (.fork 8 (.leaf 0) (.leaf 4))))))))))))
  | 26 => (.fork 9 (.leaf 2) (.fork 4 (.leaf 2) (.fork 5 (.leaf 1) (.fork 7 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.leaf 3))))))))))
  | 27 => (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 9 (.leaf 0) (.fork 10 (.leaf 0) (.fork 1 (.leaf 0) (.leaf 3))))))
  | 28 => (.fork 4 (.leaf 1) (.leaf 2))
  | 32 => (.leaf 0)
  | 33 => (.fork 5 (.leaf 1) (.fork 11 (.leaf 0) (.fork 12 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.leaf 3))))))))
  | 34 => (.fork 5 (.leaf 0) (.fork 10 (.leaf 0) (.fork 11 (.leaf 0) (.fork 1 (.leaf 0) (.leaf 3)))))
  | 35 => (.fork 5 (.leaf 1) (.leaf 2))
  | 40 => (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 7 (.leaf 0) (.leaf 3)))))))
  | 41 => (.fork 12 (.leaf 0) (.fork 1 (.leaf 0) (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.leaf 3)))))
  | 42 => (.leaf 2)
  | 48 => (.fork 2 (.leaf 0) (.fork 3 (.leaf 0) (.fork 4 (.leaf 0) (.fork 5 (.leaf 0) (.fork 6 (.leaf 0) (.leaf 3))))))
  | 49 => (.fork 1 (.fork 6 (.fork 7 (.leaf 2) (.leaf 2)) (.leaf 1)) (.fork 2 (.leaf 2) (.leaf 2)))
  | 56 => (.fork 1 (.fork 6 (.fork 7 (.fork 9 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.leaf 2))))
  | _ => .leaf 0

private def checks (c : Nat) (low high : Finset (Fin 15)) (p : Tree) : Bool :=
  match p with
  | .leaf i => decide (bounds c low high (budget i))
  | .fork j contact absent =>
      checks c (insert j low) high contact && checks c low (high.erase j) absent

termination_by structural p

private theorem checked (c : Fin 65) (fit : c.val=64 ∨ C13Order45MaxChord.skip c.val≤7) :
    checks c.val {0,14} Finset.univ (tree c.val)=true := by
  revert fit
  fin_cases c <;> decide +kernel

private theorem select (c : Nat) (A : Finset (Fin 15)) (p : Tree) (low high : Finset (Fin 15))
    (inside : low⊆A) (outside : A⊆high) (certified : checks c low high p=true) :
    ∃ i : Fin 9, ∃ l u : Finset (Fin 15), l⊆A ∧ A⊆u ∧ bounds c l u (budget i) := by
  induction p generalizing low high with
  | leaf i => exact ⟨i,low,high,inside,outside,of_decide_eq_true certified⟩
  | fork j contact absent yes no =>
    obtain ⟨checkYes,checkNo⟩ := Bool.and_eq_true_iff.mp certified
    by_cases present : j∈A
    · apply yes (insert j low) high ?_ outside checkYes
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact present
      exact inside hx
    exact no low (high.erase j) inside (fun x hx=>Finset.mem_erase.mpr
      ⟨fun eq=>present (eq ▸ hx),outside hx⟩) checkNo

theorem covers (c : Fin 65) (fit : c.val=64 ∨ C13Order45MaxChord.skip c.val≤7)
    (A : Finset (Fin 15)) (first : 0∈A) (last : 14∈A) :
    ∃ i : Fin 9, ∃ l u : Finset (Fin 15), l⊆A ∧ A⊆u ∧ bounds c.val l u (budget i) :=
  select c.val A (tree c.val) {0,14} Finset.univ
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact first
      exact (Finset.mem_singleton.mp hx).symm ▸ last)
    (Finset.subset_univ _) (checked c fit)

#print axioms strict
#print axioms covers
end Erdos556External.C13Order47TriangleFourteenProfiles
