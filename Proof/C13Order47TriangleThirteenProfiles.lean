module
import all C13Order46TriangleThirteenIncidence
import all C13Order45MarkedSlotFee
import all C13Order45MaxChord
import all C13Order45TuranReturn

/-! Joint budgets for the actual active positions and the marked returns.
Each branch fixes one contact position and each leaf checks the resulting bounds. -/
namespace Erdos556External.C13Order47TriangleThirteenProfiles

open C13Order45MarkedSlotFee (lengthsAt)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Budget where
  chorded : Bool
  q : Nat
  fixed : Nat
  anyMark : Nat
  reached : Nat

def budget : Fin 12 → Budget
  | 0 => ⟨false,2,27,5,5⟩
  | 1 => ⟨false,2,34,5,4⟩
  | 2 => ⟨true,1,44,4,4⟩
  | 3 => ⟨true,1,48,4,2⟩
  | 4 => ⟨true,2,44,5,4⟩
  | 5 => ⟨true,2,47,5,3⟩
  | 6 => ⟨true,2,48,5,2⟩
  | 7 => ⟨true,4,36,5,2⟩
  | 8 => ⟨true,5,33,5,3⟩
  | 9 => ⟨true,5,36,5,2⟩
  | 10 => ⟨true,6,33,5,2⟩
  | _ => ⟨true,7,33,5,2⟩

def address (c : Nat) : Option (Nat × Nat) := if c=64 then none else some (c/8,13-c%8)

def chordBudget (c : Nat) : Nat :=
  if c=64 then 0
  else min (C13SmallCliqueTightChords.cap 0 2) (C13Order45MaxChord.candidates 9 13 c).length

def denied (c q : Nat) (i j : Fin 14) : Bool :=
  (lengthsAt (address c) i.val j.val).any (fun d=>decide (9≤q+d ∧ q+d<13))

def allows (c : Nat) (low : Finset (Fin 14)) (q : Nat) : Finset (Fin 14) :=
  Finset.univ.filter (fun i=>∀ j∈low,denied c 1 i j=false ∧ denied c (q+1) i j=false)

def price (c : Nat) (low : Finset (Fin 14)) (i : Fin 14) : Nat :=
  if ∃ j∈low,denied c 0 i j=true then 1 else 2

def bounds (c : Nat) (low high : Finset (Fin 14)) (b : Budget) : Prop :=
  b.chorded=(c != 64) ∧
  16+chordBudget c+min 18 (∑ i∈high,price c low i) ≤ b.fixed ∧
  2+min 3 (allows c low 0).card ≤ b.anyMark ∧
  2+min 3 (allows c low b.q).card ≤ b.reached

private instance (c : Nat) (low high : Finset (Fin 14)) (b : Budget) :
    Decidable (bounds c low high b) := by unfold bounds;infer_instance

open C13SmallCliqueExteriorCaps (cap)

def allowance (k z : Nat) : Nat :=
  let y := k-z
  let s := 30-k
  let c₁ := cap (30-z)
  let c₂ := cap s
  min (c₁+s) (if y=0 then c₂+s else ((y-1)*c₁+c₂)/y+s)

def exteriorBound (b : Budget) (m u h z : Nat) : Nat :=
  let l := 30-m
  let r := l-h
  let s := 30-h
  let q := b.q
  let marked := min (4*m) (min (SimpleGraph.turanNumber m 3)
    ((q-1)*(m-u)/2+(if q=2 then u else u*(m-u))+(RamseyC9.edgePairs u).length))
  let lights := min (cap l) (min (SimpleGraph.turanNumber l 3) (SimpleGraph.turanNumber r 3+h*r))
  let cut := min (m*l) (max 104 (100+l))
  let paid := if q=2 then min cut (max 1 u*l) else if q=4 ∧ u=0 then min cut (m+2*l) else cut
  min 211 (min (marked+paid+lights) (if b.chorded then cap s+s else allowance h z))

def score (b : Budget) (m u h z : Nat) : Nat :=
  b.fixed+exteriorBound b m u h z+b.anyMark*(m-u)+b.reached*u+4*(30-m)+h+z

theorem strict (m : Fin 31) (i : Fin 12) :
    ∀ (u : Fin (m.val+1)) (h : Fin (31-m.val)) (z : Fin (h.val+1)),
      u.val≠1→score (budget i) m.val u.val h.val z.val<389 := by
  fin_cases i <;> fin_cases m <;>
    simp only [score,budget,exteriorBound,allowance,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem positive (i : Fin 12) : 1≤(budget i).q := by fin_cases i <;> decide

private inductive Tree
  | leaf (i : Fin 12)
  | fork (j : Fin 14) (hasContact noContact : Tree)

private def tree : Nat → Tree
  | 64 => (.fork 2 (.leaf 1) (.fork 5 (.leaf 1) (.fork 3 (.leaf 1) (.fork 4 (.leaf 1) (.fork 6 (.leaf 1) (.fork 7 (.leaf 1) (.leaf 0)))))))
  | 0 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.leaf 11)))
  | 1 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.fork 4 (.leaf 2) (.fork 9 (.leaf 2) (.leaf 11)))))
  | 2 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.fork 1 (.leaf 2) (.fork 4 (.leaf 2) (.leaf 8)))))
  | 3 => (.fork 1 (.leaf 2) (.leaf 9))
  | 4 => (.fork 1 (.leaf 2) (.fork 9 (.leaf 2) (.fork 10 (.leaf 2) (.fork 11 (.leaf 2) (.fork 2 (.leaf 2) (.leaf 7))))))
  | 5 => (.leaf 5)
  | 6 => (.leaf 6)
  | 7 => (.leaf 6)
  | 8 => (.fork 4 (.leaf 2) (.fork 9 (.leaf 2) (.fork 10 (.leaf 2) (.fork 11 (.leaf 2) (.leaf 11)))))
  | 9 => (.fork 4 (.leaf 2) (.fork 9 (.leaf 2) (.fork 3 (.leaf 2) (.fork 5 (.leaf 2) (.fork 8 (.leaf 2) (.fork 10 (.leaf 2) (.fork 2 (.leaf 2) (.leaf 10))))))))
  | 10 => (.fork 4 (.leaf 2) (.fork 3 (.leaf 2) (.fork 7 (.leaf 2) (.fork 2 (.leaf 2) (.fork 5 (.leaf 2) (.leaf 9))))))
  | 11 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.fork 4 (.leaf 2) (.fork 6 (.leaf 2) (.fork 9 (.leaf 2) (.fork 7 (.leaf 2) (.fork 8 (.leaf 2) (.leaf 7))))))))
  | 12 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.leaf 4)))
  | 13 => (.leaf 5)
  | 14 => (.leaf 6)
  | 16 => (.fork 10 (.leaf 2) (.fork 11 (.leaf 2) (.fork 4 (.leaf 2) (.fork 5 (.leaf 2) (.leaf 8)))))
  | 17 => (.fork 9 (.leaf 2) (.fork 6 (.leaf 2) (.fork 10 (.leaf 2) (.fork 3 (.leaf 2) (.fork 4 (.leaf 2) (.fork 5 (.leaf 2) (.leaf 9)))))))
  | 18 => (.fork 3 (.leaf 2) (.fork 4 (.leaf 2) (.fork 5 (.leaf 2) (.fork 8 (.leaf 2) (.fork 9 (.leaf 2) (.fork 10 (.leaf 2) (.fork 2 (.leaf 2) (.fork 11 (.leaf 2) (.fork 6 (.leaf 4) (.leaf 7))))))))))
  | 19 => (.fork 3 (.leaf 3) (.fork 4 (.leaf 3) (.fork 9 (.leaf 2) (.fork 2 (.leaf 2) (.leaf 4)))))
  | 20 => (.leaf 5)
  | 21 => (.leaf 3)
  | 24 => (.fork 11 (.leaf 2) (.leaf 9))
  | 25 => (.fork 4 (.leaf 2) (.fork 7 (.leaf 2) (.fork 9 (.leaf 2) (.fork 10 (.leaf 2) (.fork 11 (.leaf 2) (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.leaf 7))))))))
  | 26 => (.fork 4 (.leaf 3) (.fork 9 (.leaf 3) (.fork 10 (.leaf 2) (.fork 2 (.leaf 2) (.leaf 4)))))
  | 27 => (.leaf 6)
  | 28 => (.leaf 3)
  | 32 => (.fork 2 (.leaf 2) (.fork 3 (.leaf 2) (.fork 4 (.leaf 2) (.fork 12 (.leaf 2) (.fork 5 (.leaf 2) (.leaf 7))))))
  | 33 => (.fork 11 (.leaf 2) (.fork 2 (.leaf 2) (.leaf 4)))
  | 34 => (.leaf 5)
  | 35 => (.leaf 3)
  | 40 => (.leaf 5)
  | 41 => (.leaf 5)
  | 42 => (.leaf 3)
  | 48 => (.leaf 6)
  | 49 => (.leaf 6)
  | 56 => (.leaf 6)
  | _ => .leaf 0

private def checks (c : Nat) (low high : Finset (Fin 14)) (p : Tree) : Bool :=
  match p with
  | .leaf i => decide (bounds c low high (budget i))
  | .fork j contact absent =>
      checks c (insert j low) high contact && checks c low (high.erase j) absent

termination_by structural p

private theorem checked (c : Fin 65) (fit : c.val=64 ∨ C13Order45MaxChord.skip c.val≤7) :
    checks c.val {0,13} Finset.univ (tree c.val)=true := by
  revert fit
  fin_cases c <;> decide +kernel

private theorem select (c : Nat) (A : Finset (Fin 14)) (p : Tree) (low high : Finset (Fin 14))
    (inside : low⊆A) (outside : A⊆high) (certified : checks c low high p=true) :
    ∃ i : Fin 12, ∃ l u : Finset (Fin 14), l⊆A ∧ A⊆u ∧ bounds c l u (budget i) := by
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
    (A : Finset (Fin 14)) (first : 0∈A) (last : 13∈A) :
    ∃ i : Fin 12, ∃ l u : Finset (Fin 14), l⊆A ∧ A⊆u ∧ bounds c.val l u (budget i) :=
  select c.val A (tree c.val) {0,13} Finset.univ
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact first
      exact (Finset.mem_singleton.mp hx).symm ▸ last)
    (Finset.subset_univ _) (checked c fit)

#print axioms strict
#print axioms covers
end Erdos556External.C13Order47TriangleThirteenProfiles
