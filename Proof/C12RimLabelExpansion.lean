module
import all C12RimSplice
import Mathlib.Data.Fin.VecNotation

/-! Christian Hissibini, private. A checked cycle on a labelled rim
and one exterior vertex transports to the actual graph. -/
namespace Erdos556External.C12RimLabelExpansion

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed
set_option autoImplicit false

def extend {n k : Nat} (label : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,label i≠x) : Fin (k+1) ↪ Fin n where
  toFun := Fin.lastCases x label
  inj' := by
    intro i j eq
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact (fresh j (by simpa using eq.symm)).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (fresh i (by simpa using eq)).elim
      | cast j => exact congrArg Fin.castSucc (label.injective (by simpa using eq))

theorem on_rim {n k : Nat} (label : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,label i≠x) (i : Fin k) : extend label x fresh i.castSucc=label i := by
  change Fin.lastCases x (fun j=>label j) i.castSucc=label i
  simp

theorem outside_label {n k : Nat} (label : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,label i≠x) : extend label x fresh (Fin.last k)=x := by
  change Fin.lastCases x (fun j=>label j) (Fin.last k)=x
  simp

def ordinary {k : Nat} (a b : Fin k) : Bool :=
  decide (Erdos556.next a=b ∨ Erdos556.next b=a)

def bare {k : Nat} (row : Finset (Fin k)) (a b : Fin (k+1)) : Bool :=
  Fin.lastCases (Fin.lastCases false (fun j=>decide (j∈row)) b)
    (fun i=>Fin.lastCases (decide (i∈row)) (ordinary i) b) a

def namedEdge {k : Nat} (e : Fin k×Fin k) (a b : Fin (k+1)) : Bool :=
  decide (a=e.1.castSucc ∧ b=e.2.castSucc ∨ a=e.2.castSucc ∧ b=e.1.castSucc)

def allowed {k : Nat} (row : Finset (Fin k)) (extra : List (Fin k×Fin k))
    (a b : Fin (k+1)) : Bool := bare row a b || extra.any (fun e=>namedEdge e a b)

theorem actual {n k : Nat} (G : Graph n) (r : Rim G k) (x : Fin n) (fresh : ∀ i,r.vertices i≠x)
    (row : Finset (Fin k)) (known : row⊆touches r x) (extra : List (Fin k×Fin k))
    (links : ∀ e∈extra,G.adj (r.vertices e.1) (r.vertices e.2)=true)
    (i j : Fin (k+1)) (checked : allowed row extra i j=true) :
    G.adj (extend r.vertices x fresh i) (extend r.vertices x fresh j)=true := by
  rcases Bool.or_eq_true_iff.mp checked with base | chord
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [bare] at base
    · rename_i j
      have present : j∈row := by
        apply of_decide_eq_true
        simpa [bare] using base
      rw [outside_label,on_rim,G.symm]
      exact (touches_iff r x j).mp (known present)
    · rename_i i
      have present : i∈row := by
        apply of_decide_eq_true
        simpa [bare] using base
      rw [on_rim,outside_label]
      exact (touches_iff r x i).mp (known present)
    rename_i i j
    rw [on_rim,on_rim]
    have forward : ordinary i j=true := by simpa [bare] using base
    rcases (of_decide_eq_true forward : Erdos556.next i=j ∨ Erdos556.next j=i) with eq | eq
    · rw [←eq]
      exact r.follows _ _ rfl
    rw [G.symm,←eq]
    exact r.follows _ _ rfl
  obtain ⟨e,belongs,matchPair⟩ := List.any_eq_true.mp chord
  rcases (of_decide_eq_true matchPair :
    i=e.1.castSucc ∧ j=e.2.castSucc ∨ i=e.2.castSucc ∧ j=e.1.castSucc) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [on_rim] using links e belongs
  rw [on_rim,on_rim,G.symm]
  exact links e belongs

structure Word (k : Nat) where
  length : Nat
  vertices : Fin length → Fin (k+1)

def valid {k : Nat} (adj : Fin (k+1)→Fin (k+1)→Bool) (w : Word k) : Bool :=
  decide (12≤w.length ∧ w.length<k) && decide (Function.Injective w.vertices) &&
    decide (∀ i,adj (w.vertices i) (w.vertices (Erdos556.next i))=true)

theorem excludes {n k : Nat} (G : Graph n) (r : Rim G k) (x : Fin n) (fresh : ∀ i,r.vertices i≠x)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j)
    (row : Finset (Fin k)) (known : row⊆touches r x) (extra : List (Fin k×Fin k))
    (links : ∀ e∈extra,G.adj (r.vertices e.1) (r.vertices e.2)=true)
    (w : Word k) (checked : valid (allowed row extra) w=true) : False := by
  obtain ⟨left,cycle⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨limits,injective⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨lo,hi⟩ : 12≤w.length ∧ w.length<k := of_decide_eq_true limits
  apply missing w.length lo hi
  let label := extend r.vertices x fresh
  refine ⟨label ∘ w.vertices,label.injective.comp (of_decide_eq_true injective),?_⟩
  intro i j follows
  have same : Erdos556.next i=j := Fin.ext follows.symm
  rw [←same]
  exact actual G r x fresh row known extra links _ _
    ((of_decide_eq_true cycle : ∀ b,allowed row extra (w.vertices b) (w.vertices (Erdos556.next b))=true) i)

#print axioms excludes

end Erdos556External.C12RimLabelExpansion
