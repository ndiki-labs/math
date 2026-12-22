module
import all C26LongRule
import all C28ChordBounds

namespace Erdos556External.C26LongTree
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C28LongChordRoute (Pair)
open C28LongRuleData
open C28ChordBounds (chord add erase)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def Target (q present possible : Nat) : Prop :=
  ∀ {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+4≤4*δ → 19≤δ →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ i j,P.vertex i≠Q.vertex j) →
      21≤p → p≤23 → 7≤q → q≤p-14 →
      (∀ i j,chord present i j=true → G.Adj (Q.vertex i) (Q.vertex j)) →
      (∀ i j,G.Adj (Q.vertex i) (Q.vertex j) → chord possible i j=true) →
      Extends P ∨ OutsideExtension P Q

theorem split {q present possible : Nat} (roof : q≤9) (e : Pair q)
    (left : Target.{u} q present (erase possible e))
    (right : Target.{u} q (add present e) possible) : Target.{u} q present possible := by
  intro V inst p δ G minimum density stock P Q apart pLo pHi qLo qHi known allowed
  classical
  by_cases edge : G.Adj (Q.vertex e.1) (Q.vertex e.2)
  · exact right G minimum density stock P Q apart pLo pHi qLo qHi
      (C28ChordBounds.add_sound G Q roof present e known edge) allowed
  exact left G minimum density stock P Q apart pLo pHi qLo qHi known
    (C28ChordBounds.erase_sound G Q roof possible e allowed edge)

def Bounds (q present : Nat) (rule : Rule q) (cap : Nat→Nat) : Prop :=
  ∀ {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
    (∀ i j,P.vertex i≠Q.vertex j) →
    21≤p → p≤23 → 7≤q → q≤p-14 →
    (∀ i j,chord present i j=true → G.Adj (Q.vertex i) (Q.vertex j)) →
    ¬Extends P → (∑ i ∈ rule.rows,contacts P (Q.vertex i))≤cap p

def Numbers (q possible : Nat) (rule : Rule q) (cap : Nat→Nat) : Prop :=
  ∀ p : Fin 24,21≤p.val → q≤p.val-14 → C26LongProof.numeric rule p.val (cap p.val) (chord possible)=true

instance (q possible : Nat) (rule : Rule q) (cap : Nat→Nat) : Decidable (Numbers q possible rule cap) := by
  unfold Numbers
  infer_instance

theorem of_rule {q present possible : Nat} (rule : Rule q) (cap : Nat→Nat)
    (valid : rule.valid (chord present)=true) (numeric : Numbers q possible rule cap)
    (geometric : Bounds.{u} q present rule cap) : Target.{u} q present possible := by
  intro V inst p δ G minimum density stock P Q apart pLo pHi qLo qHi known allowed
  classical
  by_cases grows : Extends P
  · exact Or.inl grows
  apply Or.inr
  by_contra noDetour
  exact C26LongProof.score G minimum density stock P Q apart pLo pHi qLo qHi grows noDetour
    (chord present) (chord possible) known allowed rule valid
    (numeric ⟨p,by omega⟩ pLo qHi) (geometric G P Q apart pLo pHi qLo qHi known grows)

theorem of_basic {q present possible : Nat} (rule : Rule q)
    (valid : rule.valid (chord present)=true) (numeric : Numbers q possible rule rule.basicPCap) :
    Target.{u} q present possible := by
  apply of_rule rule rule.basicPCap valid numeric
  intro V inst p G P Q apart pLo pHi qLo qHi known absent
  have order : rule.validOrder (chord present)=true := by
    simp only [Rule.valid,Bool.and_eq_true,and_assoc] at valid
    exact valid.1
  exact C28LongProof.basic_p G P Q apart absent (chord present) known rule order

#print axioms split
#print axioms of_rule
#print axioms of_basic
end Erdos556External.C26LongTree
