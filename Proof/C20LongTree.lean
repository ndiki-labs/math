module
import all C20LongRule
import all C28ChordBounds

namespace Erdos556External.C20LongTree
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C28LongChordRoute (Pair)
open C28LongRuleData
open C28ChordBounds (chord add erase)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def Target (q minimumP surplus present possible : Nat) : Prop :=
  ∀ {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+surplus≤4*δ → 14≤δ →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ i j,P.vertex i≠Q.vertex j) →
      16≤p → p≤17 → minimumP≤p → 7≤q → q≤9 → 6≤surplus ∧ (8≤q → 13≤surplus) →
      (∀ i j,chord present i j=true → G.Adj (Q.vertex i) (Q.vertex j)) →
      (∀ i j,G.Adj (Q.vertex i) (Q.vertex j) → chord possible i j=true) →
      Extends P ∨ OutsideExtension P Q

theorem split {q minimumP surplus present possible : Nat} (roof : q≤9) (e : Pair q)
    (left : Target.{u} q minimumP surplus present (erase possible e))
    (right : Target.{u} q minimumP surplus (add present e) possible) :
    Target.{u} q minimumP surplus present possible := by
  intro V inst p δ G minimum density stock P Q apart pLo pHi pReady qLo qHi margin known allowed
  classical
  by_cases edge : G.Adj (Q.vertex e.1) (Q.vertex e.2)
  · exact right G minimum density stock P Q apart pLo pHi pReady qLo qHi margin
      (C28ChordBounds.add_sound G Q roof present e known edge) allowed
  exact left G minimum density stock P Q apart pLo pHi pReady qLo qHi margin known
    (C28ChordBounds.erase_sound G Q roof possible e allowed edge)

def Numbers (q minimumP surplus possible : Nat) (rule : Rule q) : Prop :=
  ∀ p : Fin 18,minimumP≤p.val →
    C20LongProof.numeric rule surplus p.val (rule.basicPCap p.val) (chord possible)=true

instance (q minimumP surplus possible : Nat) (rule : Rule q) :
    Decidable (Numbers q minimumP surplus possible rule) := by
  unfold Numbers
  infer_instance

theorem of_basic {q minimumP surplus present possible : Nat} (rule : Rule q)
    (valid : rule.valid (chord present)=true)
    (numeric : Numbers q minimumP surplus possible rule) :
    Target.{u} q minimumP surplus present possible := by
  intro V inst p δ G minimum density stock P Q apart pLo pHi pReady qLo qHi margin known allowed
  classical
  by_cases grows : Extends P
  · exact Or.inl grows
  apply Or.inr
  by_contra noDetour
  have order : rule.validOrder (chord present)=true := by
    simp only [Rule.valid,Bool.and_eq_true,and_assoc] at valid
    exact valid.1
  exact C20LongProof.score G minimum density stock margin P Q apart pLo pHi qLo qHi grows noDetour
    (chord present) (chord possible) known allowed rule valid
    (numeric ⟨p,by omega⟩ pReady)
    (C28LongProof.basic_p G P Q apart grows (chord present) known rule order)

#print axioms split
#print axioms of_basic
end Erdos556External.C20LongTree
