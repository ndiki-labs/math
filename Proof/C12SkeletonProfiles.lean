module
import Mathlib.Data.Finset.Basic
import all C12CliqueEar
import Mathlib.Data.Finset.Card

/-! Christian Hissibini, private. Enumerate attachment sets on one
fixed skeleton by inserting its labels. Completeness is proved for
every compatible actual set. -/
namespace Erdos556External.C12SkeletonProfiles

set_option autoImplicit false

def compatible {s : Nat} (bad : Fin s→Fin s→Bool) (A B : Finset (Fin s)) : Prop :=
  ∀ a∈A,∀ b∈B,bad a b=false

instance {s : Nat} (bad : Fin s→Fin s→Bool) (A B : Finset (Fin s)) : Decidable (compatible bad A B) := by
  unfold compatible
  infer_instance

private def inserts {s : Nat} (bad : Fin s→Fin s→Bool) (a : Fin s) (A : Finset (Fin s)) : Bool :=
  decide (bad a a=false ∧ ∀ b∈A,bad a b=false ∧ bad b a=false)

def enumerate {s : Nat} (bad : Fin s→Fin s→Bool) : List (Fin s)→List (Finset (Fin s))
  | [] => [∅]
  | a::as' =>
    let old := enumerate bad as'
    old ++ (old.filter (inserts bad a)).map (fun A=>insert a A)

theorem recognizes {s : Nat} (bad : Fin s→Fin s→Bool)
    (labels : List (Fin s)) (A : Finset (Fin s))
    (within : ∀ a∈A,a∈labels) (valid : compatible bad A A) :
    A∈enumerate bad labels := by
  induction labels generalizing A with
  | nil =>
    have eq : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro a ha
      exact List.not_mem_nil (within a ha))
    simp [eq,enumerate]
  | cons a rest ih =>
    by_cases inside : a∈A
    · let B := A.erase a
      have subset : B⊆A := Finset.erase_subset _ _
      have child (b : Fin s) (hb : b∈B) : b∈rest := by
        rcases List.mem_cons.mp (within b (subset hb)) with same | later
        · exact ((Finset.mem_erase.mp hb).1 same).elim
        exact later
      have subvalid : compatible bad B B := fun b hb c hc=>valid b (subset hb) c (subset hc)
      have old := ih B child subvalid
      have pass : inserts bad a B=true := by
        unfold inserts
        exact decide_eq_true ⟨valid a inside a inside,fun b hb=>⟨valid a inside b (subset hb),
          valid b (subset hb) a inside⟩⟩
      have joined : insert a B=A := Finset.insert_erase inside
      apply List.mem_append_right _
      exact List.mem_map.mpr ⟨B,List.mem_filter.mpr ⟨old,pass⟩,joined⟩
    · have child (b : Fin s) (hb : b∈A) : b∈rest := by
        rcases List.mem_cons.mp (within b hb) with same | later
        · exact (inside (same ▸ hb)).elim
        exact later
      exact List.mem_append_left _ (ih A child valid)

def profiles {s : Nat} (bad : Fin s→Fin s→Bool) : List (Finset (Fin s)) :=
  enumerate bad (List.finRange s)

theorem correct {s : Nat} (bad : Fin s→Fin s→Bool) (A : Finset (Fin s))
    (valid : compatible bad A A) : A∈profiles bad :=
  recognizes bad _ A (fun a _=>List.mem_finRange a) valid

def checkCard {s : Nat} (bad : Fin s→Fin s→Bool) (cap : Nat) : Bool :=
  (profiles bad).all (fun A=>decide (A.card≤cap))

theorem card_le {s : Nat} {bad : Fin s→Fin s→Bool} {cap : Nat} (checked : checkCard bad cap=true)
    (A : Finset (Fin s)) (valid : compatible bad A A) : A.card≤cap :=
  of_decide_eq_true (List.all_eq_true.mp checked A (correct bad A valid))

def checkCross {s : Nat} (same other : Fin s→Fin s→Bool) (lower upper : Nat) : Bool :=
  let all := profiles same
  (all.filter (fun A=>decide (lower≤A.card))).all fun A =>
    all.all fun B => decide (compatible other A B → B.card≤upper)

theorem cross_le {s : Nat} {same other : Fin s→Fin s→Bool} {lower upper : Nat}
    (checked : checkCross same other lower upper=true)
    (A B : Finset (Fin s)) (aValid : compatible same A A) (bValid : compatible same B B)
    (big : lower≤A.card) (joint : compatible other A B) : B.card≤upper := by
  have aIn : A∈(profiles same).filter (fun S=>decide (lower≤S.card)) :=
    List.mem_filter.mpr ⟨correct same A aValid,decide_eq_true big⟩
  have row := List.all_eq_true.mp checked A aIn
  exact (of_decide_eq_true (List.all_eq_true.mp row B (correct same B bValid))) joint

#print axioms correct
#print axioms card_le
#print axioms cross_le

end Erdos556External.C12SkeletonProfiles
