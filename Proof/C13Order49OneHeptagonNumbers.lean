module
import all C13Order49HeptagonJointLedger

/-! The fixed order-49 pentagon–heptagon budget only checks side
sizes, missing-edge intervals and the exact charges. -/
namespace Erdos556External.C13Order49OneHeptagonNumbers

open C13Order49JointShoreRoutes (Ready rightThreshold)
open C13Order49JointRimContacts (fee)
open C13Order49ImprovedShore (saving)
open C13Order47OppositeCharge (debt)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev Joint (a b lo hi f g : Nat) : Prop :=
  Ready a b hi f g ∧
    ∀ u v : Fin 21,u.val≤a→v.val≤b→debt (b-(f+3)) (a-rightThreshold hi f g) u.val v.val≤hi →
      a*b-lo+26+2*fee 37 (a-u.val) (b-v.val)<392

abbrev Better (a b lo hi f g : Nat) : Prop :=
  a*b-lo+26+2*(74-saving a b hi f-saving b a hi g)<392

inductive Method where
  | joint | flipped | same
  deriving DecidableEq

structure Interval where
  method : Method
  lo : Nat
  hi : Nat
  f : Nat
  g : Nat

def Valid (a b : Nat) (I : Interval) : Prop :=
  match I.method with
  | .joint => Joint a b I.lo I.hi I.f I.g
  | .flipped => Joint b a I.lo I.hi I.f I.g
  | .same => Better a b I.lo I.hi I.f I.g

instance (a b : Nat) (I : Interval) : Decidable (Valid a b I) := by
  unfold Valid
  split <;> infer_instance

private def ranges17 : List Interval := [
  ⟨.joint,19,24,4,1⟩,
  ⟨.joint,25,39,4,2⟩,
  ⟨.joint,40,63,7,4⟩,
  ⟨.joint,64,76,7,5⟩,
  ⟨.joint,77,83,7,5⟩,
  ⟨.same,84,95,7,5⟩,
  ⟨.same,96,102,7,6⟩]

private theorem valid17 (I : Interval) (mem : I∈ranges17) : Valid 17 20 I := by
  simp only [ranges17,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem rows17 (d : Nat) (lower : 19≤d) (upper : d≤102) :
    ∃ I : Interval,I.lo≤d ∧ d≤I.hi ∧ Valid 17 20 I := by
  have coverage : ∀ x : Fin 103,19≤x.val→
      (ranges17.any (fun I=>decide (I.lo≤x.val ∧ x.val≤I.hi)))=true := by decide +kernel
  have active := coverage ⟨d,by omega⟩ lower
  obtain ⟨I,mem,fits⟩ := List.any_eq_true.mp active
  exact ⟨I,(of_decide_eq_true fits).1,(of_decide_eq_true fits).2,valid17 I mem⟩

private def ranges18 : List Interval := [
  ⟨.joint,19,24,4,1⟩,
  ⟨.joint,25,38,4,2⟩,
  ⟨.joint,39,62,6,4⟩,
  ⟨.flipped,63,76,6,5⟩,
  ⟨.flipped,77,83,6,6⟩,
  ⟨.same,84,89,6,5⟩,
  ⟨.same,90,98,7,6⟩,
  ⟨.same,99,106,7,7⟩]

private theorem valid18 (I : Interval) (mem : I∈ranges18) : Valid 18 19 I := by
  simp only [ranges18,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem rows18 (d : Nat) (lower : 19≤d) (upper : d≤106) :
    ∃ I : Interval,I.lo≤d ∧ d≤I.hi ∧ Valid 18 19 I := by
  have coverage : ∀ x : Fin 107,19≤x.val→
      (ranges18.any (fun I=>decide (I.lo≤x.val ∧ x.val≤I.hi)))=true := by decide +kernel
  have active := coverage ⟨d,by omega⟩ lower
  obtain ⟨I,mem,fits⟩ := List.any_eq_true.mp active
  exact ⟨I,(of_decide_eq_true fits).1,(of_decide_eq_true fits).2,valid18 I mem⟩

#print axioms rows17
#print axioms rows18
end Erdos556External.C13Order49OneHeptagonNumbers
