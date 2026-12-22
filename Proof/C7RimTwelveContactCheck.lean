module
public meta import Lean.PrivateName
import all C7RimTwelveContactData

/-! The reflected check ranges over sets of outside contacts, and
verifies the chord ledger for each surviving set. -/
namespace Erdos556External.C7RimTwelveContactCheck

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7RimTwelveBasic C7RimTwelveContactData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "twelveCatalogue%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C7HamiltonianSmallTables name.getId))

def ordinary : Catalogue 12 := twelveCatalogue% Erdos556External.C7HamiltonianSmallTables.order12_chord2

theorem ordinary_sound : Sound ordinary :=
  sound_of_checked _ (twelveCatalogue% Erdos556External.C7HamiltonianSmallTables.order12_chord2_verified)

def use (X : List (Fin 12)) (p : ContactProof) : Bool :=
  p.contacts.all (fun a=>decide (a∈X))

def valid (p : ContactProof) : Prop :=
  Seven p.word ((0,2)::(rim12 ++ p.contacts.map outer ++ p.chords.map cast_pair))

instance (p : ContactProof) : Decidable (valid p) := by unfold valid;infer_instance

theorem trivial_valid : ∀ p∈trivial,valid p := by decide +kernel

theorem blocked_valid : ∀ p∈extraBlocked,valid p := by decide +kernel

theorem repacked_valid : ∀ c∈reallocated,∀ p∈c.extra,valid p := by decide +kernel

theorem trivial_empty : ∀ p∈trivial,p.chords=[] := by decide +kernel

def ban_witnesses (X : List (Fin 12)) : List ContactProof := extraBlocked.filter (use X)

def blocked (X : List (Fin 12)) : List (Edge 12) :=
  ordinary.blocked.map Prod.fst ++ (ban_witnesses X).flatMap ContactProof.chords

def packing (X : List (Fin 12)) : List (List (Edge 12)) × List ContactProof :=
  match reallocated.find? (fun p=>decide (p.contacts=X)) with
  | some p => (p.groups,p.extra)
  | none => ((ordinary.groups.map (fun g=>g.filter (fun c=>decide (c∉blocked X)))).filter (fun g=>!g.isEmpty),[])

def incompatible (X : List (Fin 12)) (e f : Edge 12) : Bool :=
  ordinary.clashes.any (fun t=>decide (t.1=(e,f) ∨ t.1=(f,e))) ||
    (packing X).2.any (fun p=>use X p && decide (p.chords=[e,f] ∨ p.chords=[f,e]))

def paid (X : List (Fin 12)) : Bool :=
  let groups := (packing X).1
  decide (13+X.length+groups.length≤33) &&
  (edgePairs 12).all (fun e=>decide (e∈base ordinary) || decide (e∈blocked X) ||
      groups.any (fun g=>decide (e∈g))) &&
  groups.all (fun g=>g.all (fun e=>g.all (fun f=>decide (e=f) || incompatible X e f)))

def covered (X : List (Fin 12)) : Bool := trivial.any (use X) || paid X

theorem contact_four : ((List.finRange 12).sublistsLen 4).all covered=true := by decide +kernel
theorem contact_five : ((List.finRange 12).sublistsLen 5).all covered=true := by decide +kernel
theorem contact_six : ((List.finRange 12).sublistsLen 6).all covered=true := by decide +kernel

theorem chosen_extra (X : List (Fin 12)) {p : ContactProof} (hp : p∈(packing X).2) : valid p := by
  unfold packing at hp
  split at hp
  · rename_i q hit
    exact repacked_valid q (List.mem_of_find?_eq_some hit) p hp
  exact False.elim ((List.not_mem_nil : p∉[]) hp)

end Erdos556External.C7RimTwelveContactCheck
