module
import all C13LongChordHole

/-! Christian Hissibini, private. A checked implication trace for a
two-coloured 14-cycle with one potentially missing edge. -/
namespace Erdos556External.C13ParityChordTrace

open Erdos556
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Edge := Fin 14 × Fin 14
abbrev Paint := Fin 14→Fin 14→Option Bool
abbrev Fact := Edge × Bool
abbrev Cycle := Fin 13→Fin 14

def edge (a b : Fin 14) : Edge := if a≤b then (a,b) else (b,a)
def cycleEdge (w : Cycle) (i : Fin 13) : Edge := edge (w i) (w (Erdos556.next i))
def eval (paint : Paint) (e : Edge) := paint e.1 e.2

structure Instruction where
  fact : Fact
  witness : Cycle

structure Trace where
  steps : List Instruction
  finalColour : Bool
  finalWitness : Cycle

def validCycle (w : Cycle) : Bool := (List.ofFn w).Nodup

def checkStep (hole : Edge) (facts : List Fact) (step : Instruction) : Bool :=
  edge step.fact.1.1 step.fact.1.2 != hole && validCycle step.witness &&
    (List.finRange 13).all (fun i=>
      let e := cycleEdge step.witness i
      e==step.fact.1 || facts.contains (e,!step.fact.2))

def checkSteps (hole : Edge) : List Fact→List Instruction→Option (List Fact)
  | facts,[] => some facts
  | facts,step::rest =>
    if checkStep hole facts step then checkSteps hole (step.fact::facts) rest else none

def check (hole : Edge) (facts : List Fact) (trace : Trace) : Bool :=
  match checkSteps hole facts trace.steps with
  | none => false
  | some final => validCycle trace.finalWitness &&
      (List.finRange 13).all (fun i=>final.contains (cycleEdge trace.finalWitness i,trace.finalColour))

def Sound (paint : Paint) (facts : List Fact) : Prop :=
  ∀ fact∈facts,eval paint fact.1=some fact.2

def Avoid (paint : Paint) : Prop :=
  ∀ (w : Cycle) (c : Bool),Function.Injective w →
    (∀ i,paint (w i) (w (Erdos556.next i))=some c) → False

theorem actual_edge (paint : Paint) (symmetric : ∀ a b,paint a b=paint b a)
    (a b : Fin 14) : eval paint (edge a b)=paint a b := by
  unfold edge
  split
  · rfl
  exact symmetric b a

private theorem fromCycle (w : Cycle) (ok : validCycle w=true) : Function.Injective w := by
  have nd := of_decide_eq_true ok
  intro i j same
  exact Fin.ext (nd.eq_of_getElem_eq (by simp) (by simp) (by simpa only [List.getElem_ofFn] using same))

private theorem stepSound (paint : Paint) (hole : Edge)
    (symmetric : ∀ u v,paint u v=paint v u)
    (palette : ∀ e,edge e.1 e.2≠hole→e.1≠e.2→∃ c,eval paint e=some c)
    (avoid : Avoid paint) (facts : List Fact) (sound : Sound paint facts)
    (step : Instruction) (ok : checkStep hole facts step=true)
    (nonloop : step.fact.1.1≠step.fact.1.2) :
    Sound paint (step.fact::facts) := by
  have ⟨head,body⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨without,valid⟩ := Bool.and_eq_true_iff.mp head
  have distinct := fromCycle step.witness valid
  have allowed : edge step.fact.1.1 step.fact.1.2≠hole := by simpa using without
  have forced : eval paint step.fact.1=some step.fact.2 := by
    obtain ⟨c,hc⟩ := palette step.fact.1 allowed nonloop
    by_cases same : c=step.fact.2
    · rwa [←same]
    have flip : ∀ c d : Bool,c≠d→c= !d := by decide +kernel
    have other := flip c step.fact.2 same
    exfalso
    apply avoid step.witness (!step.fact.2) distinct
    intro i
    let e := cycleEdge step.witness i
    have edgeCase := Bool.or_eq_true_iff.mp (List.all_eq_true.mp body i (List.mem_finRange _))
    rw [←actual_edge paint symmetric]
    change eval paint e=some (!step.fact.2)
    rcases edgeCase with first|old
    · have eq : e=step.fact.1 := by simpa using first
      simpa only [eq,other] using hc
    exact sound (e,!step.fact.2) (by simpa using old)
  intro f hf
  rcases List.mem_cons.mp hf with same|rest
  · subst f
    exact forced
  exact sound f rest

private theorem stepsSound (paint : Paint) (hole : Edge)
    (symmetric : ∀ u v,paint u v=paint v u)
    (palette : ∀ e,edge e.1 e.2≠hole→e.1≠e.2→∃ c,eval paint e=some c)
    (avoid : Avoid paint) (steps : List Instruction)
    (nonloop : ∀ s∈steps,s.fact.1.1≠s.fact.1.2)
    (facts final : List Fact) (sound : Sound paint facts)
    (ok : checkSteps hole facts steps=some final) : Sound paint final := by
  induction steps generalizing facts with
  | nil =>
    have same : facts=final := Option.some.inj ok
    exact same ▸ sound
  | cons s rest ih =>
    unfold checkSteps at ok
    split at ok
    · rename_i first
      exact ih (fun t ht=>nonloop t (List.mem_cons_of_mem _ ht)) _
        (stepSound paint hole symmetric palette avoid facts sound s first (nonloop s (List.mem_cons_self ..))) ok
    contradiction

theorem sound_check (paint : Paint) (hole : Edge) (symmetric : ∀ u v,paint u v=paint v u)
    (palette : ∀ e,edge e.1 e.2≠hole→e.1≠e.2→∃ c,eval paint e=some c)
    (avoid : Avoid paint) (facts : List Fact) (sound : Sound paint facts) (trace : Trace)
    (nonloop : ∀ s∈trace.steps,s.fact.1.1≠s.fact.1.2) (ok : check hole facts trace=true) : False := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i final steps
  have finalSound := stepsSound paint hole symmetric palette avoid trace.steps nonloop facts final sound steps
  have ⟨well,edges⟩ := Bool.and_eq_true_iff.mp ok
  apply avoid trace.finalWitness trace.finalColour (fromCycle _ well)
  intro i
  rw [←actual_edge paint symmetric]
  exact finalSound (cycleEdge trace.finalWitness i,trace.finalColour)
    (by simpa using List.all_eq_true.mp edges i (List.mem_finRange _))

#print axioms sound_check
end Erdos556External.C13ParityChordTrace
