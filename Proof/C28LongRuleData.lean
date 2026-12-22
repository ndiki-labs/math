module
import all C28LongRows
import Mathlib.Data.Finset.Powerset

namespace Erdos556External.C28LongRuleData
open C28LongChordRoute (Chords Pair digit duo)
open scoped BigOperators
set_option autoImplicit false

structure Blocked (q : Nat) where
  edge : Pair q
  order : Nat

def Blocked.valid {q : Nat} (present : Chords q) (entry : Blocked q) : Bool :=
  decide (C28LongChordRoute.Valid 1 entry.order present (fun (_ : Fin 1)=>entry.edge))

structure Paid (q : Nat) where
  edge : Pair q
  order : Nat
  first : Fin (q+1)
  last : Fin (q+1)

def Paid.valid {q : Nat} (present : Chords q) (entry : Paid q) : Bool :=
  decide (C28LongReorder.Valid entry.order present ∧
    C28LongReorder.NearPair entry.order entry.edge entry.first entry.last)

structure Clash (q : Nat) where
  first : Pair q
  last : Pair q
  gain : Nat
  order : Nat

def Clash.valid {q : Nat} (present : Chords q) (entry : Clash q) : Bool :=
  decide (1≤entry.gain ∧ entry.gain≤2 ∧
    C28LongChordRoute.Valid entry.gain entry.order present (duo entry.first entry.last))

def Clash.applies {q : Nat} (entry : Clash q) (a b : Pair q) : Bool :=
  decide ((entry.first=a ∧ entry.last=b) ∨ (entry.first=b ∧ entry.last=a))

structure Cluster (q : Nat) where
  paid : List (Paid q)
  clashes : List (Clash q)

def Cluster.edges {q : Nat} (entry : Cluster q) : Finset (Pair q) :=
  (entry.paid.map Paid.edge).toFinset

def Cluster.valid {q : Nat} (present : Chords q) (entry : Cluster q) : Bool :=
  decide (entry.edges.card≤3) &&
  entry.paid.all (Paid.valid present) &&
  entry.clashes.all (Clash.valid present) &&
  entry.paid.all (fun a=>entry.paid.all (fun b=>
    decide (a.edge=b.edge) || entry.clashes.any (fun clash=>clash.applies a.edge b.edge)))

structure Rule (q : Nat) where
  base : Nat
  order : Nat
  count : Nat
  rowCode : Nat
  start : Nat
  finish : Nat
  blocked : List (Blocked q)
  clusters : List (Cluster q)

def Rule.row {q : Nat} (rule : Rule q) (i : Fin rule.count) : Fin (q+1) :=
  ⟨digit rule.rowCode i.val%(q+1),Nat.mod_lt _ (by omega)⟩

def Rule.rows {q : Nat} (rule : Rule q) : Finset (Fin (q+1)) :=
  Finset.univ.image (C28LongReorder.position q rule.order ∘ rule.row)

def Rule.group {q : Nat} (rule : Rule q) (i : Fin rule.clusters.length) : Finset (Pair q) :=
  (rule.clusters.get i).edges

def Rule.acceptsPattern {q : Nat} (rule : Rule q) (S : Finset (Fin (q+1))) : Bool :=
  if rule.blocked.all (fun e=>decide (¬(e.edge.1∈S ∧ e.edge.2∈S))) then
    decide (S.card ≤ rule.base + ∑ i : Fin rule.clusters.length,
      ((rule.group i).filter (fun e=>e.1∈S ∧ e.2∈S)).card)
  else true

def Rule.validOrder {q : Nat} (rule : Rule q) (present : Chords q) : Bool :=
  decide (C28LongReorder.Valid rule.order present ∧ StrictMono rule.row ∧
    rule.start≤rule.finish ∧ rule.finish≤q ∧
    ∀ i,rule.start≤(rule.row i).val ∧ (rule.row i).val≤rule.finish)

def Rule.valid {q : Nat} (rule : Rule q) (present : Chords q) : Bool :=
  rule.validOrder present &&
  rule.blocked.all (Blocked.valid present) &&
  rule.clusters.all (Cluster.valid present) &&
  decide (∀ S∈rule.rows.powerset,rule.acceptsPattern S=true)

def Rule.basicPCap {q : Nat} (rule : Rule q) (p : Nat) : Nat :=
  let total := p+(rule.finish-rule.start)+1
  total-total/(rule.count+1)

def Rule.numeric {q : Nat} (rule : Rule q) (p pCap : Nat) (allowed : Chords q) : Bool :=
  decide (4*rule.base≤rule.rows.card ∧
    pCap+C28LongRows.upperRows allowed rule.rows+rule.base*(81-(p+q+2))+3*rule.clusters.length
      < rule.rows.card*21)

end Erdos556External.C28LongRuleData
