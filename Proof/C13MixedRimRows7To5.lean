module
import all C13CyclicRowBound
import all C13RimAnchoredEars
import Mathlib.Data.Fintype.Powerset

/-! Christian Hissibini, private. Row constraints for the labelled 7-to-5
rim cut, with reflected bounds for zero or one usable replacement edge. -/
namespace Erdos556External.C13MixedRimRows7To5

open RamseyC9 (cycleStep)
open C13CyclicRowBound
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def masks : Fin 11→Nat := ![0,1,2,4,5,8,9,10,16,18,20]

def row (i : Fin 11) : Finset (Fin 5) :=
  Finset.univ.filter (fun x=>(masks i).testBit x.val=true)

abbrev independent (U : Finset (Fin 5)) : Prop :=
  ∀ i∈U,cycleStep i 1∉U

theorem cover : ∀ U : Finset (Fin 5),independent U → ∃ i : Fin 11,row i=U := by
  decide +kernel

def hasEar (i j : Fin 11) : Prop :=
  ∃ a∈row i,∃ b∈row j,cycleStep a 2=b ∨ cycleStep b 2=a

private instance (i j : Fin 11) : Decidable (hasEar i j) := by unfold hasEar;infer_instance

private def adj : Fin 11→Nat := ![2047,1965,1403,999,933,1823,1805,1307,255,123,231]
private def ears : Fin 11→Nat := ![0,1272,2016,1874,2042,726,1790,2038,1692,2044,2014]
private def weights : Fin 11→Nat := ![0,1,1,1,2,1,2,2,1,2,2]

private def rules : Rules 11 :=
  ⟨weights,(fun i j=>(adj i).testBit j.val),(fun i j=>(ears i).testBit j.val)⟩

private theorem adjacency_spec : ∀ i j,rules.compatible i j=true ↔ Disjoint (row i) (row j) := by
  decide +kernel
private theorem ear_spec : ∀ i j,rules.usable i j=true ↔ hasEar i j := by decide +kernel
private theorem weight_spec : ∀ i,rules.weight i=(row i).card := by decide +kernel

private def rowCheck (i : Fin 11) : Bool :=
  let table := scores rules i 6
  decide (table[i.val][0]≤9 ∧ table[i.val][1]≤10)

private theorem check_0 : rowCheck 0=true := by decide +kernel
private theorem check_1 : rowCheck 1=true := by decide +kernel
private theorem check_2 : rowCheck 2=true := by decide +kernel
private theorem check_3 : rowCheck 3=true := by decide +kernel
private theorem check_4 : rowCheck 4=true := by decide +kernel
private theorem check_5 : rowCheck 5=true := by decide +kernel
private theorem check_6 : rowCheck 6=true := by decide +kernel
private theorem check_7 : rowCheck 7=true := by decide +kernel
private theorem check_8 : rowCheck 8=true := by decide +kernel
private theorem check_9 : rowCheck 9=true := by decide +kernel
private theorem check_10 : rowCheck 10=true := by decide +kernel

private theorem checked (i : Fin 11) : rowCheck i=true := by
  fin_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10

def usable (F : Fin 7→Fin 11) : Finset (Fin 7) :=
  Finset.univ.filter (fun i=>hasEar (F i) (F (cycleStep i 1)))

theorem bounds (F : Fin 7→Fin 11)
    (apart : ∀ i,Disjoint (row (F i)) (row (F (cycleStep i 1)))) :
    (10≤(∑ i,(row (F i)).card) → 1≤(usable F).card) ∧
    (11≤(∑ i,(row (F i)).card) → 2≤(usable F).card) := by
  classical
  let later := [F 1,F 2,F 3,F 4,F 5,F 6]
  have route : allowed rules (F 0) (F 0) later :=
    ⟨((adjacency_spec _ _).mpr (apart 0)),((adjacency_spec _ _).mpr (apart 1)),((adjacency_spec _ _).mpr (apart 2)),((adjacency_spec _ _).mpr (apart 3)),((adjacency_spec _ _).mpr (apart 4)),((adjacency_spec _ _).mpr (apart 5)),((adjacency_spec _ _).mpr (apart 6))⟩
  have seen : weight rules (F 0) later=(∑ i,(row (F i)).card) := by
    rw [show (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} by decide +kernel]
    simp [later,weight,weight_spec,Finset.sum_insert,Nat.add_assoc]
  have used : spent rules (F 0) (F 0) later=(usable F).card := by
    have same : usable F=Finset.univ.filter (fun i=>rules.usable (F i) (F (cycleStep i 1))=true) := by
      ext i
      simp only [usable,Finset.mem_filter,Finset.mem_univ,true_and,ear_spec]
    rw [same,Finset.card_eq_sum_ones,Finset.sum_filter]
    have bool (v : Bool) : (if v=true then (1 : Nat) else 0)=v.toNat := by cases v <;> decide
    rw [show (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} by decide +kernel]
    have s0 : cycleStep (0 : Fin 7) 1=1 := by decide +kernel
    have s1 : cycleStep (1 : Fin 7) 1=2 := by decide +kernel
    have s2 : cycleStep (2 : Fin 7) 1=3 := by decide +kernel
    have s3 : cycleStep (3 : Fin 7) 1=4 := by decide +kernel
    have s4 : cycleStep (4 : Fin 7) 1=5 := by decide +kernel
    have s5 : cycleStep (5 : Fin 7) 1=6 := by decide +kernel
    have s6 : cycleStep (6 : Fin 7) 1=0 := by decide +kernel
    simp [later,spent,bool,Finset.sum_insert,Nat.add_assoc,s0,s1,s2,s3,s4,s5,s6]
  have limits : (scores rules (F 0) 6)[(F 0).val][0]≤9 ∧
      (scores rules (F 0) 6)[(F 0).val][1]≤10 := of_decide_eq_true (checked (F 0))
  have count (allow : Fin 2) (small : (usable F).card≤allow.val) :
      (∑ i,(row (F i)).card)≤(scores rules (F 0) 6)[(F 0).val][allow.val] := by
    have bound := sound rules (F 0) later (F 0) allow route (by rwa [used])
    rw [seen] at bound
    exact bound
  constructor
  · intro heavy
    by_contra! fewer
    have no := count 0 (by change (usable F).card≤0;omega)
    exact Nat.not_lt_of_ge (no.trans limits.1) heavy
  · intro heavy
    by_contra! fewer
    have one := count 1 (by change (usable F).card≤1;omega)
    exact Nat.not_lt_of_ge (one.trans limits.2) heavy

#print axioms bounds
end Erdos556External.C13MixedRimRows7To5
