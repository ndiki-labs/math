module
import Lean

/-! Christian Hissibini, private. Check the edge ledger of a maximum
neighbourhood of degrees ten, eleven or twelve in the C5 argument. -/
namespace Erdos556External.C5HighDegreeBudget

set_option autoImplicit false
set_option maxRecDepth 16384

private def pairs (n : Nat) : Nat := n*(n-1)/2

def cap (d empty isolated two three : Nat) : Nat :=
  let exterior := 16-d
  let singles := exterior-empty-two-three
  d+(d-isolated)+(two+three)*empty+pairs (exterior-two-three)+
    singles+2*two+isolated*three

abbrev fits (d empty isolated two three : Nat) : Prop :=
  isolated≤d ∧ empty+two+three≤16-d ∧
  2*d+isolated≤24 ∧ 2*(d-isolated)+3*three≤24 ∧
  (three=0 ∨ 3≤isolated)

private def check : Bool :=
  (List.range 13).all (fun d=>
    decide (d<10) ||
    (List.range 13).all (fun isolated=>
      (List.range 7).all (fun empty=>
        (List.range 7).all (fun two=>
          (List.range 7).all (fun three=>
            decide (¬fits d empty isolated two three ∨ cap d empty isolated two three<46))))))

private theorem checked : check=true := by
  decide +kernel

theorem strict (d empty isolated two three : Nat)
    (lo : 10≤d) (hi : d≤12) (bounds : fits d empty isolated two three) :
    cap d empty isolated two three<46 := by
  have within := bounds.1
  have space := bounds.2.1
  have dFits : d∈List.range 13 := List.mem_range.mpr (by omega)
  have iFits : isolated∈List.range 13 := List.mem_range.mpr (by omega)
  have eFits : empty∈List.range 7 := List.mem_range.mpr (by omega)
  have xFits : two∈List.range 7 := List.mem_range.mpr (by omega)
  have yFits : three∈List.range 7 := List.mem_range.mpr (by omega)
  have use := List.all_eq_true.mp checked d dFits
  rcases Bool.or_eq_true_iff.mp use with impossible | good
  · exact (Nat.not_lt_of_ge lo (of_decide_eq_true impossible)).elim
  have row := List.all_eq_true.mp good isolated iFits
  have column := List.all_eq_true.mp row empty eFits
  have next := List.all_eq_true.mp column two xFits
  have verified : ¬fits d empty isolated two three ∨ cap d empty isolated two three<46 :=
    of_decide_eq_true (List.all_eq_true.mp next three yFits)
  exact verified.resolve_left (fun notFits=>notFits bounds)

#print axioms strict

end Erdos556External.C5HighDegreeBudget
