module
import all C13NineEdgePacking
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini, private. Verify compatibility and usable
edges on the eleven row patterns of a labelled pentagon cut. -/
namespace Erdos556External.C13PentagonCutRows

open C13PentagonAlignment (pair)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def row (i : Fin 11) : Finset (Fin 5) :=
  if i.val=0 then ∅ else if h : i.val<6 then {⟨i.val-1,by omega⟩}
  else pair ⟨i.val-6,by have := i.isLt;omega⟩

def workable (i j : Fin 11) : Prop :=
  ∃ a∈row i,∃ b∈row j,cycleStep a 3=b ∨ cycleStep b 3=a

instance (i j : Fin 11) : Decidable (workable i j) := by unfold workable;infer_instance

def options (F : Fin 5→Fin 11) : Finset (Fin 5) :=
  Finset.univ.filter (fun i=>workable (F i) (F (cycleStep i 1)))

private def adjacency : Fin 11 → Nat := ![2047,893,1723,1399,751,1439,1179,373,683,1303,621]
private def ears : Fin 11 → Nat := ![0,1944,1904,1762,1478,972,2044,2042,2038,2030,2014]
private def weight : Fin 11 → Nat := ![0,1,1,1,1,1,2,2,2,2,2]
private def adjacent (i j : Fin 11) : Bool := (adjacency i).testBit j.val
private def ear (i j : Fin 11) : Bool := (ears i).testBit j.val

private theorem adjacency_spec : ∀ i j,adjacent i j=true ↔ Disjoint (row i) (row j) := by decide +kernel
private theorem ear_spec : ∀ i j,ear i j=true ↔ workable i j := by decide +kernel
private theorem weight_spec : ∀ i,weight i=(row i).card := by decide +kernel

private def count (a b c d e : Fin 11) : Nat := weight a+weight b+weight c+weight d+weight e
private def earned (a b c d e : Fin 11) : Nat :=
  (ear a b).toNat+(ear b c).toNat+(ear c d).toNat+(ear d e).toNat+(ear e a).toNat

private def check (a b c d e : Fin 11) : Bool :=
  let cost := count a b c d e
  let value := earned a b c d e
  decide (cost<7 ∨ 1≤value) && decide (cost<8 ∨ 2≤value)

private def checkedAt (a : Fin 11) : Bool :=
  (List.finRange 11).all (fun b=>if adjacent a b then
    (List.finRange 11).all (fun c=>if adjacent b c then
      (List.finRange 11).all (fun d=>if adjacent c d then
        (List.finRange 11).all (fun e=>if adjacent d e && adjacent e a then check a b c d e else true)
      else true)
    else true)
  else true)

private theorem verified0 : checkedAt 0=true := by decide +kernel
private theorem verified1 : checkedAt 1=true := by decide +kernel
private theorem verified2 : checkedAt 2=true := by decide +kernel
private theorem verified3 : checkedAt 3=true := by decide +kernel
private theorem verified4 : checkedAt 4=true := by decide +kernel
private theorem verified5 : checkedAt 5=true := by decide +kernel
private theorem verified6 : checkedAt 6=true := by decide +kernel
private theorem verified7 : checkedAt 7=true := by decide +kernel
private theorem verified8 : checkedAt 8=true := by decide +kernel
private theorem verified9 : checkedAt 9=true := by decide +kernel
private theorem verified10 : checkedAt 10=true := by decide +kernel

private theorem table (a b c d e : Fin 11)
    (ab : adjacent a b=true) (bc : adjacent b c=true) (cd : adjacent c d=true)
    (de : adjacent d e=true) (ea : adjacent e a=true) : check a b c d e=true := by
  have all (a : Fin 11) : checkedAt a=true := by
    fin_cases a
    · exact verified0
    · exact verified1
    · exact verified2
    · exact verified3
    · exact verified4
    · exact verified5
    · exact verified6
    · exact verified7
    · exact verified8
    · exact verified9
    · exact verified10
  have innerB := List.all_eq_true.mp (all a) b (List.mem_finRange b)
  rw [ite_eq_left ab] at innerB
  have innerC := List.all_eq_true.mp innerB c (List.mem_finRange c)
  rw [ite_eq_left bc] at innerC
  have innerD := List.all_eq_true.mp innerC d (List.mem_finRange d)
  rw [ite_eq_left cd] at innerD
  have innerE := List.all_eq_true.mp innerD e (List.mem_finRange e)
  simpa only [de,ea,Bool.and_self,ite_true] using innerE

private theorem count_eq (F : Fin 5→Fin 11) :
    (∑ i,(row (F i)).card)=count (F 0) (F 1) (F 2) (F 3) (F 4) := by
  rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide +kernel]
  simp [count,weight_spec,Finset.sum_insert,Nat.add_assoc]

private theorem earned_eq (F : Fin 5→Fin 11) :
    (options F).card=earned (F 0) (F 1) (F 2) (F 3) (F 4) := by
  have choice (i : Fin 5) : workable (F i) (F (cycleStep i 1)) ↔ ear (F i) (F (cycleStep i 1))=true :=
    (ear_spec _ _).symm
  have same : options F=Finset.univ.filter (fun i=>ear (F i) (F (cycleStep i 1))=true) := by
    ext i
    simp only [options,Finset.mem_filter,Finset.mem_univ,true_and]
    exact choice i
  rw [same,Finset.card_eq_sum_ones,Finset.sum_filter]
  have cast (u : Bool) : (if u=true then (1 : Nat) else 0)=u.toNat := by cases u <;> decide
  rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide +kernel]
  simp only [cast,earned]
  have n0 : cycleStep (0 : Fin 5) 1=1 := by decide
  have n1 : cycleStep (1 : Fin 5) 1=2 := by decide
  have n2 : cycleStep (2 : Fin 5) 1=3 := by decide
  have n3 : cycleStep (3 : Fin 5) 1=4 := by decide
  have n4 : cycleStep (4 : Fin 5) 1=0 := by decide
  simp [Finset.sum_insert,Nat.add_assoc,n0,n1,n2,n3,n4]

theorem budgets (F : Fin 5→Fin 11)
    (apart : ∀ i,Disjoint (row (F i)) (row (F (cycleStep i 1)))) :
    (7≤(∑ i,(row (F i)).card) → 1≤(options F).card) ∧
    (8≤(∑ i,(row (F i)).card) → 2≤(options F).card) := by
  have allowed (i : Fin 5) : adjacent (F i) (F (cycleStep i 1))=true := (adjacency_spec _ _).mpr (apart i)
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (table (F 0) (F 1) (F 2) (F 3) (F 4)
    (allowed 0) (allowed 1) (allowed 2) (allowed 3) (allowed 4))
  have firstP := of_decide_eq_true first
  have secondP := of_decide_eq_true second
  rw [count_eq,earned_eq]
  exact ⟨fun h=>firstP.resolve_left (Nat.not_lt_of_ge h),
    fun h=>secondP.resolve_left (Nat.not_lt_of_ge h)⟩

theorem empty : row 0=∅ := by decide +kernel
theorem singleton : ∀ a : Fin 5,∃ j : Fin 11,row j={a} := by decide +kernel
theorem double : ∀ a : Fin 5,∃ j : Fin 11,row j=pair a := by decide +kernel

#print axioms budgets
end Erdos556External.C13PentagonCutRows
