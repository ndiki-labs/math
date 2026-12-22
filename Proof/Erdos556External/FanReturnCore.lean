module
import all Erdos556.OddReturn

/-! Private #556, Christian Hissibini. Common actual return geometry.
Selection is separate: this consumer closes paths from actual injective
witness orders and actual edges; it does not recruit that order. -/
namespace Erdos556External.FanReturnCore
open Erdos556
set_option autoImplicit false

def assemble {V : Type} {t : Nat} (E : Fin 2 → V) (M : Fin t → V) : Fin (t+2) → V :=
  Fin.cases (E 0) (Fin.lastCases (E 1) M)

theorem assemble_injective {V : Type} {t : Nat} (E : Fin 2 → V) (M : Fin t → V)
    (ei : Function.Injective E) (mi : Function.Injective M) (apart : ∀ i j,M i≠E j) :
    Function.Injective (assemble E M) := by
  have endsApart : E 0≠E 1 := by
    intro same
    have value := congrArg (fun k : Fin 2 => k.val) (ei same)
    change (0 : Nat)=1 at value
    omega
  let tail : Fin (t+1) → V := Fin.lastCases (E 1) M
  have tailInj : Function.Injective tail := by
    intro i j equal
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        have same : E 1=M j := by simpa [tail] using equal
        exact False.elim (apart j 1 same.symm)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have same : M i=E 1 := by simpa [tail] using equal
        exact False.elim (apart i 1 same)
      | cast j =>
        have same : M i=M j := by simpa [tail] using equal
        exact congrArg Fin.castSucc (mi same)
  have tailFresh : ∀ i,tail i≠E 0 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [tail] using Ne.symm endsApart
    | cast i => simpa [tail] using apart i 0
  let order : Fin (t+2) → V := Fin.cases (E 0) tail
  have injective : Function.Injective order := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro;rfl
      · intro equal
        exact False.elim (tailFresh j (by simpa [order] using equal.symm))
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro equal
        exact False.elim (tailFresh i (by simpa [order] using equal))
      · intro equal
        exact congrArg Fin.succ (tailInj (by simpa [order] using equal))
  exact injective

theorem assemble_first {V : Type} {t : Nat} (E : Fin 2 → V) (M : Fin t → V) :
    assemble E M ⟨0,by omega⟩=E 0 := by rfl

theorem assemble_last {V : Type} {t : Nat} (E : Fin 2 → V) (M : Fin t → V) :
    assemble E M (Fin.last (t+1))=E 1 := by
  have last : Fin.last (t+1)=(Fin.last t).succ := Fin.ext rfl
  rw [last]
  simp only [assemble,Fin.cases_succ,Fin.lastCases_last]

theorem assemble_middle {V : Type} {t : Nat} (E : Fin 2 → V) (M : Fin t → V) (i : Fin t) :
    assemble E M i.castSucc.succ=M i := by
  simp only [assemble,Fin.cases_succ,Fin.lastCases_castSucc]

theorem cycle_from_actual_order {N m D g t : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (p : OddWindows.Path (fun x y => colour x y=c) (D+1))
    (W : Fin g → Fin N) (A : Fin (t+1) → Fin N)
    (wi : Function.Injective W) (ai : Function.Injective A)
    (wa : ∀ i j,W i≠A j) (pw : ∀ i j,p.vertex i≠W j) (pa : ∀ i j,p.vertex i≠A j)
    (order : Fin (t+2) → Fin g) (injective : Function.Injective order)
    (firstEdges : colour (p.vertex ⟨D,by omega⟩) (W (order ⟨0,by omega⟩))=c ∧
      colour (W (order ⟨0,by omega⟩)) (A 0)=c)
    (lastEdges : colour (A (Fin.last t)) (W (order (Fin.last (t+1))))=c ∧
      colour (W (order (Fin.last (t+1)))) (p.vertex ⟨0,by omega⟩)=c)
    (middleEdges : ∀ i : Fin t,colour (A i.castSucc) (W (order i.castSucc.succ))=c ∧
      colour (W (order i.castSucc.succ)) (A i.succ)=c)
    (length : D+2*(t+2)=2*m+1) : MonochromaticCycle (2*m+1) colour := by
  let witness := W ∘ order
  let anchor := fun i : Fin ((t+2)-1) => A ⟨i.val,by have := i.isLt;omega⟩
  have anchorsDistinct : Function.Injective anchor := by
    intro i j equal
    exact Fin.ext (congrArg (fun k : Fin (t+1) => k.val) (ai equal))
  have enter : ∀ i : Fin ((t+2)-1),
      colour (witness ⟨i.val,by omega⟩) (anchor i)=c := by
    intro i
    change colour (W (order ⟨i.val,by omega⟩)) (A ⟨i.val,by have := i.isLt;omega⟩)=c
    by_cases zero : i.val=0
    · have pos : (⟨i.val,by omega⟩ : Fin (t+2))=0 := Fin.ext zero
      have apos : (⟨i.val,by have := i.isLt;omega⟩ : Fin (t+1))=0 := Fin.ext zero
      rw [pos,apos]
      exact (firstEdges).2
    · let j : Fin t := ⟨i.val-1,by have := i.isLt;omega⟩
      have pos : (⟨i.val,by omega⟩ : Fin (t+2))=j.castSucc.succ := Fin.ext (by dsimp [j];omega)
      have apos : (⟨i.val,by have := i.isLt;omega⟩ : Fin (t+1))=j.succ := Fin.ext (by dsimp [j];omega)
      rw [pos,apos]
      exact (middleEdges j).2
  have leave : ∀ i : Fin ((t+2)-1),
      colour (anchor i) (witness ⟨i.val+1,by omega⟩)=c := by
    intro i
    change colour (A ⟨i.val,by have := i.isLt;omega⟩) (W (order ⟨i.val+1,by omega⟩))=c
    by_cases lastIndex : i.val=t
    · have pos : (⟨i.val+1,by omega⟩ : Fin (t+2))=Fin.last (t+1) := Fin.ext (by change i.val+1=t+1;omega)
      have apos : (⟨i.val,by have := i.isLt;omega⟩ : Fin (t+1))=Fin.last t := Fin.ext lastIndex
      rw [pos,apos]
      exact (lastEdges).1
    · let j : Fin t := ⟨i.val,by have := i.isLt;omega⟩
      have pos : (⟨i.val+1,by omega⟩ : Fin (t+2))=j.castSucc.succ := Fin.ext rfl
      have apos : (⟨i.val,by have := i.isLt;omega⟩ : Fin (t+1))=j.castSucc := Fin.ext rfl
      rw [pos,apos]
      exact (middleEdges j).1
  let chain : OddReturn.ReservedChain (fun x y => colour x y=c) (t+2) := {
    witness := witness
    anchor := anchor
    witnessesDistinct := wi.comp injective
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => wa (order i) _
    enter := enter
    leave := leave }
  have disjoint : ∀ i j,p.vertex i≠chain.path.vertex j := by
    intro i j
    change p.vertex i≠OddReturn.alternatingVertex witness anchor j
    unfold OddReturn.alternatingVertex
    split
    · exact pw i _
    · exact pa i _
  have exit : colour (p.vertex ⟨D,by omega⟩) (chain.path.vertex ⟨0,by omega⟩)=c := by
    rw [chain.first (by omega)]
    exact (firstEdges).1
  have back : colour (chain.path.vertex ⟨2*(t+2)-2,by omega⟩) (p.vertex ⟨0,by omega⟩)=c := by
    rw [chain.last (by omega)]
    exact (lastEdges).2
  have cycleLength : (D+1)+(2*(t+2)-1)=2*m+1 := by omega
  have finalIndex : (2*(t+2)-1)-1=2*(t+2)-2 := by omega
  rw [←cycleLength]
  exact OddReturn.closePaths colour c (by omega) (by omega) p chain.path disjoint exit
    (by simpa only [finalIndex] using back)

#print axioms Erdos556External.FanReturnCore.cycle_from_actual_order
end Erdos556External.FanReturnCore
