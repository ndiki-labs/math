module
import all EvenSeparatorInsertion
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Join two genuine paths within their supplied common physical support. -/
namespace Erdos556External.EvenPhysicalJoin

open RamseyC9 Finset EvenSeparatorInsertion
set_option autoImplicit false

theorem rim {n d e : Nat} (G : Graph n) (V : Finset (Fin n)) {a b : Fin n}
    (P : G.SimplePath d a b) (Q : G.SimplePath e b a)
    (pd : 1≤d) (pe : 1≤e)
    (pOn : ∀ i,P.vertex i∈V) (qOn : ∀ i,Q.vertex i∈V)
    (apart : ∀ i j,i.val<d → j.val<e → P.vertex i≠Q.vertex j) :
    Nonempty (RimIn G V (d+e)) := by
  let vertex (i : Fin (d+e)) : Fin n :=
    if early : i.val<d then P.vertex ⟨i.val,by omega⟩ else Q.vertex ⟨i.val-d,by have := i.isLt;omega⟩
  have distinct : Function.Injective vertex := by
    intro i j same
    have iRoom := i.isLt
    have jRoom := j.isLt
    by_cases pi : i.val<d <;> by_cases pj : j.val<d
    · simp only [vertex,dite_eq_left pi,dite_eq_left pj] at same
      exact Fin.ext (congrArg (fun k : Fin (d+1) => k.val) (P.injective same))
    · simp only [vertex,dite_eq_left pi,dite_eq_right pj] at same
      exact False.elim (apart ⟨i.val,by omega⟩ ⟨j.val-d,by have := j.isLt;omega⟩
        pi (by change j.val-d<e;omega) same)
    · simp only [vertex,dite_eq_right pi,dite_eq_left pj] at same
      exact False.elim (apart ⟨j.val,by omega⟩ ⟨i.val-d,by have := i.isLt;omega⟩
        pj (by change i.val-d<e;omega) same.symm)
    · simp only [vertex,dite_eq_right pi,dite_eq_right pj] at same
      have equal := congrArg (fun k : Fin (e+1) => k.val) (Q.injective same)
      change i.val-d=j.val-d at equal
      exact Fin.ext (by omega)
  have support (i : Fin (d+e)) : vertex i ∈ V := by
    unfold vertex
    split
    · exact pOn _
    · exact qOn _
  have links (i : Fin (d+e)) : G.Adj (vertex i) (vertex (cycleStep i 1)) := by
    have room := i.isLt
    by_cases after : i.val+1<d+e
    · have advance : cycleStep i 1=⟨i.val+1,after⟩ := Fin.ext (Nat.mod_eq_of_lt after)
      rw [advance]
      by_cases early : i.val<d
      · by_cases both : i.val+1<d
        · have step := P.consecutive ⟨i.val,early⟩
          change G.Adj (P.vertex ⟨i.val,by omega⟩) (P.vertex ⟨i.val+1,by omega⟩) at step
          simpa only [vertex,dite_eq_left early,dite_eq_left both] using step
        · have count : i.val+1=d := by omega
          have boundary : (⟨i.val+1,after⟩ : Fin (d+e))=⟨d,by omega⟩ := Fin.ext count
          rw [boundary]
          have step := P.consecutive ⟨i.val,early⟩
          have last : (⟨i.val+1,by omega⟩ : Fin (d+1))=Fin.last d := Fin.ext count
          change G.Adj (P.vertex ⟨i.val,by omega⟩) (P.vertex ⟨i.val+1,by omega⟩) at step
          rw [last,P.last] at step
          simpa only [vertex,dite_eq_left early,dite_eq_right (Nat.lt_irrefl d),Nat.sub_self,Q.first] using step
      · have start : ¬i.val+1<d := by omega
        have tail : i.val-d<e := by omega
        have inc : i.val+1-d=i.val-d+1 := by omega
        have step := Q.consecutive ⟨i.val-d,tail⟩
        change G.Adj (Q.vertex ⟨i.val-d,by omega⟩) (Q.vertex ⟨i.val-d+1,by omega⟩) at step
        simpa only [vertex,dite_eq_right early,dite_eq_right start,inc] using step
    have atEnd : i.val+1=d+e := by omega
    have wrap : cycleStep i 1=⟨0,by omega⟩ := Fin.ext (by
      change (i.val+1)%(d+e)=0
      rw [atEnd,Nat.mod_self])
    have late : ¬i.val<d := by omega
    have endIndex : i.val-d+1=e := by omega
    have tail : i.val-d<e := by omega
    have step := Q.consecutive ⟨i.val-d,tail⟩
    change G.Adj (Q.vertex ⟨i.val-d,by omega⟩) (Q.vertex ⟨i.val-d+1,by omega⟩) at step
    rw [show (⟨i.val-d+1,by omega⟩ : Fin (e+1))=Fin.last e from Fin.ext endIndex,Q.last] at step
    rw [wrap]
    simpa only [vertex,dite_eq_right late,dite_eq_left (show 0<d by omega),P.first] using step
  exact ⟨⟨⟨vertex,distinct⟩,support,links⟩⟩

#print axioms rim

end Erdos556External.EvenPhysicalJoin
