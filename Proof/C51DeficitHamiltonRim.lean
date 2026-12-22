module
import all EvenSeparatorHamiltonian
import all HamiltonConnectedDeficit

/-! A physical spanning rim through a prescribed edge, using the
historical missing-edge Hamilton closure. -/
namespace Erdos556External.C51DeficitHamiltonRim

open RamseyC9 SimpleGraph Finset EvenSeparatorInsertion ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false

theorem through_edge {n : Nat} (G : Graph n) (A : Finset (Fin n)) (enough : 3≤A.card)
    {δ : Nat} (positive : 1≤δ)
    (minDegree : ∀ x∈A,δ≤G.degreeIn A.toList x)
    (deficit : ∀ r,δ≤r → 2*r≤A.card →
      2*(EdgeDeficitBudget.missing G).edgeCountIn A.toList < (A.card-1-r)*r)
    (x y : Fin n) (xA : x∈A) (yA : y∈A) (xy : G.Adj x y) :
    ∃ R : RimIn G A A.card,∃ i : Fin A.card,
      R.vertices i=y ∧ R.vertices (cycleStep i 1)=x := by
  classical
  let xs := A.toList
  let U := {a : Fin n // a∈xs}
  let H : SimpleGraph U := (InitialCoreConnectivity.actualGraph G).induce {a : Fin n | a∈xs}
  let : DecidableEq U := fun a b => Classical.propDecidable (a=b)
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  have size : Fintype.card U=A.card :=
    (family_order xs A.nodup_toList).trans (Finset.length_toList A)
  let a : U := ⟨x,mem_toList.mpr xA⟩
  let b : U := ⟨y,mem_toList.mpr yA⟩
  have apart : a≠b := by
    intro e
    have eq : x=y := congrArg Subtype.val e
    exact G.loopless x (eq.symm ▸ xy)
  have room : 2≤Fintype.card U := by omega
  have degree (u : U) : H.degree u=G.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have reference := family_degree G xs A.nodup_toList u
    refine Eq.trans ?_ reference
    exact Fintype.card_congr (Equiv.refl _)
  let D := EdgeDeficitBudget.missing G
  let J : SimpleGraph U := (InitialCoreConnectivity.actualGraph D).induce {x : Fin n | x∈xs}
  have compare (u v : U) : Hᶜ.Adj u v ↔ J.Adj u v := by
    change (u≠v ∧ ¬G.Adj u.val v.val) ↔ u.val≠v.val ∧ ¬G.Adj u.val v.val
    exact ⟨fun h=>⟨fun e=>h.1 (Subtype.ext e),h.2⟩,
      fun h=>⟨fun e=>h.1 (congrArg Subtype.val e),h.2⟩⟩
  have degreeJ (u : U) : Hᶜ.degree u=D.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (family_degree D xs A.nodup_toList u)
    apply Fintype.card_congr
    exact ⟨fun v=>⟨v.val,(compare u v.val).mp v.property⟩,
      fun v=>⟨v.val,(compare u v.val).mpr v.property⟩,fun _=>rfl,fun _=>rfl⟩
  have count : 2*Hᶜ.edgeFinset.card=2*D.edgeCountIn xs := by
    rw [←(Hᶜ).sum_degrees_eq_twice_card_edges]
    simp only [degreeJ]
    have changeType := Finset.sum_subtype (F := inferInstanceAs (Fintype U)) xs.toFinset
      (fun u : Fin n=>List.mem_toFinset) (D.degreeIn xs)
    rw [←changeType,List.sum_toFinset _ A.nodup_toList]
    exact D.degree_sum xs
  have minimum (u : U) : δ≤H.degree u := by
    rw [degree]
    exact minDegree u.val (mem_toList.mp u.property)
  have budget (r : Nat) (lo : δ≤r) (hi : 2*r≤Fintype.card U) :
      2*Hᶜ.edgeFinset.card<(Fintype.card U-1-r)*r := by
    rw [count,size]
    exact deficit r lo (size ▸ hi)
  obtain ⟨P⟩ := @HamiltonConnectedDeficit.prescribed U _ H δ positive room minimum budget a b apart
  let label : Fin (Fintype.card U)↪Fin n :=
    P.vertex.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have on (i : Fin (Fintype.card U)) : label i∈A := mem_toList.mp (P.vertex i).property
  let first : Fin (Fintype.card U) := ⟨0,by omega⟩
  let last : Fin (Fintype.card U) := ⟨Fintype.card U-1,by omega⟩
  have firstAt : label first=x := congrArg Subtype.val P.starts
  have lastAt : label last=y := congrArg Subtype.val P.ends
  have wrap : cycleStep last 1=first := Fin.ext (by
    change (Fintype.card U-1+1) % Fintype.card U = 0
    rw [show Fintype.card U-1+1=Fintype.card U by omega,Nat.mod_self])
  have links (i : Fin (Fintype.card U)) : G.Adj (label i) (label (cycleStep i 1)) := by
    by_cases room : i.val+1<Fintype.card U
    · have next : cycleStep i 1=⟨i.val+1,room⟩ := Fin.ext (Nat.mod_eq_of_lt room)
      rw [next]
      exact P.edge i.val room
    have eq : i=last := Fin.ext (by have := i.isLt;change i.val=Fintype.card U-1;omega)
    rw [eq,wrap,lastAt,firstAt]
    exact G.symmetric xy
  have found : ∃ R : RimIn G A (Fintype.card U),∃ i : Fin (Fintype.card U),
      R.vertices i=y ∧ R.vertices (cycleStep i 1)=x :=
    ⟨⟨label,on,links⟩,last,lastAt,by rw [wrap,firstAt]⟩
  exact size ▸ found

#print axioms through_edge
end Erdos556External.C51DeficitHamiltonRim
