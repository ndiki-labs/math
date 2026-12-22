module
import all EvenSeparatorHamiltonian
import all HamiltonConnectedDeficit
import all Erdos556External.LayerRoutes

/-! A physical spanning path between prescribed endpoints, using the
historical missing-edge Hamilton closure. -/
namespace Erdos556External.C51DeficitHamiltonRoute

open Erdos556 OddWindows RamseyC9 SimpleGraph Finset LayerRoutes ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false

theorem between {n : Nat} (G : Graph n) (A : Finset (Fin n)) (enough : 3≤A.card)
    {δ : Nat} (positive : 1≤δ)
    (minDegree : ∀ x∈A,δ≤G.degreeIn A.toList x)
    (deficit : ∀ r,δ≤r → 2*r≤A.card →
      2*(EdgeDeficitBudget.missing G).edgeCountIn A.toList < (A.card-1-r)*r)
    (x y : Fin n) (xA : x∈A) (yA : y∈A) (xy : x≠y) :
    Nonempty (Route G.Adj A.toList (A.card-1) x y) := by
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
  have apart : a≠b := fun eq => xy (congrArg Subtype.val eq)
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
  have count' : A.card-1+1=Fintype.card U := by omega
  let label (i : Fin (A.card-1+1)) : Fin n := (P.vertex (Fin.cast count' i)).val
  have injective : Function.Injective label := fun _ _ same =>
    Fin.cast_injective _ (P.vertex.injective (Subtype.ext same))
  let path : Path G.Adj (A.card-1+1) :=
    ⟨label,injective,fun i => P.edge i.val (by have h := i.isLt;omega)⟩
  have first : path.vertex ⟨0,by omega⟩=x := congrArg Subtype.val P.starts
  have last : path.vertex ⟨A.card-1,by omega⟩=y := by
    change (P.vertex ⟨A.card-1,by omega⟩).val=y
    have idx : (⟨A.card-1,by omega⟩ : Fin (Fintype.card U))=
        ⟨Fintype.card U-1,by omega⟩ := Fin.ext (by change A.card-1=Fintype.card U-1; rw [size])
    rw [idx]
    exact congrArg Subtype.val P.ends
  exact ⟨⟨path,first,last,fun i => (P.vertex (Fin.cast count' i)).property⟩⟩

#print axioms between
end Erdos556External.C51DeficitHamiltonRoute
