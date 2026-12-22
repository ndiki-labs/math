module
import all HamiltonConnectedDeficit
import all Erdos556External.ActualCoreComponents
import all Erdos556External.EdgeDeficitBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Relabel the physical shore of 54 vertices for closure, then transport
the prescribed Hamiltonian path and its support to the original graph. -/
namespace Erdos556External.C64HamiltonianShore

open RamseyC9 SimpleGraph Finset
open ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false

theorem path_a52 {n : Nat} (G : Graph n) (A : Finset (Fin n))
    (cardinality : A.card = 52) (minimum : ∀ x∈A, 23 ≤ G.degreeIn A.toList x)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn A.toList ≤ 244)
    (a b : Fin n) (onA : a ∈ A) (onB : b ∈ A) (different : a ≠ b) :
    ∃ P : G.SimplePath 51 a b, ∀ i, P.vertex i ∈ A := by
  classical
  let xs := A.toList
  let U := {x : Fin n // x∈xs}
  let H : SimpleGraph U := (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈xs}
  let D := EdgeDeficitBudget.missing G
  let J : SimpleGraph U := (InitialCoreConnectivity.actualGraph D).induce {x : Fin n | x∈xs}
  let : DecidableEq U := fun a b => Classical.propDecidable (a=b)
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  have compare (u v : U) : Hᶜ.Adj u v ↔ J.Adj u v := by
    change (u ≠ v ∧ ¬G.Adj u.val v.val) ↔ u.val ≠ v.val ∧ ¬G.Adj u.val v.val
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e),h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e),h.2⟩⟩
  have size : Fintype.card U = 52 :=
    (family_order xs A.nodup_toList).trans ((Finset.length_toList A).trans cardinality)
  have degree (u : U) : H.degree u = G.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have ref := family_degree G xs A.nodup_toList u
    refine Eq.trans ?_ ref
    exact Fintype.card_congr (Equiv.refl _)
  have degreeJ (u : U) : Hᶜ.degree u = D.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have ref := family_degree D xs A.nodup_toList u
    refine Eq.trans ?_ ref
    apply Fintype.card_congr
    exact ⟨fun v => ⟨v.val,(compare u v.val).mp v.property⟩,
      fun v => ⟨v.val,(compare u v.val).mpr v.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have count : 2*Hᶜ.edgeFinset.card = 2*D.edgeCountIn xs := by
    rw [←(Hᶜ).sum_degrees_eq_twice_card_edges]
    simp only [degreeJ]
    have changeType := Finset.sum_subtype (F := inferInstanceAs (Fintype U)) A (fun u : Fin n => show u∈A ↔ u∈xs by simp [xs])
      (D.degreeIn xs)
    rw [←changeType,←Finset.toList_toFinset A, List.sum_toFinset _ A.nodup_toList]
    exact D.degree_sum xs
  have input (u : U) : 23 ≤ H.degree u := by
    rw [degree]
    exact minimum u.val (Finset.mem_toList.mp u.property)
  have constraint (r : Nat) (lower : 23 ≤ r) (upper : 2*r ≤ Fintype.card U) :
      2*Hᶜ.edgeFinset.card < (Fintype.card U-1-r)*r := by
    rw [size] at upper
    rw [count,size]
    rcases (show r=23 ∨ r=24 ∨ r=25 ∨ r=26 by omega) with rfl|rfl|rfl|rfl <;>
      change D.edgeCountIn xs ≤ 244 at budget <;> omega
  let first : U := ⟨a,Finset.mem_toList.mpr onA⟩
  let last : U := ⟨b,Finset.mem_toList.mpr onB⟩
  have ends : first ≠ last := fun h => different (congrArg Subtype.val h)
  obtain ⟨W⟩ := HamiltonConnectedDeficit.prescribed H (by decide) (by omega) input constraint first last ends
  let labels : Fin 52 → Fin n := fun i => (W.vertex (Fin.cast size.symm i)).val
  have distinct : Function.Injective labels := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card U) => j.val) same)
  have firstAt : labels 0 = a := congrArg Subtype.val W.starts
  have lastAt : labels (Fin.last 51) = b := by
    have eq : Fin.cast size.symm (Fin.last 51) = ⟨Fintype.card U-1,by omega⟩ := Fin.ext (by simp;omega)
    unfold labels
    rw [eq,W.ends]
  have edges (i : Fin 51) : G.Adj (labels i.castSucc) (labels i.succ) := by
    have room : i.val+1<Fintype.card U := by have := i.isLt;omega
    have actual := W.edge i.val room
    change G.Adj (W.vertex ⟨i.val,by omega⟩).val (W.vertex ⟨i.val+1,room⟩).val at actual
    exact actual
  refine ⟨⟨labels,distinct,firstAt,lastAt,edges⟩,?_⟩
  intro i
  exact Finset.mem_toList.mp (W.vertex (Fin.cast size.symm i)).property

#print axioms path_a52

theorem path_a53 {n : Nat} (G : Graph n) (A : Finset (Fin n))
    (cardinality : A.card = 53) (minimum : ∀ x∈A, 23 ≤ G.degreeIn A.toList x)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn A.toList ≤ 300)
    (a b : Fin n) (onA : a ∈ A) (onB : b ∈ A) (different : a ≠ b) :
    ∃ P : G.SimplePath 52 a b, ∀ i, P.vertex i ∈ A := by
  classical
  let xs := A.toList
  let U := {x : Fin n // x∈xs}
  let H : SimpleGraph U := (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈xs}
  let D := EdgeDeficitBudget.missing G
  let J : SimpleGraph U := (InitialCoreConnectivity.actualGraph D).induce {x : Fin n | x∈xs}
  let : DecidableEq U := fun a b => Classical.propDecidable (a=b)
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  have compare (u v : U) : Hᶜ.Adj u v ↔ J.Adj u v := by
    change (u ≠ v ∧ ¬G.Adj u.val v.val) ↔ u.val ≠ v.val ∧ ¬G.Adj u.val v.val
    exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e),h.2⟩,
      fun h => ⟨fun e => h.1 (congrArg Subtype.val e),h.2⟩⟩
  have size : Fintype.card U = 53 :=
    (family_order xs A.nodup_toList).trans ((Finset.length_toList A).trans cardinality)
  have degree (u : U) : H.degree u = G.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have ref := family_degree G xs A.nodup_toList u
    refine Eq.trans ?_ ref
    exact Fintype.card_congr (Equiv.refl _)
  have degreeJ (u : U) : Hᶜ.degree u = D.degreeIn xs u.val := by
    rw [←card_neighborSet_eq_degree]
    have ref := family_degree D xs A.nodup_toList u
    refine Eq.trans ?_ ref
    apply Fintype.card_congr
    exact ⟨fun v => ⟨v.val,(compare u v.val).mp v.property⟩,
      fun v => ⟨v.val,(compare u v.val).mpr v.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have count : 2*Hᶜ.edgeFinset.card = 2*D.edgeCountIn xs := by
    rw [←(Hᶜ).sum_degrees_eq_twice_card_edges]
    simp only [degreeJ]
    have changeType := Finset.sum_subtype (F := inferInstanceAs (Fintype U)) A (fun u : Fin n => show u∈A ↔ u∈xs by simp [xs])
      (D.degreeIn xs)
    rw [←changeType,←Finset.toList_toFinset A, List.sum_toFinset _ A.nodup_toList]
    exact D.degree_sum xs
  have input (u : U) : 23 ≤ H.degree u := by
    rw [degree]
    exact minimum u.val (Finset.mem_toList.mp u.property)
  have constraint (r : Nat) (lower : 23 ≤ r) (upper : 2*r ≤ Fintype.card U) :
      2*Hᶜ.edgeFinset.card < (Fintype.card U-1-r)*r := by
    rw [size] at upper
    rw [count,size]
    rcases (show r=23 ∨ r=24 ∨ r=25 ∨ r=26 by omega) with rfl|rfl|rfl|rfl <;>
      change D.edgeCountIn xs ≤ 300 at budget <;> omega
  let first : U := ⟨a,Finset.mem_toList.mpr onA⟩
  let last : U := ⟨b,Finset.mem_toList.mpr onB⟩
  have ends : first ≠ last := fun h => different (congrArg Subtype.val h)
  obtain ⟨W⟩ := HamiltonConnectedDeficit.prescribed H (by decide) (by omega) input constraint first last ends
  let labels : Fin 53 → Fin n := fun i => (W.vertex (Fin.cast size.symm i)).val
  have distinct : Function.Injective labels := by
    intro i j eq
    have same := W.vertex.injective (Subtype.ext eq)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card U) => j.val) same)
  have firstAt : labels 0 = a := congrArg Subtype.val W.starts
  have lastAt : labels (Fin.last 52) = b := by
    have eq : Fin.cast size.symm (Fin.last 52) = ⟨Fintype.card U-1,by omega⟩ := Fin.ext (by simp;omega)
    unfold labels
    rw [eq,W.ends]
  have edges (i : Fin 52) : G.Adj (labels i.castSucc) (labels i.succ) := by
    have room : i.val+1<Fintype.card U := by have := i.isLt;omega
    have actual := W.edge i.val room
    change G.Adj (W.vertex ⟨i.val,by omega⟩).val (W.vertex ⟨i.val+1,room⟩).val at actual
    exact actual
  refine ⟨⟨labels,distinct,firstAt,lastAt,edges⟩,?_⟩
  intro i
  exact Finset.mem_toList.mp (W.vertex (Fin.cast size.symm i)).property

#print axioms path_a53

end Erdos556External.C64HamiltonianShore
