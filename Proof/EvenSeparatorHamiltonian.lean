module

import all EvenSeparatorInsertion
import all Erdos556External.HamiltonConnectedOre
import all Erdos556External.ActualCoreComponents
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Pick a physical spanning rim that includes one prescribed real edge. -/
namespace Erdos556External.EvenSeparatorHamiltonian

open RamseyC9 SimpleGraph Finset EvenSeparatorInsertion
open ActualCoreComponents
set_option autoImplicit false

theorem through_edge {n : Nat} (G : Graph n) (A : Finset (Fin n)) (enough : 3≤A.card)
    (ore : ∀ x∈A,∀ y∈A,x≠y → ¬G.Adj x y →
      A.card+1≤G.degreeIn A.toList x+G.degreeIn A.toList y)
    (x y : Fin n) (xA : x∈A) (yA : y∈A) (xy : G.Adj x y) :
    ∃ R : RimIn G A A.card,∃ i : Fin A.card,
      R.vertices i=y ∧ R.vertices (cycleStep i 1)=x := by
  classical
  let xs := A.toList
  let U := {a : Fin n // a∈xs}
  let H : SimpleGraph U := (InitialCoreConnectivity.actualGraph G).induce {a : Fin n | a∈xs}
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
  have ownOre (u v : U) (unequal : u≠v) (none : ¬H.Adj u v) :
      Fintype.card U+1≤H.degree u+H.degree v := by
    rw [size,degree,degree]
    exact ore u.val (mem_toList.mp u.property) v.val (mem_toList.mp v.property)
      (fun e=>unequal (Subtype.ext e))
      (fun e=>none e)
  obtain ⟨P⟩ := @HamiltonConnectedOre.prescribed U _ H room a b apart ownOre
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

theorem minimum_ore {n : Nat} (G : Graph n) (A : Finset (Fin n)) {delta : Nat}
    (enough : A.card+1≤2*delta) (minimum : ∀ x∈A,delta≤G.degreeIn A.toList x) :
    ∀ x∈A,∀ y∈A,x≠y → ¬G.Adj x y →
      A.card+1≤G.degreeIn A.toList x+G.degreeIn A.toList y := by
  intro x hx y hy _ _
  have fx := minimum x hx
  have fy := minimum y hy
  omega

theorem deficit_ore {n : Nat} (G : Graph n) (A : Finset (Fin n))
    (few : (EdgeDeficitBudget.missing G).edgeCountIn A.toList+4≤A.card) :
    ∀ x∈A,∀ y∈A,x≠y → ¬G.Adj x y →
      A.card+1≤G.degreeIn A.toList x+G.degreeIn A.toList y := by
  intro x hx y hy ne _
  let D := EdgeDeficitBudget.missing G
  have hx' : x∈A.toList := mem_toList.mpr hx
  have hy' : y∈A.toList := mem_toList.mpr hy
  have cover (w : Fin n) (hw : w∈([x,y] : List (Fin n))) : w∈A.toList := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact hx'
    exact hy'
  have W := SelectedDegreeBudget.list_rows D A.toList [x,y] A.nodup_toList (by simp [ne]) cover
  change D.degreeIn A.toList x+D.degreeIn A.toList y≤D.edgeCountIn A.toList+1 at W
  have partX := EdgeDeficitBudget.degrees_partition G A.toList x
  have partY := EdgeDeficitBudget.degrees_partition G A.toList y
  rw [DominantColourDensity.distinct_other_count A.toList A.nodup_toList x hx',Finset.length_toList] at partX
  rw [DominantColourDensity.distinct_other_count A.toList A.nodup_toList y hy',Finset.length_toList] at partY
  change D.edgeCountIn A.toList+4≤A.card at few
  change G.degreeIn A.toList x+D.degreeIn A.toList x=A.card-1 at partX
  change G.degreeIn A.toList y+D.degreeIn A.toList y=A.card-1 at partY
  omega

#print axioms through_edge
#print axioms deficit_ore
end Erdos556External.EvenSeparatorHamiltonian
