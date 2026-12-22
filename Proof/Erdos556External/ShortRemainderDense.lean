module
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.HamiltonConnectedOre
import all Erdos556External.ActualCoreComponents

/-! Christian Hissibini, private. In a remainder of order 2m+1
with few missing edges, removing a maximum-deficit vertex gives the
degree sums used by Ore, and common neighbours, on the real remainder. -/
namespace Erdos556External.ShortRemainderDense

open RamseyC9 SimpleGraph EdgeDeficitBudget
open scoped Classical
set_option autoImplicit false

theorem remove_maximum_deficit {N m : Nat} (G : Graph N) (xs : List (Fin N))
    (distinct : xs.Nodup) (length : xs.length=2*m+1)
    (few : (missing G).edgeCountIn xs≤3*m-8) (large : 6≤m) :
    ∃ z∈xs,∀ a∈xs.erase z,∀ b∈xs.erase z,a≠b →
      2*m+1≤G.degreeIn (xs.erase z) a+G.degreeIn (xs.erase z) b := by
  classical
  let D := missing G
  let misses := xs.toFinset.image (D.degreeIn xs)
  obtain ⟨initial,inside⟩ := List.exists_mem_of_ne_nil xs (by
    intro empty
    simp [empty] at length)
  have any : misses.Nonempty :=
    ⟨D.degreeIn xs initial,Finset.mem_image.mpr ⟨initial,List.mem_toFinset.mpr inside,rfl⟩⟩
  obtain ⟨z,zIn,zAt⟩ := Finset.mem_image.mp (misses.max'_mem any)
  have zMem : z∈xs := List.mem_toFinset.mp zIn
  refine ⟨z,zMem,?_⟩
  let rest := xs.erase z
  have nodup : rest.Nodup := distinct.erase z
  have order : rest.length=2*m := by
    dsimp only [rest]
    rw [List.length_erase_of_mem zMem,length]
    omega
  have ge (w : Fin N) (hw : w∈xs) : D.degreeIn xs w≤D.degreeIn xs z := by
    rw [zAt]
    exact misses.le_max' _ (Finset.mem_image.mpr ⟨w,List.mem_toFinset.mpr hw,rfl⟩)
  have complete (w : Fin N) (hw : w∈rest) :
      G.degreeIn rest w+D.degreeIn rest w=2*m-1 := by
    rw [degrees_partition G rest w,DominantColourDensity.distinct_other_count rest nodup w hw,order]
  have increase (w : Fin N) : D.degreeIn rest w≤D.degreeIn xs w :=
    (List.erase_sublist (a := z) (l := xs)).countP_le
  intro a ha b hb unequal
  have aFacts := distinct.mem_erase_iff.mp ha
  have bFacts := distinct.mem_erase_iff.mp hb
  have aggregate := three_rows D xs distinct aFacts.2 bFacts.2 zMem unequal aFacts.1 bFacts.1
  have cap : D.edgeCountIn xs≤3*m-8 := few
  have topA := ge a aFacts.2
  have topB := ge b bFacts.2
  have degA := complete a ha
  have degB := complete b hb
  have restA := increase a
  have restB := increase b
  have budget : D.degreeIn rest a+D.degreeIn rest b≤2*m-3 := by omega
  change 2*m+1≤G.degreeIn rest a+G.degreeIn rest b
  omega

abbrev View {N : Nat} (G : Graph N) (xs : List (Fin N)) : SimpleGraph {v : Fin N // v∈xs} :=
  (InitialCoreConnectivity.actualGraph G).induce {v | v∈xs}

theorem paths_and_common {N m : Nat} (G : Graph N) (xs : List (Fin N))
    (distinct : xs.Nodup) (length : xs.length=2*m)
    (rows : ∀ a∈xs,∀ b∈xs,a≠b → 2*m+1≤G.degreeIn xs a+G.degreeIn xs b)
    (large : 2≤m) :
    ∃ size : 2≤Fintype.card {v : Fin N // v∈xs},
      ∀ a b : {v : Fin N // v∈xs},a≠b →
        Nonempty (HamiltonConnectedOre.HamiltonOrder (View G xs) a b size) ∧
          ∃ z : {v : Fin N // v∈xs},(View G xs).Adj a z ∧ (View G xs).Adj b z := by
  classical
  let V := {v : Fin N // v∈xs}
  let H := View G xs
  have n : Fintype.card V=2*m := (ActualCoreComponents.family_order xs distinct).trans length
  have size : 2≤Fintype.card V := by omega
  have degree (v : V) : H.degree v=G.degreeIn xs v.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (ActualCoreComponents.family_degree G xs distinct v)
    apply Fintype.card_congr
    exact ⟨fun w => ⟨w.val,w.property⟩,fun w => ⟨w.val,w.property⟩,fun _ => rfl,fun _ => rfl⟩
  have ore (a b : V) (ab : a≠b) : Fintype.card V+1≤H.degree a+H.degree b := by
    rw [degree,degree,n]
    exact rows a.val a.property b.val b.property (fun same => ab (Subtype.ext same))
  refine ⟨size,?_⟩
  intro a b ab
  refine ⟨HamiltonConnectedOre.prescribed H size a b ab (fun x y unequal _ => ore x y unequal),?_⟩
  have count := ore a b ab
  rw [n,←H.card_neighborFinset_eq_degree,←H.card_neighborFinset_eq_degree] at count
  have exactOrder : Nat.card V=2*m := (Nat.card_eq_fintype_card (α:=V)).trans n
  have universeCount : (Finset.univ : Finset V).card=2*m := by
    rw [Finset.card_univ,←Nat.card_eq_fintype_card]
    exact exactOrder
  obtain ⟨z,hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := Finset.univ) (t := H.neighborFinset a) (u := H.neighborFinset b)
    (Finset.subset_univ _) (Finset.subset_univ _) (by rw [universeCount];omega)
  exact ⟨z,(H.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1,
    (H.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).2⟩

#print axioms remove_maximum_deficit
#print axioms paths_and_common

end Erdos556External.ShortRemainderDense
