module
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.ShortRemainderDense
import all Erdos556External.SelectedDegreeBudget

/-! Christian Hissibini, private. Count the exceptional vertices in
the actual remainder. The chosen subgraph loses a single vertex.
Its Hamilton orders may use all retained vertices. A two-edge route
between good ends uses a common neighbour in the original subgraph. -/
namespace Erdos556External.LowDeficitRemainder

open RamseyC9 SimpleGraph EdgeDeficitBudget ShortRemainderDense
set_option autoImplicit false

def bad {N : Nat} (G : Graph N) (m : Nat) (xs : List (Fin N)) (v : Fin N) : Prop :=
  m-1≤(missing G).degreeIn xs v

noncomputable instance {N : Nat} (G : Graph N) (m : Nat) (xs : List (Fin N)) (v : Fin N) :
    Decidable (bad G m xs v) :=
  Nat.decLe (m-1) ((missing G).degreeIn xs v)

private theorem selected_weight {V : Type} (xs : List V) (f : V→Nat) (k : Nat) :
    k*(xs.filter (fun v=>decide (k≤f v))).length≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases takes : k≤f x
    · simp only [List.filter_cons,decide_eq_true takes,ite_true,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · simp only [List.filter_cons,decide_eq_false_iff_not.mpr takes,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons]
      omega

theorem remove_one {N m : Nat} (G : Graph N) (xs : List (Fin N))
    (once : xs.Nodup) (length : xs.length=2*m+1) (large : 15≤m)
    (few : (missing G).edgeCountIn xs≤4*m-24) :
    ∃ z∈xs,let ys := xs.erase z
      (∀ x∈ys,11≤G.degreeIn ys x) ∧
      (ys.filter (fun v=>decide (bad G m ys v))).length≤7 := by
  classical
  let D := missing G
  let defects := xs.toFinset.image (D.degreeIn xs)
  obtain ⟨sample,inList⟩ := List.exists_mem_of_ne_nil xs (by
    intro empty
    simp [empty] at length)
  have hasDefect : defects.Nonempty :=
    ⟨D.degreeIn xs sample,Finset.mem_image.mpr ⟨sample,List.mem_toFinset.mpr inList,rfl⟩⟩
  obtain ⟨z,zIn,zAt⟩ := Finset.mem_image.mp (defects.max'_mem hasDefect)
  have member : z∈xs := List.mem_toFinset.mp zIn
  let ys := xs.erase z
  refine ⟨z,member,?_⟩
  change (∀ x∈ys,11≤G.degreeIn ys x) ∧ (ys.filter (fun v=>decide (bad G m ys v))).length≤7
  constructor
  · intro x hx
    have xData : x≠z ∧ x∈xs := (once.mem_erase_iff).mp hx
    have weakness : D.degreeIn xs x≤D.degreeIn xs z := by
      rw [zAt]
      exact defects.le_max' _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr xData.2,rfl⟩)
    have both := SelectedDegreeBudget.list_rows D xs [x,z] once (by simp [xData.1]) (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact xData.2
      exact member)
    change D.degreeIn xs x+D.degreeIn xs z≤D.edgeCountIn xs+1 at both
    have total := degrees_partition G ys x
    have cardinal : ys.length=2*m := by
      dsimp only [ys]
      rw [List.length_erase_of_mem member,length]
      omega
    rw [DominantColourDensity.distinct_other_count ys (once.erase z) x hx,cardinal] at total
    change G.degreeIn ys x+D.degreeIn ys x=2*m-1 at total
    have erased : D.degreeIn ys x≤D.degreeIn xs x :=
      (List.erase_sublist (a := z) (l := xs)).countP_le
    change D.edgeCountIn xs≤4*m-24 at few
    omega
  have weighted := selected_weight ys (D.degreeIn ys) (m-1)
  have total := D.degree_sum ys
  have missingCap := sublist_edges D (List.erase_sublist (a := z) (l := xs))
  change D.edgeCountIn ys≤D.edgeCountIn xs at missingCap
  change D.edgeCountIn xs≤4*m-24 at few
  by_contra! tooMany
  change 7<(ys.filter (fun v=>decide (m-1≤D.degreeIn ys v))).length at tooMany
  have atLeast := Nat.mul_le_mul_left (m-1) (show 8≤_ from tooMany)
  omega

theorem prescribed_good {N m : Nat} (G : Graph N) (ys : List (Fin N))
    (once : ys.Nodup) (size : ys.length=2*m) (large : 15≤m)
    (minimum : ∀ x∈ys,11≤G.degreeIn ys x)
    (few : (ys.filter (fun v=>decide (bad G m ys v))).length≤7) :
    ∃ room : 2≤Fintype.card {v : Fin N // v∈ys},
      ∀ a b : {v : Fin N // v∈ys},a≠b → ¬bad G m ys a.val → ¬bad G m ys b.val →
        Nonempty (HamiltonConnectedOre.HamiltonOrder (View G ys) a b room) ∧
          ∃ z : {v : Fin N // v∈ys},(View G ys).Adj a z ∧ (View G ys).Adj b z := by
  classical
  let V := {v : Fin N // v∈ys}
  let H := View G ys
  let good : Finset V := Finset.univ.filter (fun v=>¬bad G m ys v.val)
  let exceptional : Finset V := Finset.univ.filter (fun v=>bad G m ys v.val)
  let value : V ↪ Fin N := ⟨Subtype.val,fun _ _ same=>Subtype.ext same⟩
  have partition : good∪exceptional=Finset.univ := by
    ext x
    simp only [good,exceptional,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact or_comm.mp (em _)
  have noOverlap : good∩exceptional=∅ := by
    ext x
    simp [good,exceptional]
  have mapped : exceptional.map value=(ys.filter (fun v=>decide (bad G m ys v))).toFinset := by
    ext x
    simp only [exceptional,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨v,defect,same⟩
      change v.val=x at same
      exact ⟨same ▸ v.property,same ▸ defect⟩
    · rintro ⟨member,defect⟩
      exact ⟨⟨x,member⟩,defect,rfl⟩
  have exceptionalSize := congrArg Finset.card mapped
  rw [Finset.card_map,List.toFinset_card_of_nodup (once.filter _)] at exceptionalSize
  have cardSum := Finset.card_union_add_card_inter good exceptional
  rw [partition,noOverlap,Finset.card_univ,Finset.card_empty,Nat.add_zero] at cardSum
  have many : Fintype.card V≤good.card+7 := by omega
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order ys once).trans size
  have degree (v : V) : H.degree v=G.degreeIn ys v.val := by
    have native := ActualCoreComponents.family_degree G ys once v
    unfold TwoPathExtension.degree at native
    rw [←H.card_neighborSet_eq_degree]
    refine Eq.trans ?_ native
    exact Fintype.card_congr (Equiv.refl _)
  have minH (v : V) : 11≤H.degree v := by
    rw [degree]
    exact minimum v.val v.property
  have high (v : V) (member : v∈good) : Fintype.card V+2≤2*H.degree v := by
    have small : ¬bad G m ys v.val := (Finset.mem_filter.mp member).2
    unfold bad at small
    have total := degrees_partition G ys v.val
    rw [DominantColourDensity.distinct_other_count ys once v.val v.property,size] at total
    rw [order,degree]
    omega
  have sizeH : 15≤Fintype.card V := by omega
  obtain ⟨room,recruit⟩ := HamiltonConnectedClosure.from_good_vertices H good sizeH many minH high
  refine ⟨room,?_⟩
  intro a b different lowA lowB
  obtain ⟨path,common⟩ := recruit a b different
  refine ⟨path,common ?_ ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowA⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowB⟩

#print axioms remove_one
#print axioms prescribed_good

end Erdos556External.LowDeficitRemainder
