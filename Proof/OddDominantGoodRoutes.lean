module
import all Erdos556External.LowDeficitAttachments
import all OddDominantClosure

namespace Erdos556External.OddDominantGoodRoutes
open Erdos556 RamseyC9 SimpleGraph EdgeDeficitBudget LowDeficitRemainder ShortRemainderDense
open BipartiteLayerTransport LayerRoutes Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false

theorem prescribed_good {N m : Nat} (G : Graph N) (ys : List (Fin N))
    (once : ys.Nodup) (size : ys.length=2*m) (large : 15≤m)
    (minimum : ∀ x∈ys,4≤G.degreeIn ys x)
    (few : (ys.filter (fun v=>decide (bad G m ys v))).length≤2) :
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
  have many : Fintype.card V≤good.card+2 := by omega
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order ys once).trans size
  have degree (v : V) : H.degree v=G.degreeIn ys v.val := by
    have native := ActualCoreComponents.family_degree G ys once v
    unfold TwoPathExtension.degree at native
    rw [←H.card_neighborSet_eq_degree]
    refine Eq.trans ?_ native
    exact Fintype.card_congr (Equiv.refl _)
  have minH (v : V) : 4≤H.degree v := by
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
  obtain ⟨room,recruit⟩ := OddDominantClosure.from_good_vertices H good sizeH many minH high
  refine ⟨room,?_⟩
  intro a b different lowA lowB
  obtain ⟨path,common⟩ := recruit a b different
  refine ⟨path,common ?_ ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowA⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowB⟩

theorem physical_good {N m : Nat} (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (length : xs.length=2*m)
    (large : 15≤m)
    (minimum : ∀ a∈xs,4≤(colourGraph colour symmetric c).degreeIn xs a)
    (few : (xs.filter (fun v=>decide (bad (colourGraph colour symmetric c) m xs v))).length≤2) :
    ∀ x∈xs,∀ y∈xs,x≠y → ¬bad (colourGraph colour symmetric c) m xs x →
      ¬bad (colourGraph colour symmetric c) m xs y →
      Nonempty (Route (fun a b => colour a b=c) xs (2*m-1) x y) ∧
        ∃ z∈xs,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y := by
  classical
  let V := {v : Fin N // v∈xs}
  obtain ⟨size,ore⟩ := prescribed_good
    (colourGraph colour symmetric c) xs distinct length large minimum few
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order xs distinct).trans length
  intro x hx y hy different lowX lowY
  let a : V := ⟨x,hx⟩
  let b : V := ⟨y,hy⟩
  obtain ⟨⟨P⟩,z,xa,ya⟩ := ore a b (fun same => different (congrArg Subtype.val same)) lowX lowY
  let label : Fin ((2*m-1)+1) → Fin (Fintype.card V) := fun i => ⟨i.val,by have := i.isLt;omega⟩
  have injective : Function.Injective label :=
    fun _ _ same => Fin.ext (congrArg (fun k : Fin (Fintype.card V) => k.val) same)
  refine ⟨⟨{
    path := {
      vertex := fun i => (P.vertex (label i)).val
      injective := fun _ _ same => injective (P.vertex.injective (Subtype.ext same))
      step := by
        intro i
        have bound : i.val<2*m-1 := i.isLt
        let next : Fin ((2*m-1)+1) := ⟨i.val+1,Nat.succ_lt_succ bound⟩
        exact (P.edge i.val (label next).isLt).2 }
    starts := congrArg Subtype.val P.starts
    ends := by
      change (P.vertex (label ⟨2*m-1,by omega⟩)).val=y
      have lastLabel : label ⟨2*m-1,by omega⟩=⟨Fintype.card V-1,by omega⟩ := by
        apply Fin.ext
        change 2*m-1=Fintype.card V-1
        omega
      rw [lastLabel]
      exact congrArg Subtype.val P.ends
    inside := fun i => (P.vertex (label i)).property }⟩,
    z.val,z.property,xa.2,ya.2,xa.1.symm,ya.1.symm⟩

#print axioms physical_good
end Erdos556External.OddDominantGoodRoutes
