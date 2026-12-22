module
import all Erdos556External.LowDeficitAttachments
import all Odd36DeficitHamilton

namespace Erdos556External.Odd36GoodRoutes
open Erdos556 RamseyC9 SimpleGraph EdgeDeficitBudget LowDeficitRemainder ShortRemainderDense
open BipartiteLayerTransport LayerRoutes Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false

theorem prescribed_good {N m : Nat} (G : Graph N) (ys : List (Fin N))
    (once : ys.Nodup) (size : ys.length=2*m) (fixed : m=36)
    (minimum : ∀ x∈ys,3≤G.degreeIn ys x)
    (budget : (missing G).edgeCountIn ys≤101) :
    ∃ room : 2≤Fintype.card {v : Fin N // v∈ys},
      ∀ a b : {v : Fin N // v∈ys},a≠b → ¬bad G m ys a.val → ¬bad G m ys b.val →
        Nonempty (HamiltonConnectedOre.HamiltonOrder (View G ys) a b room) ∧
          ∃ z : {v : Fin N // v∈ys},(View G ys).Adj a z ∧ (View G ys).Adj b z := by
  classical
  let V := {v : Fin N // v∈ys}
  let H := View G ys
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order ys once).trans size
  have degree (v : V) : H.degree v=G.degreeIn ys v.val := by
    have native := ActualCoreComponents.family_degree G ys once v
    unfold TwoPathExtension.degree at native
    rw [←H.card_neighborSet_eq_degree]
    refine Eq.trans ?_ native
    exact Fintype.card_congr (Equiv.refl _)
  have high (v : V) (small : ¬bad G m ys v.val) : Fintype.card V+2≤2*H.degree v := by
    unfold bad at small
    have total := degrees_partition G ys v.val
    rw [DominantColourDensity.distinct_other_count ys once v.val v.property,size] at total
    rw [order,degree]
    omega
  obtain ⟨room,recruit⟩ := Odd36DeficitHamilton.view_orders G ys once (by omega) (by omega)
    minimum budget
  refine ⟨room,?_⟩
  intro a b different lowA lowB
  refine ⟨recruit a b different,?_⟩
  have aHigh := high a lowA
  have bHigh := high b lowB
  have sum : Fintype.card V<H.degree a+H.degree b := by omega
  rw [←H.card_neighborFinset_eq_degree,←H.card_neighborFinset_eq_degree] at sum
  obtain ⟨z,hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s:=Finset.univ) (t:=H.neighborFinset a) (u:=H.neighborFinset b)
    (Finset.subset_univ _) (Finset.subset_univ _) (by rw [Finset.card_univ];exact sum)
  exact ⟨z,(H.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1,
    (H.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).2⟩

theorem physical_good {N m : Nat} (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (length : xs.length=2*m)
    (fixed : m=36)
    (minimum : ∀ a∈xs,3≤(colourGraph colour symmetric c).degreeIn xs a)
    (budget : (missing (colourGraph colour symmetric c)).edgeCountIn xs≤101) :
    ∀ x∈xs,∀ y∈xs,x≠y → ¬bad (colourGraph colour symmetric c) m xs x →
      ¬bad (colourGraph colour symmetric c) m xs y →
      Nonempty (Route (fun a b => colour a b=c) xs (2*m-1) x y) ∧
        ∃ z∈xs,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y := by
  classical
  let V := {v : Fin N // v∈xs}
  obtain ⟨size,ore⟩ := prescribed_good
    (colourGraph colour symmetric c) xs distinct length fixed minimum budget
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
end Erdos556External.Odd36GoodRoutes
