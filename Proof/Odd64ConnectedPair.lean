module
import all Odd70ClosurePaths

/-! Christian Hissibini, private. The two sides of a separation fill
the survivor set. If there is more room than the two minimum component
orders, the cut costs the product with one factor increased by one. -/
namespace Erdos556External.Odd64ConnectedPair

open SimpleGraph ActualCoreComponents
open scoped Classical
set_option autoImplicit false

theorem connected {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (stock : 2<Fintype.card V) (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (room : 2*(δ-1)<Fintype.card V-2) (deficit : Gᶜ.edgeSet.ncard<(δ-1)*δ)
    (D : Set V) (few : D.ncard≤2) : (G.induce Dᶜ).Connected := by
  classical
  rw [←coe_edgeFinset,Set.ncard_coe_finset] at deficit
  let H := G.induce Dᶜ
  have order := complement_order D
  have inhabited : Nonempty ↥(Dᶜ) := Fintype.card_pos_iff.mp (by omega)
  refine { preconnected := ?_, nonempty := inhabited }
  intro x y
  by_contra disconnected
  let A := (Finset.univ : Finset ↥(Dᶜ)).filter (fun u=>H.Reachable x u)
  let B := Finset.univ \ A
  have reachA {u : ↥(Dᶜ)} : u∈A → H.Reachable x u := fun m=>(Finset.mem_filter.mp m).2
  have notReachB {u : ↥(Dᶜ)} : u∈B → ¬H.Reachable x u :=
    fun m path=>(Finset.mem_sdiff.mp m).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,path⟩)
  have apart (u : ↥A) (v : ↥B) : u.val≠v.val := by
    intro same
    exact notReachB v.property (same ▸ reachA u.property)
  have missing (u : ↥A) (v : ↥B) : ¬G.Adj u.val.val v.val.val := by
    intro edge
    have physical : H.Adj u.val v.val := edge
    exact notReachB v.property ((reachA u.property).trans physical.reachable)
  let f : ↥A × ↥B → ↥Gᶜ.edgeFinset := fun (u,v) =>
    ⟨s(u.val.val,v.val.val),mem_edgeFinset.mpr
      ⟨fun h=>apart u v (Subtype.ext h),missing u v⟩⟩
  have injective : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨a,b⟩ same
    have pair : s(u.val.val,v.val.val)=s(a.val.val,b.val.val) := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp pair with ⟨left,right⟩ | ⟨swap,_⟩
    · exact Prod.ext (Subtype.ext (Subtype.ext left)) (Subtype.ext (Subtype.ext right))
    exact (apart u b (Subtype.ext swap)).elim
  have count := Fintype.card_le_of_injective f injective
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at count
  have floor (v : ↥(Dᶜ)) : δ-1≤(insert v (H.neighborFinset v)).card := by
    rw [Finset.card_insert_of_notMem (by simp),←Set.ncard_coe_finset,H.coe_neighborFinset]
    change δ-1≤Nat.card ↥(H.neighborSet v)+1
    rw [Nat.card_eq_fintype_card]
    change δ-1≤TwoPathExtension.degree H.Adj v+1
    have old := minimum v.val
    have lost := degree_after_deletion G D v
    change TwoPathExtension.degree G.Adj v.val≤TwoPathExtension.degree H.Adj v+D.ncard at lost
    omega
  have subA : insert x (H.neighborFinset x)⊆A := by
    intro u m
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp m with rfl|edge
    · exact Reachable.refl _
    exact ((H.mem_neighborFinset _ _).mp edge).reachable
  have subB : insert y (H.neighborFinset y)⊆B := by
    intro u m
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hm
    rcases Finset.mem_insert.mp m with rfl|edge
    · exact disconnected (reachA hm)
    exact disconnected ((reachA hm).trans (((H.mem_neighborFinset _ _).mp edge).symm.reachable))
  have aMin := (floor x).trans (Finset.card_le_card subA)
  have bMin := (floor y).trans (Finset.card_le_card subB)
  have total : A.card+B.card=Fintype.card ↥(Dᶜ) := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    exact Nat.add_sub_of_le (Finset.card_le_univ A)
  have strict : δ≤A.card ∨ δ≤B.card := by omega
  have bound : (δ-1)*δ≤A.card*B.card := by
    rcases strict with a|b
    · rw [Nat.mul_comm (δ-1) δ]
      exact Nat.mul_le_mul a bMin
    exact Nat.mul_le_mul aMin b
  exact (not_le_of_gt deficit) (bound.trans count)

#print axioms connected
end Erdos556External.Odd64ConnectedPair
