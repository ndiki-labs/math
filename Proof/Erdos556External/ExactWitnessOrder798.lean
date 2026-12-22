module
import all Erdos556External.PrescribedSuborder

/-! Private #556, Christian Hissibini.
r85 recruitment: a supplied three-connected codegree306 graph on the
low-band witness family now yields exactly m distinct real witnesses,
between two prescribed members. The full anchor cut remains unchanged.
The structural core216 matches the source bound.
The weak-transition budget, parity edge and recruitment contradiction
remain separate obligations.
-/
namespace Erdos556External.ExactWitnessOrder798

open SimpleGraph Erdos556 Erdos556.LowBandStructure798
open Erdos556.CommonNeighbourPools Erdos556.ReserveWindow798
open scoped Classical
universe u v

theorem chainMap {V : Type u} {W : Type v} {edge : V → V → Prop}
    {edge' : W → W → Prop} (f : V → W)
    (preserves : ∀ x y, edge x y → edge' (f x) (f y))
    {xs : List V} (chain : Erdos556Splices.Chain edge xs) :
    Erdos556Splices.Chain edge' (xs.map f) := by
  induction chain with
  | nil => exact .nil
  | single x => exact .single _
  | @cons x y tail xy _ ih => exact .cons (preserves x y xy) ih

theorem exists_exact_order {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Erdos556Splices.Chain (Strong vertices colour c 306) order ∧
      order.length=m ∧ order ⊆ family ∧ order.head?=some u ∧ order.getLast?=some v := by
  classical
  let G := WitnessHamilton798.codegreeGraph vertices colour c 306
  let H : SimpleGraph {v : Fin N // v ∈ family} := G.induce {v | v ∈ family}
  have deletion := FiniteCutBridge.connectedAfterTwo_onFamily G family distinct connected
  have independent := WitnessHamilton798.independenceTwo m lower upper vertices family colour c band cutOrder
  have count : Fintype.card {v : Fin N // v ∈ family}=family.length := by
    let equivalence : {v : Fin N // v ∈ family} ≃ {v : Fin N // v ∈ family.toFinset} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    have cardinal := Fintype.card_congr equivalence
    rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct] at cardinal
    exact cardinal
  have enoughCarrier : m ≤ Fintype.card {v : Fin N // v ∈ family} := count.symm ▸ enough
  obtain ⟨order,simple,chain,size,first,last⟩ := PrescribedSuborder.exists_prescribed_order
    (V := {v : Fin N // v ∈ family}) H independent deletion m (by omega) enoughCarrier
    ⟨u,hu⟩ ⟨v,hv⟩ (fun h => different (congrArg Subtype.val h))
  let real := order.map Subtype.val
  refine ⟨real,simple.map Subtype.val_injective,?_,?_,?_,?_,?_⟩
  · exact chainMap Subtype.val (fun _ _ h => h) chain
  · simpa only [real,List.length_map] using size
  · intro x hx
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
    exact x'.property
  · change (order.map Subtype.val).head?=some u
    rw [List.head?_map,first]
    rfl
  · change (order.map Subtype.val).getLast?=some v
    rw [List.getLast?_map,last]
    rfl

#check exists_exact_order
#print axioms exists_exact_order

end Erdos556External.ExactWitnessOrder798
