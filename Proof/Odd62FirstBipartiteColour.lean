module
import all Odd62FirstBipartiteClean
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.BipartiteConnectivity

/-! The cleaning and deletion-connectivity contracts on the initial
bipartite graph of the original three-colouring. -/
namespace Erdos556External.Odd62FirstBipartiteColour

open RamseyC9 SimpleGraph Odd62FirstBipartiteClean
set_option autoImplicit false
universe u

theorem clean_actual_first_order
    {N m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (size : vertices.length=4*m+1)
    (enough : 4*m*m+2≤(colourGraph colour sym c).edgeCountIn vertices)
    (part : {v : Fin N // v∈vertices} → Bool)
    (cross : ∀ x y : {v : Fin N // v∈vertices},
      colour x.val y.val=c → x≠y → part x≠part y) :
    let H := (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
      {v | v∈vertices}
    Nonempty (Cleaned H part (4*m-1) (2*m-12) (m+3)) := by
  classical
  dsimp only
  let G := colourGraph colour sym c
  let H := (InitialCoreConnectivity.actualGraph G).induce {v | v∈vertices}
  have order : Nat.card {v : Fin N // v∈vertices}=4*m+1 := by
    simpa only [←Nat.card_eq_fintype_card] using (ActualCoreComponents.family_order vertices distinct).trans size
  have edges : Nat.card H.edgeSet=G.edgeCountIn vertices := by
    have original := ActualFamilyEdgeCount.eq_edgeCountIn G vertices distinct
    simpa only [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card] using original
  have proper (x y : {v : Fin N // v∈vertices}) (adjacent : H.Adj x y) : part x≠part y :=
    cross x y adjacent.2 (fun equal=>adjacent.1 (congrArg Subtype.val equal))
  refine clean_first_order H lo hi part proper ?_ ?_
  · rw [←Nat.card_eq_fintype_card]
    exact order
  · rw [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card,edges]
    exact enough

theorem cleaned_connected_after_ten
    {V : Type u} [Fintype V] (G : SimpleGraph V) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    {m : Nat} (lo : 62≤m) (order : Fintype.card V=4*m+1)
    (C : Cleaned G part (4*m-1) (2*m-12) (m+3)) :
    ∀ D : Set C.carrier, D.ncard<11 → ((G.comap C.included).induce Dᶜ).Connected := by
  classical
  let : Fintype C.carrier := C.finite
  let H := G.comap C.included
  have minimum (v : C.carrier) : m+3≤TwoPathExtension.degree H.Adj v := by
    have h := C.minimum v
    unfold TwoPathExtension.degree
    rw [←Nat.card_eq_fintype_card]
    exact h
  have upper : Fintype.card C.carrier≤4*m+1 := by
    rw [←order]
    exact Fintype.card_le_of_injective C.included C.included.injective
  have size := C.size
  exact BipartiteConnectivity.connected_after_deletion H minimum (part ∘ C.included)
    (fun x y e=>cross _ _ e) (by omega : 11≤m+3) (by omega) (by omega)

#print axioms clean_actual_first_order
#print axioms cleaned_connected_after_ten

end Erdos556External.Odd62FirstBipartiteColour
