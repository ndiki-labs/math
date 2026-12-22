module
import all C13Order45ReturnCounts

/-! In an undirected graph a nonzero simple return contributes both of its
distinct endpoints to the marked endpoint count. -/
namespace Erdos556External.C13PrescribedReturnEndpointCount

open RamseyC12 C13PathsOnDisjointSets
open C13Order45ReturnCounts (endpoints)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false

theorem not_one {n q : Nat} (G : Graph n) (W M : Finset (Fin n)) (positive : 0<q) :
    (endpoints G W M q).card≠1 := by
  classical
  intro one
  have nonempty : (endpoints G W M q).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨xM,y,yM,⟨P⟩⟩ := Finset.mem_filter.mp hx
  let reverse : On (relation G) q y x (↑W : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>P.contained (Fin.rev i)⟩
  have hy : y∈endpoints G W M q := Finset.mem_filter.mpr ⟨yM,x,xM,⟨reverse⟩⟩
  have xy : x=y := Finset.card_le_one.mp one.le x hx y hy
  have index : (0 : Fin (q+1))=Fin.last q :=
    P.path.injective (P.path.first.trans (xy.trans P.path.last.symm))
  have lengths := congrArg Fin.val index
  simp at lengths
  omega

#print axioms not_one
end Erdos556External.C13PrescribedReturnEndpointCount
