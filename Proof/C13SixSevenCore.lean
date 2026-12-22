module
import all C13SixSmallMarks

/-! Christian Hissibini, private. An empty 7-core pays the
triangular saving on the last seven removals. -/
namespace Erdos556External.C13SixSevenCore

open RamseyC12 C13SixLightCoreReturns C13CliqueTenRowLedger
open scoped Classical
set_option autoImplicit false

theorem recruit {n : Nat} (G : Graph n) (L : Finset (Fin n)) :
    ∃ D : Core G L 7, 7≤L.card → D.vertices=∅ →
      G.edgeCountIn L.toList+21≤6*L.card := by
  classical
  refine Finset.strongInductionOn (p:=fun L=>
    ∃ D : Core G L 7, 7≤L.card → D.vertices=∅ → G.edgeCountIn L.toList+21≤6*L.card) L ?_
  intro S ih
  by_cases small : S.card≤7
  · obtain ⟨D⟩ := C13SixLightCoreReturns.recruit G S 7
    refine ⟨D,fun lower _=>?_⟩
    have size : S.card=7 := by omega
    have edges := C13CliqueNineShortBudget.edges_cap G S
    rw [size] at edges
    have bound : (RamseyC9.edgePairs 7).length=21 := by decide +kernel
    omega
  by_cases sparse : ∃ x∈S,(row G S x).card<7
  · obtain ⟨x,hx,degree⟩ := sparse
    let T := S.erase x
    have sub : T⊆S := Finset.erase_subset _ _
    obtain ⟨D,sharper⟩ := ih T (Finset.erase_ssubset hx)
    have split := (lowerDelete%) G S hx
    change G.edgeCountIn S.toList=G.edgeCountIn T.toList+(row G S x).card at split
    have card := Finset.card_erase_add_one hx
    have fit := Finset.card_le_card D.sub
    have diff : S.card-D.vertices.card=T.card-D.vertices.card+1 := by change T.card+1=S.card at card;omega
    have debit := D.paid
    let E : Core G S 7 := ⟨D.vertices,D.sub.trans sub,D.minDegree,by
      change G.edgeCountIn S.toList≤G.edgeCountIn D.vertices.toList+6*(S.card-D.vertices.card)
      change G.edgeCountIn T.toList≤G.edgeCountIn D.vertices.toList+6*(T.card-D.vertices.card) at debit
      rw [diff]
      omega⟩
    refine ⟨E,fun _ empty=>?_⟩
    change D.vertices=∅ at empty
    have bound := sharper (by change T.card+1=S.card at card;omega) empty
    change T.card+1=S.card at card
    omega
  push Not at sparse
  let E : Core G S 7 := ⟨S,Finset.Subset.refl _,sparse,by simp⟩
  refine ⟨E,fun _ empty=>?_⟩
  change S=∅ at empty
  rw [empty,Finset.card_empty] at small
  exact (small (by decide)).elim

#print axioms recruit
end Erdos556External.C13SixSevenCore

