module
import all Erdos556External.RoutePathTransport
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos556External.C41ShoreBackbone

open SimpleGraph Finset
open scoped Classical
universe u
set_option autoImplicit false

theorem exists_length {V : Type u} {G : SimpleGraph V} (B : Finset V)
    (nonempty : B.Nonempty) {r : Nat} (minimum : ∀ x∈B,r≤(B.filter (G.Adj x)).card) :
    ∃ x y,∃ P : G.Walk x y,P.IsPath ∧ P.length=r ∧ ∀ v∈P.support,v∈B := by
  classical
  induction r with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,x,.nil,by simp,by simp,by simpa⟩
  | succ r ih =>
    obtain ⟨x,y,P,simple,length,inside⟩ := ih (fun a ha => by have := minimum a ha;omega)
    let used := P.support.toFinset
    have atStart : x∈used := List.mem_toFinset.mpr P.start_mem_support
    have size : used.card=r+1 := by
      rw [show used=P.support.toFinset from rfl,
        List.toFinset_card_of_nodup ((Walk.isPath_def _).mp simple),Walk.length_support,length]
    have low := minimum x (inside x P.start_mem_support)
    have spare : ∃ z∈B,G.Adj x z ∧ z∉used := by
      by_contra! absent
      have fits : B.filter (G.Adj x) ⊆ used.erase x := by
        intro z hz
        obtain ⟨inB,edge⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_erase.mpr ⟨?_,absent z inB edge⟩
        intro same
        exact G.irrefl (same ▸ edge)
      have upper := Finset.card_le_card fits
      rw [Finset.card_erase_of_mem atStart,size] at upper
      omega
    obtain ⟨z,inB,edge,fresh⟩ := spare
    have freshSupport : z∉P.support := fun hz => fresh (List.mem_toFinset.mpr hz)
    refine ⟨z,y,.cons edge.symm P,simple.cons freshSupport,by simp [length],?_⟩
    intro v hit
    rcases List.mem_cons.mp hit with eq|onP
    · exact eq ▸ inB
    exact inside v onP

#print axioms exists_length
end Erdos556External.C41ShoreBackbone
