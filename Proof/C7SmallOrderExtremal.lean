module
public meta import Lean.PrivateName
import all C7HamiltonianSmall
import all C7SmallCircumference
import all NearQuarterCycleDescent
import all C13ColourBlockFrontier

/-! The upper bounds at orders 7–12 used in Lemmas 3 and 4 of
Faudree–Schelten–Schiermeyer. The bounded descent reuses the verified
near-quarter vertex loss and the exclusion of a bipartite remainder. -/
namespace Erdos556External.C7SmallOrderExtremal

open RamseyC12 C12RostaFrame
open C12ShortCircumference (relation edge_count)
open C13ColourBlockFrontier (booleanView relation_view)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "nearQuarterFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `NearQuarterCycleDescent name.getId))

private theorem descend (s : Nat) (upper : s≤12) (G : Graph s) (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)+4<4*G.edgeCount)
    (available : ∃ k,7≤k ∧ G.ContainsCycle k) : G.ContainsCycle 7 := by
  classical
  let bound (k : Nat) := 7≤k ∧ G.ContainsCycle k
  have cycle_size {k : Nat} (has : G.ContainsCycle k) : k≤s := by
    obtain ⟨f,once,_⟩ := has
    simpa using Fintype.card_le_of_injective f once
  let k := Nat.findGreatest bound s
  obtain ⟨a,low,existsCycle⟩ := available
  have good : bound k := Nat.findGreatest_spec (cycle_size existsCycle) (show bound a from ⟨low,existsCycle⟩)
  obtain ⟨long,⟨f,once,edges⟩⟩ := good
  let R : Rim G k := ⟨⟨f,once⟩,edges⟩
  have maximal (l : Nat) (bigger : k<l) (has : G.ContainsCycle l) : False :=
    (Nat.not_le_of_lt bigger) (Nat.le_findGreatest (cycle_size has) (show bound l from ⟨by omega,has⟩))
  have fits : k≤s := cycle_size (C12RimSplice.exactRim G R)
  by_cases full : k=s
  · have witness := C12RimSplice.exactRim G R
    rw [full] at witness
    let H := relation G
    have hOdd : ¬H.Bipartite := odd
    have hDense : (s-1)*(s-1)+4<4*H.edgeCount := by
      rw [C12ShortCircumference.edge_count]
      exact dense
    have hCycle := (C12RimSplice.exact_iff G).mpr witness
    exact (C12RimSplice.exact_iff G).mp (C7HamiltonianSmall.near_quarter H (by omega) upper hOdd hDense hCycle)
  obtain ⟨u,off,du⟩ := NearQuarterCycleDescent.outside_degree G R (by omega) (by omega) maximal
  let keep := (Finset.univ : Finset (Fin s)).erase u
  have cardinal : Fintype.card (↥(keep : Set (Fin s)))=s-1 := by
    exact (Fintype.card_coe keep).trans (by
      dsimp [keep]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin])
  let label := (finCongr cardinal.symm).trans (Fintype.equivFin (↥(keep : Set (Fin s)))).symm
  let E : Fin (s-1) ↪ Fin s := label.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have range (x : Fin s) : x∈Set.range E↔x≠u := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_erase.mp (label i).property).1
    intro h
    have inside : x∈keep := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    exact ⟨label.symm ⟨x,inside⟩,congrArg Subtype.val (label.apply_symm_apply ⟨x,inside⟩)⟩
  let H := G.induced E E.injective
  have remDense : (s-1-1)*(s-1-1)+4<4*H.edgeCount :=
    (nearQuarterFact% Erdos556External.NearQuarterCycleDescent.step_density) (s-1) G.edgeCount (G.degreeIn (List.finRange s) u) H.edgeCount (by omega)
      dense du ((nearQuarterFact% Erdos556External.NearQuarterCycleDescent.remove_edge_count) G u E range)
  have originalDense : (s-1)*(s-1)/4+1<G.edgeCount := by omega
  have outsideR (i : Fin k) : R.vertices i≠u := fun same=>off ⟨i,same⟩
  by_cases bip : (relation H).Bipartite
  · obtain ⟨part,proper⟩ := bip
    obtain ⟨l,bigger,ht⟩ := C13BrandtBipartiteDeletion.longer G E u range odd originalDense
      part proper remDense R outsideR
    exact (maximal l bigger ht).elim
  have remAvail : ∃ l,7≤l ∧ H.ContainsCycle l := by
    have labels (i : Fin k) : R.vertices i∈Set.range E := (range _).mpr (outsideR i)
    let v (i : Fin k) := Classical.choose (labels i)
    have same (i : Fin k) : E (v i)=R.vertices i := Classical.choose_spec (labels i)
    refine ⟨k,long,⟨v,?_,?_⟩⟩
    · intro i j hit
      exact R.vertices.injective ((same i).symm.trans ((congrArg E hit).trans (same j)))
    intro i j next
    change G.adj (E (v i)) (E (v j))=true
    rw [same i,same j]
    exact R.follows _ _ next
  have smaller := descend (s-1) (by omega) H bip remDense remAvail
  obtain ⟨put,distinct,links⟩ := smaller
  exact ⟨E ∘ put,E.injective.comp distinct,links⟩
termination_by s
decreasing_by omega

private theorem edge_threshold :
    ∀ s : Fin 13,7≤s.val→(s.val-1)*(s.val-1)+4<4*(C7SmallCircumference.room (s.val-1)+1) := by
  decide +kernel

theorem nonbipartite_cap {n : Nat} (G : RamseyC9.Graph n) (low : 7≤n) (high : n≤12)
    (odd : ¬G.Bipartite) (avoid : ¬ExteriorBlockReduction.ContainsExact G 7) :
    G.edgeCount≤C7SmallCircumference.room (n-1) := by
  by_contra! many
  let F := booleanView G
  have related : relation F=G := relation_view G
  have tally : F.edgeCount=G.edgeCount := by rw [←edge_count,related]
  have threshold := edge_threshold ⟨n,by omega⟩ low
  change (n-1)*(n-1)+4<4*(C7SmallCircumference.room (n-1)+1) at threshold
  have dense : (n-1)*(n-1)+4<4*F.edgeCount := by omega
  have available : G.HasCycleAtLeast 7 := by
    by_contra h
    exact (Nat.not_lt_of_ge (C7SmallCircumference.below_seven G (by omega) h)) many
  obtain ⟨k,large,cycle⟩ := available
  have hCycle := (C12RimSplice.exact_iff F).mp (related.symm ▸ cycle)
  have c := descend n high F (related.symm ▸ odd) dense ⟨k,large,hCycle⟩
  exact avoid (related ▸ (C12RimSplice.exact_iff F).mpr c)

#print axioms nonbipartite_cap
end Erdos556External.C7SmallOrderExtremal
