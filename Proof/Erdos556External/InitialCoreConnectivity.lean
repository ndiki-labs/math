module
import all Erdos556External.InitialCoreCutExclusion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Generalizes the checked k=3 finite-list conversion in FiniteCutBridge to
the k=81 actually recruited core. The final signature supplies the exact
deletion-connectivity premise used by the checked set-Menger interface.
No witness view replaces the actual induced colour graph.
-/
namespace Erdos556External.InitialCoreConnectivity
open SimpleGraph
open scoped Classical
universe u
set_option autoImplicit false

theorem connectedAfterDeletion_of_listCuts {V : Type u} [Fintype V] {k : Nat}
    (G : SimpleGraph V) (vertices : List V) (distinct : vertices.Nodup)
    (complete : ∀x,x∈vertices) (large : k≤vertices.length)
    (cuts : ∀removed left right:List V,removed.length<k →
      (left++removed++right).Perm vertices → left≠[] → right≠[] →
      (∀x∈left,∀y∈right,¬G.Adj x y) → False) :
    ∀S:Set V,S.ncard<k → (G.induce Sᶜ).Connected := by
  classical
  have asUniv : vertices.toFinset=Finset.univ := by ext x;simp [complete x]
  have cardinal : vertices.length=Fintype.card V := by
    have counted := List.toFinset_card_of_nodup distinct
    rw [asUniv] at counted
    exact counted.symm
  intro S small
  have existsRemaining : ∃x:V,x∉S := by
    by_contra absent
    have equal : S=Set.univ := by
      ext x
      simp only [Set.mem_univ,iff_true]
      by_contra outside
      exact absent ⟨x,outside⟩
    rw [equal,Set.ncard_univ,Nat.card_eq_fintype_card] at small
    omega
  obtain ⟨x,hx⟩ := existsRemaining
  refine {preconnected:=?_,nonempty:=⟨⟨x,hx⟩⟩}
  intro a b
  by_contra disconnected
  let removed := vertices.filter (fun v => decide (v∈S))
  let rest := vertices.filter (fun v => !decide (v∈S))
  let reaches := fun v:V => ∃hv:v∉S,(G.induce Sᶜ).Reachable a ⟨v,hv⟩
  let left := rest.filter (fun v => decide (reaches v))
  let right := rest.filter (fun v => !decide (reaches v))
  have removedFew : removed.length<k := by
    have subset : (removed.toFinset:Set V)⊆S := by
      intro v hv
      simpa [removed] using (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    have bound := Set.ncard_le_ncard subset
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (distinct.filter _)] at bound
    change removed.length≤S.ncard at bound
    omega
  have partition : (left++removed++right).Perm vertices := by
    have split := (List.filter_append_perm (fun v => decide (reaches v)) rest).append_left removed
    have first : (removed++left++right).Perm (removed++rest) := by
      simpa only [List.append_assoc] using split
    have old := first.trans (List.filter_append_perm (fun v => decide (v∈S)) vertices)
    have exchange : (left++removed++right).Perm (removed++left++right) :=
      (List.perm_append_comm : (left++removed).Perm (removed++left)).append_right right
    exact exchange.trans old
  have first : a.val∈left := by
    simp only [left,rest,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact ⟨⟨complete _,a.property⟩,⟨a.property,Reachable.refl a⟩⟩
  have last : b.val∈right := by
    simp only [right,rest,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
    refine ⟨⟨complete _,b.property⟩,?_⟩
    rintro ⟨hv,reach⟩
    exact disconnected reach
  apply cuts removed left right removedFew partition
  · intro equal
    simpa [equal] using first
  · intro equal
    simpa [equal] using last
  · intro v hv w hw adjacent
    obtain ⟨vRest,vReach⟩ := List.mem_filter.mp hv
    obtain ⟨wRest,wUnreach⟩ := List.mem_filter.mp hw
    obtain ⟨hvS,reach⟩ := of_decide_eq_true vReach
    have hwS : w∉S := by
      simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using (List.mem_filter.mp wRest).2
    have step : (G.induce Sᶜ).Adj ⟨v,hvS⟩ ⟨w,hwS⟩ := adjacent
    have reached : reaches w := ⟨hwS,reach.trans step.reachable⟩
    simpa [reached] using wUnreach

theorem connectedAfterDeletion_onFamily {V : Type u} [Fintype V] {k : Nat}
    (G : SimpleGraph V) (family : List V) (distinct : family.Nodup) (large : k≤family.length)
    (cuts : ∀removed left right:List V,removed.length<k →
      (left++removed++right).Perm family → left≠[] → right≠[] →
      (∀x∈left,∀y∈right,¬G.Adj x y) → False) :
    ∀S:Set {v:V // v∈family},S.ncard<k → ((G.induce {v|v∈family}).induce Sᶜ).Connected := by
  classical
  have attachedDistinct : family.attach.Nodup := by
    apply List.Nodup.of_map (f:=Subtype.val)
    simpa using distinct
  apply connectedAfterDeletion_of_listCuts (G.induce {v|v∈family}) family.attach
    attachedDistinct (fun x => List.mem_attach family x) (by simpa using large)
  intro removed left right few partition nonemptyLeft nonemptyRight noCross
  apply cuts (removed.map Subtype.val) (left.map Subtype.val) (right.map Subtype.val)
  · simpa using few
  · simpa using partition.map Subtype.val
  · intro equal
    exact nonemptyLeft (List.map_eq_nil_iff.mp equal)
  · intro equal
    exact nonemptyRight (List.map_eq_nil_iff.mp equal)
  · intro v hv w hw adjacent
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
    exact noCross v' hv' w' hw' adjacent

def actualGraph {N : Nat} (G : RamseyC9.Graph N) : SimpleGraph (Fin N) where
  Adj := G.Adj
  symm := ⟨fun _ _ adjacent => G.symmetric adjacent⟩
  loopless := ⟨G.loopless⟩

theorem actual_core_connected {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (H : InitialHereditaryCore.Core m colour symmetric blue)
    (cutFree : InitialCoreCutExclusion.CutFree colour symmetric blue H) :
    ∀S:Set {v:Fin (8*m+1) // v∈H.vertices},S.ncard<81 →
      (((actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce {v|v∈H.vertices}).induce Sᶜ).Connected := by
  apply connectedAfterDeletion_onFamily (actualGraph (RamseyC9.colourGraph colour symmetric blue))
    H.vertices H.distinct (by have large:=H.lower;omega)
  intro removed left right few cover first last noCross
  exact cutFree left removed right cover first last (by omega) noCross

/-- The actual dominant-colour core survives every deletion of at most80
vertices. Its graph, order, minimum degree and separation estimates are
all recruited from the counterexample colouring. -/
theorem recruit {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
      ∃H:InitialHereditaryCore.Core m colour symmetric blue,
        ∀S:Set {v:Fin (8*m+1) // v∈H.vertices},S.ncard<81 →
          (((actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce {v|v∈H.vertices}).induce Sᶜ).Connected := by
  obtain ⟨blue,density,H,cutFree⟩ := InitialCoreCutExclusion.recruit tail colour symmetric cycleFree
  exact ⟨blue,density,H,actual_core_connected tail colour symmetric blue H cutFree⟩

#check Erdos556External.InitialCoreConnectivity.recruit
#print axioms Erdos556External.InitialCoreConnectivity.recruit
end Erdos556External.InitialCoreConnectivity
