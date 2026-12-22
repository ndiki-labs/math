module
import all TrustAudit
import all Erdos556.LowBandDichotomy798

/-! Private receiver bridge, Christian Hissibini.
The source r85 recruitment dichotomy uses deletion of at most two witnesses.
This module translates that literal finite-list definition into the graph
connectivity premise of the independently checked strict CE theorem.
The codegree graph is on the witness carrier; anchor counts remain on the
full real cut. No witness recruitment or cycle-freeness is assumed proved.
-/
namespace Erdos556External.FiniteCutBridge

open SimpleGraph
open scoped Classical
open Erdos556.LowBandDichotomy798

universe u

theorem connectedAfterTwo_of_listCuts {V : Type u} [Fintype V]
    (G : SimpleGraph V) (vertices : List V) (distinct : vertices.Nodup)
    (complete : ∀ x, x ∈ vertices) (cuts : ThreeConnected G.Adj vertices) :
    ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected := by
  classical
  have asUniv : vertices.toFinset = Finset.univ := by ext x; simp [complete x]
  have cardinal : vertices.length = Fintype.card V := by
    have h := List.toFinset_card_of_nodup distinct
    rw [asUniv] at h
    exact h.symm
  intro S small
  have existsRemaining : ∃ x : V, x ∉ S := by
    by_contra absent
    have equal : S=Set.univ := by ext x; simp only [Set.mem_univ, iff_true]; by_contra hx; exact absent ⟨x,hx⟩
    rw [equal, Set.ncard_univ, Nat.card_eq_fintype_card] at small
    have size := cuts.1
    omega
  obtain ⟨x,hx⟩ := existsRemaining
  refine { preconnected := ?_, nonempty := ⟨⟨x,hx⟩⟩ }
  intro a b
  by_contra disconnected
  let removed := vertices.filter (fun v => decide (v ∈ S))
  let rest := vertices.filter (fun v => !decide (v ∈ S))
  let reaches := fun v : V => ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable a ⟨v,hv⟩
  let left := rest.filter (fun v => decide (reaches v))
  let right := rest.filter (fun v => !decide (reaches v))
  have removedFew : removed.length ≤ 2 := by
    have subset : (removed.toFinset : Set V) ⊆ S := by
      intro v hv
      simpa [removed] using (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    have bound := Set.ncard_le_ncard subset
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (distinct.filter _)] at bound
    change removed.length ≤ S.ncard at bound
    omega
  have partition : (removed++left++right).Perm vertices := by
    have h := (List.filter_append_perm (fun v => decide (reaches v)) rest).append_left removed
    have h' : (removed++left++right).Perm (removed++rest) := by
      simpa only [List.append_assoc] using h
    exact h'.trans
      (List.filter_append_perm (fun v => decide (v ∈ S)) vertices)
  have first : a.val ∈ left := by
    simp only [left, rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ⟨⟨complete _,a.property⟩,⟨a.property,Reachable.refl a⟩⟩
  have last : b.val ∈ right := by
    simp only [right, rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨complete _,b.property⟩,?_⟩
    rintro ⟨hv,reach⟩
    exact disconnected reach
  apply cuts.2
  refine ⟨removed,left,right,removedFew,partition,?_,?_,?_⟩
  · intro h; simpa [h] using first
  · intro h; simpa [h] using last
  · intro v hv w hw adjacent
    obtain ⟨vRest,vReach⟩ := List.mem_filter.mp hv
    obtain ⟨wRest,wUnreach⟩ := List.mem_filter.mp hw
    obtain ⟨hvS,reach⟩ := of_decide_eq_true vReach
    have hwS : w ∉ S := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using (List.mem_filter.mp wRest).2
    have step : (G.induce Sᶜ).Adj ⟨v,hvS⟩ ⟨w,hwS⟩ := adjacent
    have reached : reaches w := ⟨hwS,reach.trans step.reachable⟩
    simpa [reached] using wUnreach

#check connectedAfterTwo_of_listCuts
#print axioms connectedAfterTwo_of_listCuts

theorem connectedAfterTwo_onFamily {V : Type u} [Fintype V]
    (G : SimpleGraph V) (family : List V) (distinct : family.Nodup)
    (cuts : ThreeConnected G.Adj family) :
    ∀ S : Set {v : V // v ∈ family}, S.ncard < 3 →
      ((G.induce {v | v ∈ family}).induce Sᶜ).Connected := by
  classical
  have attachedDistinct : family.attach.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    simpa using distinct
  apply connectedAfterTwo_of_listCuts (G.induce {v | v ∈ family}) family.attach
    attachedDistinct (fun x => List.mem_attach family x)
  refine ⟨by simpa using cuts.1,?_⟩
  rintro ⟨removed,left,right,few,partition,nonemptyLeft,nonemptyRight,noCross⟩
  apply cuts.2
  refine ⟨removed.map Subtype.val,left.map Subtype.val,right.map Subtype.val,?_,?_,?_,?_,?_⟩
  · simpa using few
  · simpa using partition.map Subtype.val
  · intro h; exact nonemptyLeft (List.map_eq_nil_iff.mp h)
  · intro h; exact nonemptyRight (List.map_eq_nil_iff.mp h)
  · intro v hv w hw adjacent
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
    exact noCross v' hv' w' hw' adjacent

#check connectedAfterTwo_onFamily
#print axioms connectedAfterTwo_onFamily

end Erdos556External.FiniteCutBridge
