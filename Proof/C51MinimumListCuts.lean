module
import all Erdos556External.InitialCoreConnectivity

/-! Variant of the historical list-cut criterion that picks a minimum
separator before extracting the partition. -/
namespace Erdos556External.C51MinimumListCuts

open SimpleGraph
universe u
set_option autoImplicit false

theorem connectedAfterDeletion {V : Type u} [Fintype V] {k : Nat}
    (G : SimpleGraph V) (vertices : List V) (distinct : vertices.Nodup)
    (complete : ∀x,x∈vertices) (large : k≤vertices.length)
    (cuts : ∀ (S : Set V) (removed left right : List V),removed.length<k →
      (∀ U : Set V,U.ncard<S.ncard → (G.induce Uᶜ).Connected) →
      (∀ x : V,x∈removed ↔ x∈S) →
      (left++removed++right).Perm vertices → left≠[] → right≠[] →
      (∀x∈left,∀y∈right,¬G.Adj x y) → False) :
    ∀S:Set V,S.ncard<k → (G.induce Sᶜ).Connected := by
  classical
  have asUniv : vertices.toFinset=Finset.univ := by ext x;simp [complete x]
  have cardinal : vertices.length=Fintype.card V := by
    have counted := List.toFinset_card_of_nodup distinct
    rw [asUniv] at counted
    exact counted.symm
  by_contra! failure
  have sizes : ∃ t : Nat, ∃ S : Set V,
      S.ncard=t ∧ t<k ∧ ¬(G.induce Sᶜ).Connected := by
    obtain ⟨S,small,separates⟩ := failure
    exact ⟨S.ncard,S,rfl,small,separates⟩
  obtain ⟨S,count,smallSize,disconnected⟩ := Nat.find_spec sizes
  have small : S.ncard<k := by omega
  have minimal (U : Set V) (short : U.ncard<S.ncard) : (G.induce Uᶜ).Connected := by
    by_contra another
    exact Nat.find_min sizes (by omega) ⟨U,rfl,by omega,another⟩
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
  have witnesses : ∃ a b : ↥(Sᶜ), ¬(G.induce Sᶜ).Reachable a b := by
    by_contra! all
    exact disconnected {preconnected:=all,nonempty:=⟨⟨x,hx⟩⟩}
  obtain ⟨a,b,unreachable⟩ := witnesses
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
    exact unreachable reach
  have removedExact (v : V) : v∈removed ↔ v∈S := by simp [removed,complete v]
  apply cuts S removed left right removedFew minimal removedExact partition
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

#print axioms connectedAfterDeletion
end Erdos556External.C51MinimumListCuts
