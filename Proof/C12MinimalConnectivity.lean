module
import all C12ExteriorGeodesic
import all RamseyC12.Cuts
import Mathlib.Data.Set.Card

/-! Christian Hissibini, private. Interpret the certified list-separator
bounds in the actual C12 graph after named vertex deletions. A cut
of size five carrying an edge is excluded at every relevant order. -/
namespace Erdos556External.C12MinimalConnectivity

open RamseyC12 SimpleGraph C12ExteriorGeodesic
open scoped Classical
set_option autoImplicit false
universe u

/-- Lift a certificate over actual list partitions to a connected induced graph. -/
theorem from_list_separators {V : Type u} [Fintype V]
    (G : SimpleGraph V) (vertices : List V) (distinct : vertices.Nodup)
    (complete : ∀ x,x∈vertices) (S : Set V) (small : S.ncard<vertices.length)
    (cuts : ∀ removed left right : List V,removed.length≤S.ncard → (∀ x,x∈removed ↔ x∈S) →
      (left++removed++right).Perm vertices → left≠[] → right≠[] →
      (∀x∈left,∀y∈right,¬G.Adj x y) → False) :
    (G.induce Sᶜ).Connected := by
  classical
  have asUniv : vertices.toFinset=Finset.univ := by ext x;simp [complete x]
  have cardinal : vertices.length=Fintype.card V := by
    have counted := List.toFinset_card_of_nodup distinct
    rw [asUniv] at counted
    exact counted.symm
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
  have same : ∀ x,x∈removed ↔ x∈S := by
    intro x
    simp [removed,complete x]
  have removedFew : removed.length≤S.ncard := by
    have subset : (removed.toFinset:Set V)⊆S := by
      intro v hv
      exact (same v).mp (List.mem_toFinset.mp hv)
    have bound := Set.ncard_le_ncard subset
    have removedOnce : removed.Nodup := distinct.filter _
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup removedOnce] at bound
    exact bound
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
  apply cuts removed left right removedFew same partition
  · intro equal
    simp [equal] at first
  · intro equal
    simp [equal] at last
  · intro v hv w hw adjacent
    obtain ⟨vRest,vReach⟩ := List.mem_filter.mp hv
    obtain ⟨wRest,wUnreach⟩ := List.mem_filter.mp hw
    obtain ⟨hvS,reach⟩ := of_decide_eq_true vReach
    have hwS : w∉S := by
      simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using (List.mem_filter.mp wRest).2
    have step : (G.induce Sᶜ).Adj ⟨v,hvS⟩ ⟨w,hwS⟩ := adjacent
    have reached : reaches w := ⟨hwS,reach.trans step.reachable⟩
    simp [reached] at wUnreach

theorem after_deleting {n : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (upper : n≤45) (S : Set (Fin n))
    (small : S.ncard≤5) (reservedEdge : S.ncard=5 →
      ∃ x∈S,∃ y∈S,G.adj x y=true) : ((physicalGraph G).induce Sᶜ).Connected := by
  classical
  apply from_list_separators (physicalGraph G) (List.finRange n)
    (List.nodup_finRange n) (fun _=>List.mem_finRange _) S (by simp;omega)
  intro removed left right removedBound exactMembers partition hasLeft hasRight noCross
  have orderPartition : (removed++left++right).Perm (List.finRange n) :=
    ((List.perm_append_comm : (removed++left).Perm (left++removed)).append_right right).trans partition
  have separate (x : Fin n) (hx : x∈left) (y : Fin n) (hy : y∈right) : G.adj x y=false := by
    cases h : G.adj x y
    · rfl
    exact (noCross x hx y hy h).elim
  have necessary := minimal_separator_size G minimal lower upper removed left right
    orderPartition hasLeft hasRight separate
  have floor : 5≤connectivityFloor n := by unfold connectivityFloor;split_ifs <;> omega
  have cutFive : removed.length=5 := by omega
  have size : S.ncard=5 := by omega
  have interval : 41≤n ∧ n≤43 := by
    unfold connectivityFloor at necessary
    split_ifs at necessary <;> omega
  obtain ⟨x,hx,y,hy,edge⟩ := reservedEdge size
  have empty := minimal_five_separator_independent G minimal interval.1 interval.2
    removed left right orderPartition hasLeft hasRight cutFive separate
    x ((exactMembers x).mpr hx) y ((exactMembers y).mpr hy)
  rw [edge] at empty
  cases empty

theorem after_four {n : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (upper : n≤45) (S : Set (Fin n)) (small : S.ncard≤4) :
    ((physicalGraph G).induce Sᶜ).Connected :=
  after_deleting G minimal lower upper S (by omega) (by omega)

theorem below_floor {n : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (upper : n≤45) (S : Set (Fin n)) (small : S.ncard<connectivityFloor n) :
    ((physicalGraph G).induce Sᶜ).Connected := by
  classical
  apply from_list_separators (physicalGraph G) (List.finRange n)
    (List.nodup_finRange n) (fun _=>List.mem_finRange _) S
  · have cap := connectivityFloor_le7 n
    simp only [List.length_finRange]
    omega
  intro removed left right removedBound _ partition hasLeft hasRight noCross
  have orderPartition : (removed++left++right).Perm (List.finRange n) :=
    ((List.perm_append_comm : (removed++left).Perm (left++removed)).append_right right).trans partition
  have separate (x : Fin n) (hx : x∈left) (y : Fin n) (hy : y∈right) : G.adj x y=false := by
    cases h : G.adj x y
    · rfl
    exact (noCross x hx y hy h).elim
  have necessary := minimal_separator_size G minimal lower upper removed left right
    orderPartition hasLeft hasRight separate
  omega

#print axioms below_floor
#print axioms after_deleting
#print axioms after_four

end Erdos556External.C12MinimalConnectivity
