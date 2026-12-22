module
import all Erdos556External.ActualSeparatorBudget

/-! Christian Hissibini. The actual three-group separator budgets.
Every group is anticomplete to the other two outside the true separator. -/
namespace Erdos556External.EvenThreeGroups

open RamseyC9
set_option autoImplicit false

structure Groups {N : Nat} (G : Graph N) (host : List (Fin N)) where
  first : List (Fin N)
  middle : List (Fin N)
  last : List (Fin N)
  removed : List (Fin N)
  complete : (first++removed++(middle++last)).Perm host
  first_nonempty : first≠[]
  middle_nonempty : middle≠[]
  last_nonempty : last≠[]
  first_middle : ∀ x∈first,∀ y∈middle,¬ G.Adj x y
  first_last : ∀ x∈first,∀ y∈last,¬ G.Adj x y
  middle_last : ∀ x∈middle,∀ y∈last,¬ G.Adj x y

private theorem swap_outer {V : Type} (A B S C : List V) :
    (B++S++(A++C)).Perm (A++S++(B++C)) := by
  have first : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have second : (B++S).Perm (S++B) := List.perm_append_comm
  have before : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using first.trans (second.append_left A)
  simpa only [List.append_assoc] using before.append_right C

theorem Groups.middle_cover {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host) :
    (cut.middle++cut.removed++(cut.first++cut.last)).Perm host :=
  (swap_outer cut.first cut.middle cut.removed cut.last).trans cut.complete

export Groups (middle_cover)

theorem edge_budget {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host) :
    G.edgeCountIn host≤G.edgeCountIn (cut.first++cut.removed)+
      G.edgeCountIn (cut.middle++cut.removed)+G.edgeCountIn (cut.removed++cut.last) := by
  have first := ActualSeparatorBudget.host_edge_budget G host cut.first cut.removed (cut.middle++cut.last)
    cut.complete (fun x hx y hy => (List.mem_append.1 hy).elim
      (cut.first_middle x hx y) (cut.first_last x hx y))
  have slice : (cut.middle++cut.removed++cut.last).Perm (cut.removed++(cut.middle++cut.last)) := by
    have perm : (cut.middle++cut.removed).Perm (cut.removed++cut.middle) := List.perm_append_comm
    simpa only [List.append_assoc] using perm.append_right cut.last
  have second := ActualSeparatorBudget.host_edge_budget G _ cut.middle cut.removed cut.last slice cut.middle_last
  omega

private theorem member_exists {V : Type} {xs : List V} (present : xs≠[]) : ∃x,x∈xs := by
  cases xs with
  | nil => exact (present rfl).elim
  | cons x ys => exact ⟨x,List.mem_cons_self⟩

/-- The actual minimum degree supplies both small-side order estimates. -/
theorem side_orders {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host)
    (δ : Nat) (floorDegree : ∀ v∈host,δ≤G.degreeIn host v) :
    δ+1 ≤ (cut.first++cut.removed).length ∧ δ+1 ≤ (cut.middle++cut.removed).length := by
  obtain ⟨a,first⟩ := member_exists cut.first_nonempty
  obtain ⟨b,middle⟩ := member_exists cut.middle_nonempty
  have memberA : a∈host := cut.complete.subset (by simp [first])
  have memberB : b∈host := cut.middle_cover.subset (by simp [middle])
  have firstNo (v : Fin N) (hv : v∈cut.first) (w : Fin N) (hw : w∈cut.middle++cut.last) : ¬G.Adj v w :=
    (List.mem_append.1 hw).elim (cut.first_middle v hv w) (cut.first_last v hv w)
  have secondNo (v : Fin N) (hv : v∈cut.middle) (w : Fin N) (hw : w∈cut.first++cut.last) : ¬G.Adj v w := by
    rcases List.mem_append.1 hw with onFirst | onLast
    · exact fun edge => cut.first_middle w onFirst v hv (G.symmetric edge)
    · exact cut.middle_last v hv w onLast
  constructor
  · simpa only [List.length_append] using ActualSeparatorBudget.side_order_of_actual_degree G host
      cut.first cut.removed (cut.middle++cut.last) cut.complete firstNo a first (floorDegree a memberA)
  · simpa only [List.length_append] using ActualSeparatorBudget.side_order_of_actual_degree G host
      cut.middle cut.removed (cut.first++cut.last) cut.middle_cover secondNo b middle (floorDegree b memberB)

theorem distinct_lists {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host)
    (distinct : host.Nodup) :
    (cut.first++cut.removed).Nodup ∧ (cut.middle++cut.removed).Nodup ∧ (cut.removed++cut.last).Nodup := by
  have order := cut.complete.nodup_iff.mpr distinct
  have first := (List.nodup_append.1 order).1
  have middle := (List.nodup_append.1 (cut.middle_cover.nodup_iff.mpr distinct)).1
  have rest : (cut.removed++(cut.middle++cut.last)).Nodup := by
    have same : (cut.first++(cut.removed++(cut.middle++cut.last))).Nodup := by
      simpa only [List.append_assoc] using order
    exact (List.nodup_append.1 same).2.1
  have remains : (cut.removed++cut.last).Sublist (cut.removed++(cut.middle++cut.last)) :=
    (List.sublist_append_right _ _).append_left _
  exact ⟨first,middle,rest.sublist remains⟩

private def swap_first_middle {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host) :
    Groups G host where
  first := cut.middle
  middle := cut.first
  last := cut.last
  removed := cut.removed
  complete := cut.middle_cover
  first_nonempty := cut.middle_nonempty
  middle_nonempty := cut.first_nonempty
  last_nonempty := cut.last_nonempty
  first_middle := fun x hx y hy e => cut.first_middle y hy x hx (G.symmetric e)
  first_last := cut.middle_last
  middle_last := cut.first_last

private def swap_middle_last {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host) :
    Groups G host where
  first := cut.first
  middle := cut.last
  last := cut.middle
  removed := cut.removed
  complete := (List.perm_append_comm : (cut.last++cut.middle).Perm (cut.middle++cut.last)).append_left
    (cut.first++cut.removed) |>.trans cut.complete
  first_nonempty := cut.first_nonempty
  middle_nonempty := cut.last_nonempty
  last_nonempty := cut.middle_nonempty
  first_middle := cut.first_last
  first_last := cut.first_middle
  middle_last := fun x hx y hy e => cut.middle_last y hy x hx (G.symmetric e)

/-- Order any three actual groups while retaining the same separator.
The adjacencies and the covering permutation travel with the lists. -/
theorem order_groups {N : Nat} {G : Graph N} {host : List (Fin N)} (cut : Groups G host) :
    ∃ ordered : Groups G host, ordered.removed=cut.removed ∧
      ordered.first.length≤ordered.middle.length ∧ ordered.middle.length≤ordered.last.length := by
  let x := if cut.first.length≤cut.middle.length then cut else swap_first_middle cut
  have xOrder : x.first.length≤x.middle.length := by
    dsimp only [x]
    split
    · assumption
    · change cut.middle.length≤cut.first.length
      omega
  have xEqual : x.removed=cut.removed := by dsimp only [x]; split <;> rfl
  let y := if x.middle.length≤x.last.length then x else swap_middle_last x
  have yStock : y.first.length≤y.last.length ∧ y.middle.length≤y.last.length := by
    dsimp only [y]
    split
    · rename_i connected
      exact ⟨Nat.le_trans xOrder connected,connected⟩
    · change x.first.length≤x.middle.length ∧ x.last.length≤x.middle.length
      omega
  have yEqual : y.removed=x.removed := by dsimp only [y];split <;> rfl
  by_cases ordered : y.first.length≤y.middle.length
  · exact ⟨y,yEqual.trans xEqual,ordered,yStock.2⟩
  exact ⟨swap_first_middle y,yEqual.trans xEqual,by dsimp [swap_first_middle];omega,yStock.1⟩

#check edge_budget
#check side_orders
#check order_groups
#print axioms edge_budget
#print axioms side_orders
#print axioms distinct_lists
#print axioms order_groups

end Erdos556External.EvenThreeGroups
