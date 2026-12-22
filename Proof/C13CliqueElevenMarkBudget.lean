module
import all C13CliqueElevenAttachments
import all C13CliqueEdgeLedger

/-! Christian Hissibini, private. Charge clique contacts and the edges
incident to multiple exterior vertices in one disjoint ledger. -/
namespace Erdos556External.C13CliqueElevenMarkBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueElevenAttachments
set_option autoImplicit false

private theorem none_degree {n : Nat} (G : Graph n) (L : List (Fin n)) (x : Fin n)
    (free : ∀ z∈L,¬G.adj x z=true) : G.degreeIn L x=0 := by
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter]
  have gone : L.filter (G.adj x)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨h,tag⟩ := List.mem_filter.mp hz
    exact free z h tag
  rw [gone]
  rfl

private theorem single_degree {n : Nat} (G : Graph n) (L : List (Fin n)) (x : Fin n)
    (once : L.Nodup) (unique : ∀ y∈L,∀ z∈L,G.adj x y=true → G.adj x z=true → y=z) :
    G.degreeIn L x≤1 := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (once.filter _)]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨aMem,aEdge⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  obtain ⟨bMem,bEdge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  exact unique a aMem b bMem aEdge bEdge

theorem paid {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    (X Y : List (Fin n)) (once : X.Nodup)
    (inside : ∀ x∈X,x∉Set.range f ∧ 2≤(attachments G f x).card)
    (outside : ∀ y∈Y,y∉Set.range f ∧ (attachments G f y).card≤1) :
    let K := (List.finRange 11).map f
    G.edgeCountIn X=0 ∧ G.cutCount (X++Y) K+G.cutCount Y X≤11*X.length+Y.length := by
  intro K
  have silent (x : Fin n) (hx : x∈X) : G.degreeIn X x≤0 := by
    apply Nat.le_of_eq
    apply none_degree
    intro z hz
    exact no_touch G f clique avoid (inside x hx).1 (inside z hz).1
      (inside x hx).2 (by have := (inside z hz).2;omega)
  have emptyCount := C13CliqueEdgeLedger.sum_cap X (G.degreeIn X) 0 silent
  rw [←C13CliqueEdgeLedger.two_times G X,Nat.zero_mul] at emptyCount
  have Kdegree (x : Fin n) : G.degreeIn K x=(attachments G f x).card :=
    C13CliqueEdgeLedger.degree_row G f x
  have eachX (x : Fin n) : G.degreeIn K x≤11 := by
    rw [Kdegree]
    simpa using Finset.card_le_univ (attachments G f x)
  have eachY (y : Fin n) (hy : y∈Y) : G.degreeIn K y+G.degreeIn X y≤1 := by
    have one := (outside y hy).2
    by_cases live : 0<(attachments G f y).card
    · have zero : G.degreeIn X y=0 := by
        apply none_degree
        intro x hx edge
        exact no_touch G f clique avoid (inside x hx).1 (outside y hy).1
          (inside x hx).2 live ((G.symm _ _).trans edge)
      rw [Kdegree,zero]
      omega
    have unique : G.degreeIn X y≤1 := by
      apply single_degree G X y once
      intro x hx z hz yx yz
      exact common G f clique avoid (inside x hx).1 (outside y hy).1 (inside z hz).1
        (inside x hx).2 (inside z hz).2 ((G.symm _ _).trans yx) yz
    rw [Kdegree]
    omega
  have xPaid := C13CliqueEdgeLedger.sum_cap X (G.degreeIn K) 11 (fun x _=>eachX x)
  have yPaid := C13CliqueEdgeLedger.sum_cap Y
    (fun y=>G.degreeIn K y+G.degreeIn X y) 1 eachY
  have decompose (L : List (Fin n)) : (L.map (fun y=>G.degreeIn K y+G.degreeIn X y)).sum=
      (L.map (G.degreeIn K)).sum+(L.map (G.degreeIn X)).sum := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  rw [decompose,Nat.one_mul] at yPaid
  unfold Graph.cutCount
  rw [List.map_append,List.sum_append]
  omega

#print axioms paid
end Erdos556External.C13CliqueElevenMarkBudget
