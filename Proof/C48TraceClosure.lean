module
import all EvenTracePath
import all C48DeficitPath
import all EvenPhysicalJoin

/-! Private Erdős #556 collaboration under Christian Hissibini.
Close the traced anchors by a Hamiltonian path on the unused
shore vertices and the two endpoints. -/
namespace Erdos556External.C48TraceClosure

open RamseyC9 Finset EvenTracePath EvenSeparatorInsertion
open scoped Classical
set_option autoImplicit false

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem missing_restrict {n : Nat} (G : Graph n) {X A : Finset (Fin n)} (within : X⊆A) :
    (EdgeDeficitBudget.missing G).edgeCountIn X.toList ≤
      (EdgeDeficitBudget.missing G).edgeCountIn A.toList := by
  classical
  let D := EdgeDeficitBudget.missing G
  let S := A.toList.filter (fun v=>decide (v∈X))
  have perm : X.toList.Perm S := by
    apply (List.perm_ext_iff_of_nodup X.nodup_toList (A.nodup_toList.filter _)).mpr
    intro v
    constructor
    · intro h
      have found := mem_toList.mp h
      exact List.mem_filter.mpr ⟨mem_toList.mpr (within found),decide_eq_true found⟩
    · intro h
      exact mem_toList.mpr (of_decide_eq_true (List.mem_filter.mp h).2)
  rw [D.edgeCountIn_perm perm]
  exact EdgeDeficitBudget.sublist_edges D List.filter_sublist

theorem close {n : Nat} (G : Graph n) (A U T : Finset (Fin n)) {a b : Fin n}
    (P : Trace G (U∪T) a b) (within : U⊆A) (apart : Disjoint A T)
    (first : a∈U) (last : b∈U) (different : a≠b)
    {delta budget : Nat}
    (minDeg : ∀ x∈A,delta≤G.degreeIn A.toList x)
    (size : U.card+1≤A.card) (positive : U.card-2<delta)
    (missing : (EdgeDeficitBudget.missing G).edgeCountIn A.toList≤budget)
    (room : (∀ a,delta-(U.card-2)≤a → 2*a≤A.card-(U.card-2) →
      2*budget<((A.card-(U.card-2))-1-a)*a) ∨
      (A.card-(U.card-2)=31 ∧ 15≤delta-(U.card-2) ∧ budget<119)) :
    Nonempty (RimIn G (A∪T) (A.card+T.card)) := by
  classical
  let X := (U.erase a).erase b
  let remain := A\X
  have removed : X.card=U.card-2 := by
    unfold X
    rw [card_erase_of_mem (mem_erase.mpr ⟨different.symm,last⟩),card_erase_of_mem first]
    omega
  have cover : X⊆A := fun x hx => within ((mem_erase.mp (mem_erase.mp hx).2).2)
  have rCount : remain.card=A.card-(U.card-2) := by
    unfold remain
    rw [card_sdiff,inter_eq_left.mpr cover,removed]
  have aR : a∈remain := mem_sdiff.mpr ⟨within first,fun hx => (mem_erase.mp (mem_erase.mp hx).2).1 rfl⟩
  have bR : b∈remain := mem_sdiff.mpr ⟨within last,fun hx => (mem_erase.mp hx).1 rfl⟩
  have reduced (x : Fin n) (hx : x∈remain) : delta-(U.card-2)≤G.degreeIn remain.toList x := by
    have prev := minDeg x (mem_sdiff.mp hx).1
    have less := card_le_card (inter_subset_left : X ∩ A.filter (G.Adj x)⊆X)
    have filterEq : remain.filter (G.Adj x)=(A.filter (G.Adj x))\X := by
      ext v
      simp [remain,and_assoc,and_left_comm,and_comm]
    rw [degree_card,filterEq,card_sdiff]
    rw [degree_card] at prev
    rw [removed] at less
    omega
  have defect : (EdgeDeficitBudget.missing G).edgeCountIn remain.toList≤budget :=
    (missing_restrict G sdiff_subset).trans missing
  have enough : (∀ x,delta-(U.card-2)≤x → 2*x≤remain.card →
      2*(EdgeDeficitBudget.missing G).edgeCountIn remain.toList<(remain.card-1-x)*x) ∨
      (remain.card=31 ∧ 15≤delta-(U.card-2) ∧ (EdgeDeficitBudget.missing G).edgeCountIn remain.toList<119) := by
    rcases room with legacy|strong
    · left
      intro x low high
      rw [rCount] at high ⊢
      exact (Nat.mul_le_mul_left 2 defect).trans_lt (legacy x low high)
    exact Or.inr ⟨rCount.trans strong.1,strong.2.1,defect.trans_lt strong.2.2⟩
  have uTwo : 2≤U.card := by
    have c : ({a,b} : Finset (Fin n))⊆U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | other
      · exact first
      · exact (mem_singleton.mp other).symm ▸ last
    have pair := card_le_card c
    rw [card_pair different] at pair
    exact pair
  have layout : remain.card=remain.card-1+1 := by omega
  obtain ⟨Q,onR⟩ := C48DeficitPath.prescribed G remain (by omega) (by omega) layout reduced enough b a bR aR different.symm
  have unionSize : (U∪T).card=U.card+T.card :=
    Finset.card_union_of_disjoint (disjoint_of_subset_left within apart)
  have pSize := P.card
  rw [unionSize] at pSize
  have pathOn (i : Fin (P.length+1)) : P.path.vertex i∈A∪T :=
    (mem_union.mp (P.vertex_mem i)).elim
      (fun hx=>mem_union_left _ (within hx)) (fun hx=>mem_union_right _ hx)
  have qPathOn (j : Fin (remain.card-1+1)) : Q.vertex j∈A∪T :=
    mem_union_left _ (mem_sdiff.mp (onR j)).1
  have separated (i : Fin (P.length+1)) (j : Fin (remain.card-1+1))
      (ip : i.val<P.length) (jq : j.val<remain.card-1) : P.path.vertex i≠Q.vertex j := by
    intro eq
    have inR : P.path.vertex i∈remain := eq.symm ▸ onR j
    have inU : P.path.vertex i∈U :=
      (mem_union.mp (P.vertex_mem i)).resolve_right (disjoint_left.mp apart (mem_sdiff.mp inR).1)
    have notB : P.path.vertex i≠b := by
      intro same
      have index := P.path.injective (same.trans P.path.last.symm)
      have value := congrArg Fin.val index
      change i.val=P.length at value
      omega
    have notA : P.path.vertex i≠a := by
      intro same
      have index := Q.injective ((eq.symm.trans same).trans Q.last.symm)
      have value := congrArg Fin.val index
      change j.val=remain.card-1 at value
      omega
    exact (mem_sdiff.mp inR).2 (mem_erase.mpr ⟨notB,mem_erase.mpr ⟨notA,inU⟩⟩)
  have cycle := EvenPhysicalJoin.rim G (A∪T) P.path Q (by omega) (by omega) pathOn qPathOn separated
  have exactLength : P.length+(remain.card-1)=A.card+T.card := by omega
  exact exactLength ▸ cycle

#print axioms close

end Erdos556External.C48TraceClosure
