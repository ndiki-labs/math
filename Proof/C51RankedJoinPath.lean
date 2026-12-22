module
import all C51DeficitHamiltonRoute
import all C51PathInserts
import all SeparatorDeficitRank

/-! A Hamiltonian path in the left component gives a ranked path between
the two prescribed separator endpoints. -/
namespace Erdos556External.C51RankedJoinPath

open Erdos556 RamseyC9 Finset EvenSeparatorInsertion LayerRoutes
open scoped Classical BigOperators
set_option autoImplicit false

private theorem one_contact {n h : Nat} (G : Graph n) (A : Finset (Fin n)) (s x : Fin n)
    (room : h+2≤A.card) (few : (missed G A s).card≤h) :
    ∃ a∈A,a≠x ∧ G.Adj s a := by
  classical
  by_contra! absent
  have counted : A⊆insert x (missed G A s) := by
    intro a ha
    by_cases same : a=x
    · exact mem_insert.mpr (Or.inl same)
    exact mem_insert_of_mem (missed_iff.mpr ⟨ha,absent a ha same⟩)
  have le := card_le_card counted
  have hi := card_insert_le x (missed G A s)
  omega

theorem contacts {n h : Nat} (G : Graph n) (A S : Finset (Fin n)) (u v : Fin n)
    (hu : u∈S) (hv : v∈S) (room : h+2≤A.card)
    (budget : (∑ x∈S,(missed G A x).card)≤h) :
    ∃ a∈A,∃ b∈A,a≠b ∧ G.Adj u a ∧ G.Adj v b := by
  classical
  have each (x : Fin n) (hx : x∈S) : (missed G A x).card≤h := by
    have split := sum_erase_add S (fun x => (missed G A x).card) hx
    omega
  obtain ⟨a,ha,_,ua⟩ := one_contact G A u u room (each u hu)
  obtain ⟨b,hb,different,vb⟩ := one_contact G A v a room (each v hv)
  exact ⟨a,ha,b,hb,different.symm,ua,vb⟩

theorem between {n r δ h : Nat} (G : Graph n) (A S : Finset (Fin n)) (u v : Fin n)
    (roomA : 3≤A.card) (disjoint : Disjoint A S) (hu : u∈S) (hv : v∈S) (different : u≠v)
    (roomS : r+2≤S.card)
    (positive : 1≤δ) (minimum : ∀ x∈A,δ≤G.degreeIn A.toList x)
    (deficit : ∀ z,δ≤z → 2*z≤A.card →
      2*(EdgeDeficitBudget.missing G).edgeCountIn A.toList<(A.card-1-z)*z)
    (budget : (∑ x∈S,(missed G A x).card)≤h)
    (insertion : ∀ j,j<r → 2*(h/(S.card-2-r+j+1))+j<A.card-1)
    (links : ∃ a∈A,∃ b∈A,a≠b ∧ G.Adj u a ∧ G.Adj v b) :
    Nonempty (Route G.Adj (A∪S).toList (A.card+r+1) u v) := by
  classical
  obtain ⟨a,ha,b,hb,ab,ua,vb⟩ := links
  obtain ⟨path⟩ := C51DeficitHamiltonRoute.between G A roomA positive minimum deficit a b ha hb ab
  let T := (S.erase u).erase v
  have vStays : v∈S.erase u := mem_erase.mpr ⟨different.symm,hv⟩
  have tSize : T.card=S.card-2 := by
    simp only [T,card_erase_of_mem hu,card_erase_of_mem vStays]
    omega
  have Tsub : T⊆S := (erase_subset _ _).trans (erase_subset _ _)
  have counted : (∑ x∈T,(missed G A x).card)≤h :=
    (sum_le_sum_of_subset_of_nonneg Tsub (fun _ _ _=>Nat.zero_le _)).trans budget
  obtain ⟨f,onT,weight⟩ := SeparatorDeficitRank.rank T (fun z => (missed G A z).card)
  let tail : Fin r↪Fin T.card :=
    ⟨fun i=>⟨T.card-r+i.val,by have h := i.isLt;omega⟩,
      fun _ _ eq=>Fin.ext (by have same := congrArg Fin.val eq; change T.card-r+_ = T.card-r+_ at same; omega)⟩
  let B := tail.trans f
  have onS (i : Fin r) : B i∈S := Tsub (onT (tail i))
  have stayOut (i : Fin r) : B i∉A := fun h => disjoint_left.mp disjoint h (onS i)
  have ranks (i : Fin r) : 2*(missed G A (B i)).card+i.val<A.card-1 := by
    have fits := i.isLt
    have weighed := (weight (tail i)).trans counted
    change (T.card-r+i.val+1)*(missed G A (B i)).card≤h at weighed
    have pos : 0<T.card-r+i.val+1 := by omega
    have less : (missed G A (B i)).card≤h/(T.card-r+i.val+1) :=
      (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact weighed)
    have cap := insertion i.val fits
    rw [←tSize] at cap
    omega
  obtain ⟨grown⟩ := C51PathInserts.insertRanked G A path (by omega) B stayOut ranks
  have fresh (w : Fin n) (hw : w∈S) (offT : w∉T) : w∉(A∪univ.map B).toList := by
    intro member
    rcases mem_union.mp (mem_toList.mp member) with inA | inB
    · exact disjoint_left.mp disjoint inA hw
    · obtain ⟨i,_,eq⟩ := mem_map.mp inB
      exact offT (eq ▸ onT (tail i))
  have freshU := fresh u hu (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
  have freshV := fresh v hv (fun h => (mem_erase.mp h).1 rfl)
  obtain ⟨whole⟩ := attach_two_ends grown u v freshU freshV different ua (G.symmetric vb)
  have subset : u::v::(A∪univ.map B).toList ⊆ (A∪S).toList := by
    intro w hw
    apply mem_toList.mpr
    rcases List.mem_cons.mp hw with rfl | later
    · exact mem_union_right _ hu
    rcases List.mem_cons.mp later with rfl | later
    · exact mem_union_right _ hv
    rcases mem_union.mp (mem_toList.mp later) with inside | used
    · exact mem_union_left _ inside
    obtain ⟨i,_,eq⟩ := mem_map.mp used
    exact mem_union_right _ (eq ▸ onS i)
  have same : A.card-1+r+2=A.card+r+1 := by omega
  exact ⟨same ▸ whole.widen subset⟩

#print axioms contacts
#print axioms between
end Erdos556External.C51RankedJoinPath
