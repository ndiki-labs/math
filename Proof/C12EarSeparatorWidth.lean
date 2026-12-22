module
import all C12EarInsertion
import all C12DenseCliqueAttachment

/-! Christian Hissibini, private. The missing contacts of an exterior
vertex in an augmented cut side pay one vertex per consecutive pair
of the retained ear. -/
namespace Erdos556External.C12EarSeparatorWidth

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12CliqueEar
set_option autoImplicit false

private theorem budget {n r k : Nat} {G : Graph n} {f : Fin r→Fin n} {kp : 1≤k}
    (A : Ear G f k kp) (blocked : Ear G f (k+1) (by omega) → False)
    (U : Set (Fin n)) (interior : Set.range A.interior⊆U)
    {x : Fin n} (inside : x∈U) (off : ∀ j,x≠f j) (fresh : ∀ i,x≠A.interior i)
    (within : (physicalGraph G).neighborSet x⊆U) :
    ∃ M : Set (Fin n),M⊆U ∧ M.ncard=k/2 ∧ x∉M ∧ M⊆Set.range A.interior ∧
      Disjoint ((physicalGraph G).neighborSet x) M := by
  classical
  let lo (i : Fin (k/2)) : Fin k := ⟨2*i.val,by have := i.isLt;omega⟩
  let hi (i : Fin (k/2)) : Fin k := ⟨2*i.val+1,by have := i.isLt;omega⟩
  let pick (i : Fin (k/2)) : Fin k := if G.adj x (A.interior (lo i))=true then hi i else lo i
  have noContact (i : Fin (k/2)) : ¬(physicalGraph G).Adj x (A.interior (pick i)) := by
    change ¬G.adj x (A.interior (pick i))=true
    by_cases hit : G.adj x (A.interior (lo i))=true
    · intro impossible
      have other : G.adj x (A.interior (hi i))=true := by simpa only [pick,ite_eq_left hit] using impossible
      obtain ⟨B⟩ := C12EarInsertion.insert_between A x off fresh (lo i) (hi i) rfl
        ((G.symm _ _).trans hit) other
      exact blocked B
    simpa only [pick,ite_eq_right hit] using hit
  have indexed (i : Fin (k/2)) : (pick i).val/2=i.val := by
    unfold pick
    split_ifs
    · change (2*i.val+1)/2=i.val
      omega
    change (2*i.val)/2=i.val
    omega
  have pickOnce : Function.Injective pick := by
    intro a b eq
    exact Fin.ext ((indexed a).symm.trans ((congrArg (fun i:Fin k=>i.val/2) eq).trans (indexed b)))
  let M := Set.range (A.interior ∘ pick)
  have source : M⊆Set.range A.interior := fun _ ⟨i,eq⟩=>⟨pick i,eq⟩
  have count : M.ncard=k/2 := by
    rw [Set.ncard_range_of_injective (A.distinct.comp pickOnce),Nat.card_eq_fintype_card,Fintype.card_fin]
  exact ⟨M,source.trans interior,count,fun ⟨i,eq⟩=>fresh (pick i) eq.symm,source,
    Set.disjoint_left.mpr (fun y hit ⟨i,eq⟩=>noContact i (show (physicalGraph G).Adj x (A.interior (pick i)) from by
      change A.interior (pick i)=y at eq
      rw [eq]
      exact hit))⟩

theorem side_size {n r k : Nat} {G : Graph n} {f : Fin r→Fin n} {kp : 1≤k}
    (A : Ear G f k kp) (blocked : Ear G f (k+1) (by omega) → False)
    (U : Set (Fin n)) (interior : Set.range A.interior⊆U)
    {x : Fin n} (inside : x∈U) (off : ∀ j,x≠f j) (fresh : ∀ i,x≠A.interior i)
    (within : (physicalGraph G).neighborSet x⊆U) :
    ((physicalGraph G).neighborSet x).ncard+1+k/2≤U.ncard := by
  let H := physicalGraph G
  obtain ⟨M,insideM,size,missing,_,disjoint⟩ := budget A blocked U interior inside off fresh within
  have hM : ({x}:Set (Fin n))∪M⊆U := fun y h=>h.elim (fun eq=>(show y=x from eq).symm ▸ inside) (fun hm=>insideM hm)
  have xApart : Disjoint ({x}:Set (Fin n)) M := Set.disjoint_left.mpr (fun _ eq h=>missing (eq ▸ h))
  have sep : Disjoint (H.neighborSet x) (({x}:Set (Fin n))∪M) := Set.disjoint_left.mpr (by
    intro a near ha
    rcases ha with eq | hm
    · exact H.irrefl (eq ▸ near)
    exact Set.disjoint_left.mp disjoint near hm)
  have count := Set.ncard_le_ncard (Set.union_subset within hM)
  rw [Set.ncard_union_eq sep,Set.ncard_union_eq xApart,Set.ncard_singleton,size] at count
  change (H.neighborSet x).ncard+1+k/2≤U.ncard
  omega

theorem no_extra_miss {n r k : Nat} {G : Graph n} {f : Fin r→Fin n} {kp : 1≤k}
    (A : Ear G f k kp) (blocked : Ear G f (k+1) (by omega) → False)
    (U : Set (Fin n)) (interior : Set.range A.interior⊆U)
    {x y : Fin n} (inside : x∈U) (yIn : y∈U) (different : x≠y)
    (off : ∀ j,x≠f j) (fresh : ∀ i,x≠A.interior i) (yFresh : y∉Set.range A.interior)
    (within : (physicalGraph G).neighborSet x⊆U)
    (tight : U.ncard≤((physicalGraph G).neighborSet x).ncard+1+k/2) :
    G.adj x y=true := by
  by_contra nonedge
  let H := physicalGraph G
  obtain ⟨M,insideM,size,missing,source,disjoint⟩ := budget A blocked U interior inside off fresh within
  have zero y' (h : y'∈({x,y}:Set (Fin n))) : y'∈U :=
    h.elim (fun eq=>(show y'=x from eq).symm ▸ inside) (fun eq=>(show y'=y from eq).symm ▸ yIn)
  have wM : ({x,y}:Set (Fin n))∪M⊆U := Set.union_subset zero insideM
  have wApart : Disjoint ({x,y}:Set (Fin n)) M := Set.disjoint_left.mpr (by
    intro t ht hm
    rcases ht with eq | eq
    · exact missing (eq ▸ hm)
    exact yFresh (source (eq ▸ hm)))
  have sep : Disjoint (H.neighborSet x) (({x,y}:Set (Fin n))∪M) := Set.disjoint_left.mpr (by
    intro a near ha
    rcases ha with (eq | eq) | hm
    · exact H.irrefl (eq ▸ near)
    · exact nonedge (eq ▸ near)
    exact Set.disjoint_left.mp disjoint near hm)
  have count := Set.ncard_le_ncard (Set.union_subset within wM)
  rw [Set.ncard_union_eq sep,Set.ncard_union_eq wApart,Set.ncard_pair different,size] at count
  change U.ncard≤(H.neighborSet x).ncard+1+k/2 at tight
  omega

#print axioms side_size
#print axioms no_extra_miss

end Erdos556External.C12EarSeparatorWidth
