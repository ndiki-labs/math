module

import all TeamC52Contacts

/-! Private Erdős #556 collaboration under Christian Hissibini.
The actual Hamiltonian insertions in the order-53 boundary argument. -/
namespace Erdos556External.TeamC52InsertBounds

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open TeamC52PairCount TeamC52Contacts TeamC52Insert
open Finset
set_option autoImplicit false

theorem intersection_lower {A B : Finset I}
    (ha : Disjoint A (shift A 1)) (ab : Disjoint (shift A 2) B) :
    2*A.card+B.card≤51+(shift A 1∩B).card := by
  have p := disjoint_shift ha 1
  rw [shift_add,show (1:I)+1=2 by decide] at p
  have cover : shift A 1∪B ⊆ (shift A 2)ᶜ := by
    intro j h
    rw [mem_union] at h
    rw [mem_compl]
    exact fun bad=>h.elim (fun good=>(disjoint_left.mp p good) bad)
      (fun good=>(disjoint_left.mp ab bad) good)
  have lower := card_le_card cover
  have mass := card_union_add_card_inter (shift A 1) B
  rw [card_compl,ZMod.card,shift_card] at lower
  rw [shift_card] at mass
  have := card_independent ha
  omega

theorem with_slot (G : Graph 53) (R : Rim G 51) {a b : Fin 53} {j : I}
    (diff : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (starts : j∈contacts G R a) (ends : j+1∈contacts G R b) :
    ∃ W : Rim G 53, ∀ k,W.vertices k=labels G R (index j) a b k := by
  apply insert G R (index j) a b diff ao bo ab
  · exact (relation G).symmetric (touches.mp starts)
  rw [show cycleStep (index j) 1=index (j+1) from index_step j 1]
  exact touches.mp ends

theorem interior_label (G : Graph 53) (R : Rim G 51) (j : I) (a b : Fin 53)
    (k : Fin 53) (h : k.val<51) :
    labels G R (index j) a b k=R.vertices (index (j+1+(k.val:I))) := by
  unfold labels
  rw [ite_eq_left h,show cycleStep (index j) 1=index (j+1) from index_step j 1,
    index_step]

theorem same_edge (G : Graph 53) (R : Rim G 51) (avoid : ¬G.ContainsCycle 52)
    {a b : Fin 53} (W : Rim G 53) (i j : I)
    (hw : ∀ k,W.vertices k=labels G R (index j) a b k) (gap : i+1≠j) :
    rimDeg G R (i+1)+rimDeg G R (i+2)≤53 := by
  let r : I := i+1-(j+1)
  let k : Nat := r.val
  have rk : (k:I)=r := ZMod.natCast_zmod_val r
  have room : k<50 := by
    have l := ZMod.val_lt r
    by_contra! h
    have eq : k=50 := by change k<51 at l;omega
    have h1 : r=-1 := by rw [←rk,eq];decide
    apply gap
    have h2 := (sub_eq_iff_eq_add.mp h1)
    change i+1 = -1+(j+1) at h2
    rwa [add_comm j 1,←add_assoc,neg_add_cancel,zero_add] at h2
  let s : Fin 53 := ⟨k+1,by omega⟩
  let p : Fin 53 := ⟨k,by omega⟩
  have sp : cycleStep s 52=p := by
    apply Fin.ext
    change (k+1+52)%53=k
    omega
  have ar : j+1+(k:I)=i+1 := by
    rw [rk,add_comm,sub_add_cancel]
  have br : j+1+(s.val:I)=i+2 := by
    change j+1+((k+1:Nat):I)=i+2
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,ar,add_assoc,show (1:I)+1=2 by decide]
  have hp : W.vertices p = R.vertices (index (i+1)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k<51;omega)]
    change R.vertices (index (j+1+(k:I)))=_
    rw [ar]
  have hs : W.vertices s = R.vertices (index (i+2)) := by
    rw [hw,interior_label _ _ _ _ _ _ (by change k+1<51;omega),br]
  obtain ⟨cap,_⟩ := rim_degree G W avoid s
  rw [sp,hp,hs] at cap
  exact cap

theorem general (G : Graph 53) (P : C13HamiltonianPredecessors.Two G)
    (avoid : ¬G.ContainsCycle 52) (i : I) :
    rimDeg G P.retained (i+1)+rimDeg G P.retained (i+2)≤53 := by
  classical
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  have ha : Disjoint A (shift A 1) := separated G P.retained P.first P.freshFirst avoid
  have hb : Disjoint B (shift B 1) := separated G P.retained P.second P.freshSecond avoid
  have ab : Disjoint (shift A 2) B :=
    cross G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid
  have n := intersection_lower ha ab
  have wa := (weight_eq G P.retained P.first P.second P.different P.freshFirst P.freshSecond P.edge)
  change TeamC52Swap.pairWeight G P.first P.second=A.card+B.card+2 at wa
  have p := P.lower
  change 53-3≤TeamC52Swap.pairWeight G P.first P.second at p
  have ca := card_independent ha
  have cb := card_independent hb
  let J := shift A 1∩B
  change 2*A.card+B.card≤51+J.card at n
  have some : ∃ m∈J, m≠i+2 := by
    by_contra! all
    have sub : J⊆{i+2} := fun m hm=>mem_singleton.mpr (all m hm)
    have upper := card_le_card sub
    rw [card_singleton] at upper
    omega
  obtain ⟨m,two,distinct⟩ := some
  have both := mem_inter.mp two
  obtain ⟨W,hw⟩ := with_slot G P.retained P.different P.freshFirst P.freshSecond
    P.edge (shifted.mp both.1) (by simpa using both.2)
  have gap : i+1≠m-1 := by
    intro equ
    have h : m=(i+1)+1 := sub_eq_iff_eq_add.mp equ.symm
    rw [add_assoc,show (1:I)+1=2 by decide] at h
    exact distinct h
  exact same_edge G P.retained avoid W i (m-1) hw gap

#print axioms general

end Erdos556External.TeamC52InsertBounds
