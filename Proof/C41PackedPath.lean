module
import all C41PackedBudget
import all Erdos556External.SeparatorGeometry

namespace Erdos556External.C41PackedPath

open SimpleGraph Erdos556.OddWindows Finset
open scoped BigOperators Classical
universe u
set_option autoImplicit false

private theorem append_path {V : Type u} {G : SimpleGraph V} {x y z : V}
    (p : G.Walk x y) (q : G.Walk y z) (hp : p.IsPath) (hq : q.IsPath)
    (intersection : ∀ v,v∈p.support → v∈q.support → v=y) : (p.append q).IsPath := by
  have noStart : y∉q.support.tail := by
    cases q with
    | nil => simp
    | cons edge tail =>
      have no := (Walk.isPath_def _).mp hq
      exact (List.nodup_cons.mp no).1
  rw [Walk.isPath_def,Walk.support_append]
  refine List.nodup_append.mpr ⟨(Walk.isPath_def _).mp hp,
    (List.tail_sublist _).nodup ((Walk.isPath_def _).mp hq),?_⟩
  intro a ha b hb same
  subst b
  exact noStart ((intersection a ha (List.mem_of_mem_tail hb)) ▸ hb)

private theorem before_support {V : Type u} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) {i : Nat} {v : V} (member : v∈(w.take i).support) :
    ∃ j,j≤ i ∧ j≤w.length ∧ w.getVert j=v := by
  obtain ⟨j,eq,less⟩ := Walk.mem_support_iff_exists_getVert.mp member
  rw [Walk.take_length] at less
  have within := le_trans less (min_le_left _ _)
  simp only [Walk.take_getVert,Nat.min_eq_right within] at eq
  exact ⟨j,within,le_trans less (min_le_right _ _),eq⟩

private theorem nonzero {V : Type u} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (different : x≠y) : 0<w.length := by
  cases w with
  | nil => exact (different rfl).elim
  | cons _ _ => simp

private theorem frame {V : Type u} {G : SimpleGraph V} {v x y : V}
    (h : x=y) (w : G.Walk x v) :
    let W : G.Walk y v := h ▸ w
    W.length=w.length ∧ W.support=w.support ∧ (W.IsPath ↔ w.IsPath) := by
  subst y
  simp

/-- A path of `n+n` vertices in one shore, combined with the minimum separator,
provides two distinct good ports joined through that shore by a path of
between `n` and `n + (B.card-(n+n))/n` edges. -/
theorem between {V : Type u} [Fintype V] {n : Nat} (positive : 0<n) (G : SimpleGraph V)
    (B S bad : Finset V) (off : Disjoint B S) (subset : bad⊆S)
    (stable : ∀ x∈B,∀ y,G.Adj x y → y∉S → y∈B)
    (room : n+n+bad.card≤S.card)
    (connected : ∀ U : Set V,U.ncard<S.card → (G.induce Uᶜ).Connected)
    {x y : V} (P0 : G.Walk x y) (simple : P0.IsPath) (exactLength : P0.length+1=n+n)
    (inB : ∀ z∈P0.support,z∈B) :
    ∃ u∈S,∃ v∈S,u∉bad ∧ v∉bad ∧ u≠v ∧
      ∃ a b,∃ W : G.Walk a b,W.IsPath ∧ n≤W.length ∧ W.length≤n+(B.card-(n+n))/n ∧
      (∀ z∈W.support,z∈B) ∧ G.Adj u a ∧ G.Adj v b := by
  classical
  let P : Path G.Adj (n+n) := {
    vertex := fun i => P0.getVert i.val
    injective := by
      intro i j same
      exact Fin.ext (simple.getVert_injOn (by change i.val≤_;have:=i.isLt;omega)
        (by change j.val≤_;have:=j.isLt;omega) same)
    step := by
      intro i
      change G.Adj (P0.getVert i.val) (P0.getVert (i.val+1))
      exact P0.adj_getVert_succ (i:=i.val) (by have:=i.isLt;omega) }
  have along (i : Fin (n+n)) : P.vertex i∈B := inB _ (P0.getVert_mem_support _)
  obtain ⟨ports,legs,valid,apart⟩ := C41PackedRoutes.recruit G P S bad subset
    (fun i hit => Finset.disjoint_left.mp off (along i) hit) room connected
  obtain ⟨i,paid⟩ := C41PackedBudget.balance positive G P B S along stable ports legs
    (fun j => ⟨(valid j).2.2.1,(valid j).2.2.2⟩) apart
  let l := Fin.castAdd n i
  let r := Fin.natAdd n i
  have lr : l≠r := by
    intro same
    have levels := congrArg Fin.val same
    change i.val=n+i.val at levels
    omega
  have legPos (j : Fin (n+n)) : 0<(legs j).length := by
    apply nonzero
    intro eq
    exact Finset.disjoint_left.mp off (along j) (eq.symm ▸ (valid j).1)
  let tip (j : Fin (n+n)) := (legs j).getVert ((legs j).length-1)
  let segment (j : Fin (n+n)) := (legs j).take ((legs j).length-1)
  have prefixIn (j : Fin (n+n)) (w : V) (member : w∈(segment j).support) : w∈B := by
    obtain ⟨k,before,_,eq⟩ := before_support (legs j) member
    have pos := legPos j
    exact eq ▸ C41PackedBudget.stayed (legs j) (valid j).2.2.1 B S (along j) stable
      (valid j).2.2.2.2 (by omega)
  have prefixSub (j : Fin (n+n)) (w : V) (member : w∈(segment j).support) : w∈(legs j).support := by
    apply List.mem_of_mem_take
    simpa only [segment,Walk.support_take] using member
  have tipEdge (j : Fin (n+n)) : G.Adj (ports j) (tip j) := by
    have pos := legPos j
    have next := (legs j).adj_getVert_succ (i:=(legs j).length-1) (by omega)
    simp only [show (legs j).length-1+1=(legs j).length by omega,Walk.getVert_length] at next
    exact next.symm
  let middle := (P0.drop i.val).take n
  have bridge : P.vertex r=(P0.drop i.val).getVert n := by
    rw [Walk.drop_getVert]
    change P0.getVert (n+i.val)=P0.getVert (i.val+n)
    rw [Nat.add_comm]
  let right : G.Walk ((P0.drop i.val).getVert n) (tip r) := bridge ▸ segment r
  have rightSupport : right.support=(segment r).support := (frame bridge (segment r)).2.1
  have rightLength : right.length=(segment r).length := (frame bridge (segment r)).1
  have rightSimple : right.IsPath := (frame bridge (segment r)).2.2.mpr ((valid r).2.2.1.take _)
  have middleSupport (w : V) (hit : w∈middle.support) : w∈P0.support := by
    rw [show middle=(P0.drop i.val).take n from rfl,Walk.support_take,
      Walk.drop_support_eq_support_drop_min] at hit
    exact List.mem_of_mem_drop (List.mem_of_mem_take hit)
  have middleLength : middle.length=n := by
    rw [show middle=(P0.drop i.val).take n from rfl,Walk.take_length,Walk.drop_length]
    have index := i.isLt
    omega
  have middleFront (w : V) (hit : w∈middle.support) : ∃ j : Fin (n+n),P.vertex j=w := by
    obtain ⟨j,eq,less⟩ := Walk.mem_support_iff_exists_getVert.mp (middleSupport w hit)
    exact ⟨⟨j,by omega⟩,eq⟩
  let left := (segment l).reverse
  have leftSub (w : V) (hit : w∈left.support) : w∈(segment l).support := by
    simpa only [left,Walk.support_reverse,List.mem_reverse] using hit
  have leftIn (w : V) (hit : w∈left.support) : w∈B := prefixIn l w (leftSub w hit)
  have leftSimple : left.IsPath := ((valid l).2.2.1.take _).reverse
  have middleSimple : middle.IsPath := (simple.drop _).take _
  let first := left.append middle
  have firstSimple : first.IsPath := append_path left middle leftSimple middleSimple (by
    intro z hz H
    obtain ⟨j,same⟩ := middleFront z H
    have touch := (valid l).2.2.2.1 j (same.symm ▸ prefixSub l z (leftSub z hz))
    subst j
    exact same.symm)
  let W := first.append right
  have wSimple : W.IsPath := append_path first right firstSimple rightSimple (by
    intro z hz H
    rw [Walk.support_append] at hz
    rw [rightSupport] at H
    have endHere := prefixSub r z H
    rcases List.mem_append.mp hz with leftHit|midHit
    · exact (apart l r lr z (prefixSub l z (leftSub z leftHit)) endHere).elim
    obtain ⟨j,same⟩ := middleFront z (List.mem_of_mem_tail midHit)
    have touch := (valid r).2.2.2.1 j (same.symm ▸ endHere)
    subst j
    exact same.symm.trans bridge)
  have length : W.length=(legs l).length-1+n+((legs r).length-1) := by
    simp only [W,first,left,Walk.length_append,Walk.length_reverse,rightLength,middleLength,
      segment,Walk.take_length,Nat.min_eq_left (Nat.sub_le _ _)]
  refine ⟨ports l,(valid l).1,ports r,(valid r).1,(valid l).2.1,(valid r).2.1,
    fun same => lr (ports.injective same),tip l,tip r,W,wSimple,by omega,?_,?_,tipEdge l,tipEdge r⟩
  · change (legs l).length-1+((legs r).length-1)≤(B.card-(n+n))/n at paid
    omega
  intro z hz
  rw [show W=first.append right from rfl,Walk.support_append,
    show first=left.append middle from rfl,Walk.support_append] at hz
  rcases List.mem_append.mp hz with hit|hit
  · rcases List.mem_append.mp hit with before|center
    · exact leftIn z before
    exact inB z (middleSupport z (List.mem_of_mem_tail center))
  exact prefixIn r z (rightSupport ▸ List.mem_of_mem_tail hit)

#print axioms between
end Erdos556External.C41PackedPath
