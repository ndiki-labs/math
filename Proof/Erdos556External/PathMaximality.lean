module
import all Erdos556External.TwoPathExtension

/-! Private necessary graph supports for the maximal-path D3 chain.
Christian Hissibini. No separate scientific unit is claimed for these
supports; the residual-component conclusion remains to be proved. -/
namespace Erdos556External.PathMaximality
open Erdos556.OddWindows
open Erdos556External.PathExtension
open Erdos556External.TwoPathExtension
open Erdos556External.PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

/-- Global longest-path property in the REAL complement of all P.
The finite selector, rather than the final theorem's caller, supplies it. -/
def IsLongestOutside {V:Type u} {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (q:Nat):Prop:=
  ∀r:Nat,∀R:Path edge (r+1),(∀i j,P.vertex i≠R.vertex j) → r ≤ q

private def prependVertex {V:Type u} {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (x:V) (t:Fin (q+2)):V:=
  if first:t.val=0 then x else Q.vertex ⟨t.val-1,by have:=t.isLt;omega⟩

private def prepend {V:Type u} {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (x:V) (fresh:∀i,Q.vertex i≠x)
    (join:edge x (Q.vertex ⟨0,by omega⟩)):Path edge (q+2) where
  vertex:=prependVertex Q x
  injective:=by
    intro a b same
    have aa:=a.isLt
    have bb:=b.isLt
    unfold prependVertex at same
    by_cases a0:a.val=0 <;> by_cases b0:b.val=0
    · exact Fin.ext (by omega)
    · simp only [dite_eq_left a0,dite_eq_right b0] at same
      exact False.elim (fresh _ same.symm)
    · simp only [dite_eq_right a0,dite_eq_left b0] at same
      exact False.elim (fresh _ same)
    · simp only [dite_eq_right a0,dite_eq_right b0] at same
      have indices:=congrArg Fin.val (Q.injective same)
      change a.val-1=b.val-1 at indices
      exact Fin.ext (by omega)
  step:=by
    intro t
    have ht:=t.isLt
    by_cases first:t.val=0
    · have next:¬t.val+1=0:=by omega
      have index:t.val+1-1=0:=by omega
      simpa only [prependVertex,dite_eq_left first,dite_eq_right next,index] using join
    · have next:¬t.val+1=0:=by omega
      have index:t.val+1-1=(t.val-1)+1:=by omega
      simpa only [prependVertex,dite_eq_right first,dite_eq_right next,index] using Q.step ⟨t.val-1,by omega⟩

/-- Every outside neighbour of an end of a longest exterior path lies
on that path. The forbidden extension is built as a real simple path. -/
theorem endpoint_neighbor_on_path {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (symm:∀x y,edge x y → edge y x)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (maximal:IsLongestOutside P q) (x:Outside P)
    (adjacent:edge (Q.vertex ⟨0,by omega⟩) x.val):∃j,Q.vertex j=x.val := by
  classical
  by_contra absent
  have fresh:∀j,Q.vertex j≠x.val:=fun j same=>absent ⟨j,same⟩
  let R:=prepend Q x.val fresh (symm _ _ adjacent)
  have outside:∀i j,P.vertex i≠R.vertex j := by
    intro i j
    change P.vertex i≠prependVertex Q x.val j
    unfold prependVertex
    split
    · exact x.property i
    · exact apart i ⟨j.val-1,by have:=j.isLt;omega⟩
  have more:=maximal (q+1) R outside
  omega

/-- A derived degree budget, from actual neighbours and actual maximality. -/
theorem outside_endpoint_bound {V:Type u} [Fintype V] {edge:V → V → Prop} {p q:Nat}
    (symm:∀x y,edge x y → edge y x)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (maximal:IsLongestOutside P q):outsideContacts P (Q.vertex ⟨0,by omega⟩) ≤ q+1 := by
  classical
  let A:={x:Outside P // edge (Q.vertex ⟨0,by omega⟩) x.val}
  have onPath (a:A):∃j,Q.vertex j=a.val.val:=endpoint_neighbor_on_path symm P Q apart maximal a.val a.property
  let code:A → Fin (q+1):=fun a=>Classical.choose (onPath a)
  have realizes (a:A):Q.vertex (code a)=a.val.val:=Classical.choose_spec (onPath a)
  have injective:Function.Injective code := by
    intro a b same
    apply Subtype.ext
    apply Subtype.ext
    exact (realizes a).symm.trans ((congrArg Q.vertex same).trans (realizes b))
  have count:=Fintype.card_le_of_injective code injective
  simpa only [Fintype.card_fin,outsideContacts,A] using count

theorem outside_last_bound {V:Type u} [Fintype V] {edge:V → V → Prop} {p q:Nat}
    (symm:∀x y,edge x y → edge y x)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (maximal:IsLongestOutside P q):outsideContacts P (Q.vertex ⟨q,by omega⟩) ≤ q+1 := by
  let T:=reversed symm Q
  have separate:∀i j,P.vertex i≠T.vertex j := by
    intro i j
    exact apart i ⟨q-j.val,by have:=j.isLt;omega⟩
  have count:=outside_endpoint_bound symm P T separate maximal
  simpa only [T,reversed,Nat.sub_zero] using count

/-- The q=2 branch is discharged in the actual graph; components with
three vertices are not silently dropped from the later D3 argument. -/
theorem two_edge_extension {V:Type u} [Fintype V] {edge:V → V → Prop} {p δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge 3) (apart:∀i j,P.vertex i≠Q.vertex j)
    (maximal:IsLongestOutside P 2):Extends P := by
  have first:=outside_endpoint_bound symm P Q apart maximal
  have last:=outside_last_bound symm P Q apart maximal
  change outsideContacts P (Q.vertex 0) ≤ 3 at first
  change outsideContacts P (Q.vertex 2) ≤ 3 at last
  have d0:=minimum (Q.vertex 0)
  have d2:=minimum (Q.vertex 2)
  have s0:=degree_split P (Q.vertex 0)
  have s2:=degree_split P (Q.vertex 2)
  have size:=Fintype.card_le_of_injective P.vertex P.injective
  simp only [Fintype.card_fin] at size
  have budget:p+6 ≤ 2*(contacts P (Q.vertex 0)+contacts P (Q.vertex 2)):=by omega
  have different:Q.vertex 0≠Q.vertex 2:=by
    intro same
    have indices:=congrArg Fin.val (Q.injective same)
    change (0:Nat)=2 at indices
    omega
  exact CommonNeighborExtension.extend_through_common symm loopless P (Q.vertex 0) (Q.vertex 2) (Q.vertex 1)
    different (fun i=>apart i 0) (fun i=>apart i 2) (fun i=>apart i 1)
    (Q.step ⟨0,by decide⟩) (Q.step ⟨1,by decide⟩) budget

/-- In absence of extension of P, the longest exterior path is genuinely
large. Both the two-edge case and the exterior alternative of4.7 are used. -/
theorem longest_lower_bound {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (maximal:IsLongestOutside P q) (long:2 ≤ q) (absent:¬Extends P):
    3 ≤ q ∧ p < 6*(q-2) := by
  have three:3 ≤ q := by
    by_contra short
    have equal:q=2:=by omega
    subst q
    exact absent (two_edge_extension symm loopless minimum dense P Q apart maximal)
  refine ⟨three,?_⟩
  by_contra small
  rcases extend_two_paths symm loopless minimum dense P Q apart three (by omega) with ready|outside
  · exact absent ready
  · obtain ⟨d,lower,upper,R,first,last,fresh⟩:=outside
    have more:=maximal (q+d) R fresh
    omega

#check endpoint_neighbor_on_path
#print axioms endpoint_neighbor_on_path
#check two_edge_extension
#print axioms two_edge_extension
#check longest_lower_bound
#print axioms longest_lower_bound
end Erdos556External.PathMaximality
