module
import all C33Basis
import all OddContactSeed
import all OddContactBound

namespace Erdos556External.C33Contact
open Erdos556 RamseyC9 OddContactPath Odd16Ramp
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- On the early orders a maximal odd rim without its next length pays
for its own deletion, including all edges to the complement. -/
private theorem payment {s c : Nat} (low : 65≤s) (top : s<102)
    (lo : 5≤c) (hi : c≤31) (odd : c%2=1) :
    ceiling 16 (s-c)+c*(c/2)/2+OddContactBound.cost c (minimumDegree 16 s) (s-c) ≤ ceiling 16 s := by
  have tables : ∀ j : Fin 102, 65≤j.val → ∀ l : Fin 32, 5≤l.val → l.val%2=1 →
    fastCap 16 (j.val-l.val)+l.val*(l.val/2)/2+
      OddContactBound.cost l.val (minimumDegree 16 j.val) (j.val-l.val)≤fastCap 16 j.val := by
    decide +kernel
  rw [←fastCap_eq (by decide : 16≤16) le_rfl,←fastCap_eq (by decide : 16≤16) le_rfl]
  exact tables ⟨s,top⟩ low ⟨c,by omega⟩ lo odd

theorem early : TeamC33Assembly.ContactBound := by
  intro colour sym red absent K later
  classical
  let G := colourGraph colour sym red
  let V := {v : Fin 129 // v∈K.vertices}
  let H := (InitialCoreConnectivity.actualGraph G).induce {v|v∈K.vertices}
  intro nonbip free
  have size : Nat.card V=K.vertices.length := by
    rw [Nat.card_eq_fintype_card]
    exact ActualCoreComponents.family_order K.vertices K.distinct
  change 102≤Nat.card V
  rw [size]
  by_contra! small
  have stock:=Odd16DegreeBook.stock ⟨K.vertices.length,by omega⟩ later
  change 24≤minimumDegree 16 K.vertices.length ∧ K.vertices.length+8≤4*minimumDegree 16 K.vertices.length at stock
  have tri : TriangleFree G K.vertices := by
    intro x hx y hy z hz a b c
    exact free ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ a (G.symmetric c) b
  have odd : ¬∃ part : V→Bool,∀ x y : V,G.Adj x.val y.val → part x≠part y := by
    rintro ⟨part,ok⟩
    exact nonbip ⟨part,fun x y edge=>ok x y edge⟩
  have avoid : ¬Has G K.vertices 33 := by
    rintro ⟨f,one,_,edge⟩
    exact absent ⟨f,one,red,fun i=>(edge i).2⟩
  obtain ⟨c,lo,hi,par,⟨R⟩⟩ := OddContactSeed.rim K.distinct (K.minimum later)
    (by omega) (by omega) tri odd avoid
  have bound := OddContactBound.bound (ceiling 16) K.distinct (K.minimum later) K.proper
    tri R lo par (by omega)
  exact (not_lt_of_ge (bound.trans (payment later small lo hi par))) K.above

#print axioms early
end Erdos556External.C33Contact
