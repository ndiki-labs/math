module
import all Erdos556External.DisjointEvenPaths291
import all Erdos556.WitnessSelection
import Mathlib.Data.List.Flatten

/-! Private R70 unequal actual-side packet selection, Christian Hissibini.
Source r85: keep distinct counts on the two real sides, then select one
colour from their combined actual packet list. No equal-size restriction
or supplied packet family. Necessary support, no helper admission. -/
namespace Erdos556External.TwoSideEvenPaths291
open Erdos556 Erdos556Splices DisjointEvenPaths291
set_option autoImplicit false

theorem select_colour {N k h : Nat} {colour : EdgeColouring N} {part : Fin N → Bool}
    {red green : Fin 3} {preferred : Fin 3 → Bool}
    (packets : List (Packet h colour part red green preferred)) (positive : 0<k)
    (many : 2*k-1≤packets.length) (distinct : (packets.map Packet.vertices).flatten.Nodup) :
    ∃ c, (c=red ∨ c=green) ∧
      ∃ selected : List (Packet h colour part red green preferred),selected.length=k ∧
        selected.Sublist packets ∧ (selected.map Packet.vertices).flatten.Nodup ∧
        ∀ p∈selected,p.shade=c := by
  classical
  have alternatives := WitnessSelection.two_large_filters packets
    (fun p => decide (p.shade=red)) (fun p => decide (p.shade=green)) k positive many
    (by intro p _;rcases p.choice with equal|equal <;> simp [equal])
  have finish (c : Fin 3) (choice : c=red ∨ c=green)
      (enough : k≤(packets.filter (fun p => decide (p.shade=c))).length) :
      ∃ c, (c=red ∨ c=green) ∧
        ∃ selected : List (Packet h colour part red green preferred),selected.length=k ∧
          selected.Sublist packets ∧ (selected.map Packet.vertices).flatten.Nodup ∧
          ∀ p∈selected,p.shade=c := by
    let selected := (packets.filter (fun p => decide (p.shade=c))).take k
    have sub : selected.Sublist packets := (List.take_sublist k _).trans List.filter_sublist
    refine ⟨c,choice,selected,?_,sub,((sub.map Packet.vertices).flatten).nodup distinct,?_⟩
    · simp [selected];omega
    · intro p hp
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hp)).2
  rcases alternatives with redMany|greenMany
  · exact finish red (Or.inl rfl) redMany
  · exact finish green (Or.inr rfl) greenMany

theorem recruit {N : Nat} (h : Nat) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green) (preferred : Fin 3 → Bool)
    (k : Nat) (positive : 0<k) (counts : Bool → Nat)
    (many : 2*k-1≤counts false+counts true) (left right : Bool → List (Fin N))
    (distinct : ∀ side,(left side++right side).Nodup)
    (apart : ∀ x∈left false++right false,∀ y∈left true++right true,x≠y)
    (leftPart : ∀ side,∀ x∈left side,part x=true)
    (rightPart : ∀ side,∀ x∈right side,part x=false)
    (palette : ∀ side,∀ x∈left side,∀ y∈right side,colour x y=red ∨ colour x y=green)
    (leftStock : ∀ side,(h+1)*counts side+3*h≤(left side).length)
    (rightStock : ∀ side,(h+1)*counts side+3*h≤(right side).length) :
    ∃ c, (c=red ∨ c=green) ∧
      ∃ selected : List (Packet h colour part red green preferred),selected.length=k ∧
        (selected.map Packet.vertices).flatten.Nodup ∧
        (∀ p∈selected,p.shade=c) ∧
        ∀ p∈selected,p.vertices⊆left false++right false++left true++right true := by
  obtain ⟨p0,n0,nd0,in0⟩ := DisjointEvenPaths291.recruit h colour symmetric part red green different preferred (counts false)
    (left false) (right false) (distinct false) (leftPart false) (rightPart false) (palette false)
    (leftStock false) (rightStock false)
  obtain ⟨p1,n1,nd1,in1⟩ := DisjointEvenPaths291.recruit h colour symmetric part red green different preferred (counts true)
    (left true) (right true) (distinct true) (leftPart true) (rightPart true) (palette true)
    (leftStock true) (rightStock true)
  have flattenIn (ps : List (Packet h colour part red green preferred)) (host : List (Fin N))
      (inside : ∀ p∈ps,p.vertices⊆host) : (ps.map Packet.vertices).flatten⊆host := by
    intro x hx
    obtain ⟨vs,hvs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp hvs
    exact inside p hp (by simpa only [equal] using hx)
  have allND : ((p0++p1).map Packet.vertices).flatten.Nodup := by
    rw [List.map_append,List.flatten_append]
    exact List.nodup_append.mpr ⟨nd0,nd1,fun x hx y hy => apart x (flattenIn p0 _ in0 hx) y (flattenIn p1 _ in1 hy)⟩
  obtain ⟨c,choice,selected,count,sub,nd,same⟩ := select_colour (p0++p1) positive
    (by simp [n0,n1];omega) allND
  refine ⟨c,choice,selected,count,nd,same,?_⟩
  intro p hp x hx
  rcases List.mem_append.mp (sub.subset hp) with pLeft|pRight
  · exact List.mem_append_left _ (List.mem_append_left _ (in0 p pLeft hx))
  · have member := in1 p pRight hx
    rcases List.mem_append.mp member with leftMem|rightMem
    · exact List.mem_append_left _ (List.mem_append_right _ leftMem)
    · exact List.mem_append_right _ rightMem

#print axioms Erdos556External.TwoSideEvenPaths291.recruit
end Erdos556External.TwoSideEvenPaths291
