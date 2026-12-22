module
import all Erdos556External.MajorityCutEvenPaths291
import all Erdos556External.DisjointSixPaths

/-! Private R70 common six/eight-edge packet packing, Christian Hissibini.
Source r85 coupled forest stocks. Actual recruitment retains h+1 loss in
each part, full vertex disjointness and alternation. Necessary support
for CoupledOddBand291; no new Ramsey domain or helper admission. -/
namespace Erdos556External.DisjointEvenPaths291
open Erdos556 Erdos556Splices DistinctRepresentatives
open DisjointSixPaths (removal_loss)
set_option autoImplicit false

structure Packet {N : Nat} (h : Nat) (colour : EdgeColouring N) (part : Fin N → Bool)
    (red green : Fin 3) (preferred : Fin 3 → Bool) where
  shade : Fin 3
  choice : shade=red ∨ shade=green
  vertices : List (Fin N)
  simple : Simple (fun x y => colour x y=shade) vertices
  size : vertices.length=2*h+1
  start : Fin N
  first : vertices.head?=some start
  startPart : part start=preferred shade
  loss : ∀ b,(vertices.filter (fun x => decide (part x=b))).length≤h+1
  alternates : ∀ (i : Nat) (hi : i<vertices.length),
    part vertices[i]=(if i%2=0 then preferred shade else !(preferred shade))

/-- The exact invariant (h+1)k+3h leaves 4h+1 vertices at every extraction. -/
theorem recruit {N : Nat} (h : Nat) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green) (preferred : Fin 3 → Bool)
    (k : Nat) (left right : List (Fin N)) (distinct : (left++right).Nodup)
    (leftPart : ∀ x∈left,part x=true) (rightPart : ∀ x∈right,part x=false)
    (palette : ∀ x∈left,∀ y∈right,colour x y=red ∨ colour x y=green)
    (leftStock : (h+1)*k+3*h≤left.length) (rightStock : (h+1)*k+3*h≤right.length) :
    ∃ packets : List (Packet h colour part red green preferred),packets.length=k ∧
      (packets.map Packet.vertices).flatten.Nodup ∧
      ∀ p∈packets,p.vertices⊆left++right := by
  classical
  induction k generalizing left right with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    simp only [Nat.mul_succ] at leftStock rightStock
    obtain ⟨c,vertices,start,choice,simple,size,first,correct,inside,loss,alternates⟩ :=
      MajorityCutEvenPaths291.recruit h colour symmetric part red green different left right distinct leftPart rightPart palette
        (by omega) (by omega) preferred
    let packet : Packet h colour part red green preferred := {
      shade := c
      choice := choice
      vertices := vertices
      simple := simple
      size := size
      start := start
      first := first
      startPart := correct
      loss := loss
      alternates := alternates }
    let left' := available left vertices
    let right' := available right vertices
    have lsub : left'⊆left := fun x hx => ((mem_available x left vertices).mp hx).1
    have rsub : right'⊆right := fun x hx => ((mem_available x right vertices).mp hx).1
    have lLoss := removal_loss part true left vertices (List.nodup_append.mp distinct).1 leftPart (h+1) (loss true)
    have rLoss := removal_loss part false right vertices (List.nodup_append.mp distinct).2.1 rightPart (h+1) (loss false)
    have remaining : (left'++right').Nodup := by
      apply List.nodup_append.mpr
      refine ⟨(List.nodup_append.mp distinct).1.filter _,(List.nodup_append.mp distinct).2.1.filter _,?_⟩
      intro x hx y hy
      exact (List.nodup_append.mp distinct).2.2 x (lsub hx) y (rsub hy)
    have leftEnough : (h+1)*k+3*h≤left'.length := by change left.length≤left'.length+(h+1) at lLoss;omega
    have rightEnough : (h+1)*k+3*h≤right'.length := by change right.length≤right'.length+(h+1) at rLoss;omega
    obtain ⟨tail,tailCount,tailND,tailInside⟩ := ih left' right' remaining
      (fun x hx => leftPart x (lsub hx)) (fun x hx => rightPart x (rsub hx))
      (fun x hx y hy => palette x (lsub hx) y (rsub hy)) leftEnough rightEnough
    have fresh : ∀ x∈(tail.map Packet.vertices).flatten,x∉vertices := by
      intro x hx
      obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨p,hp,equal⟩ := List.mem_map.mp hy
      rw [←equal] at hx
      have actual := tailInside p hp hx
      rcases List.mem_append.mp actual with leftMem|rightMem
      · exact ((mem_available x left vertices).mp leftMem).2
      · exact ((mem_available x right vertices).mp rightMem).2
    refine ⟨packet::tail,by simp [tailCount],?_,?_⟩
    · change (vertices++(tail.map Packet.vertices).flatten).Nodup
      exact List.nodup_append.mpr ⟨simple.1,tailND,fun x hx y hy same => fresh y hy (same ▸ hx)⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact inside
      · intro x hx
        rcases List.mem_append.mp (tailInside p hp hx) with inLeft|inRight
        · exact List.mem_append_left _ (lsub inLeft)
        · exact List.mem_append_right _ (rsub inRight)

#print axioms Erdos556External.DisjointEvenPaths291.recruit
end Erdos556External.DisjointEvenPaths291
