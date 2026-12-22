module
import all Erdos556External.MajorityCutSixPath

/-! Private #556, Christian Hissibini. Source r85 uniform-tail forest
recruitment. Repeat actual six-edge cut paths while retaining the loss
of at most four vertices from EACH part. No forest or cores supplied. -/
namespace Erdos556External.DisjointSixPaths
open Erdos556 Erdos556Splices DistinctRepresentatives
set_option autoImplicit false

theorem removal_loss {V : Type} (part : V → Bool) (b : Bool)
    (stock removed : List V) (distinct : stock.Nodup)
    (inside : ∀ x∈stock,part x=b) (cap : Nat)
    (bound : (removed.filter (fun x => decide (part x=b))).length≤cap) :
    stock.length≤(available stock removed).length+cap := by
  classical
  let spent := stock.filter (fun x => decide (x∈removed))
  have spentDistinct : spent.Nodup := distinct.filter _
  have subset : spent⊆removed.filter (fun x => decide (part x=b)) := by
    intro x hx
    have data := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨of_decide_eq_true data.2,by simpa using inside x data.1⟩
  have count := spentDistinct.length_le_of_subset subset
  have split : stock.length=spent.length+(available stock removed).length := by
    simpa [spent,available,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun x => decide (x∈removed)) (l:=stock))
  omega

structure Packet {N : Nat} (colour : EdgeColouring N) (part : Fin N → Bool)
    (red green : Fin 3) (preferred : Fin 3 → Bool) where
  shade : Fin 3
  choice : shade=red ∨ shade=green
  vertices : List (Fin N)
  simple : Simple (fun x y => colour x y=shade) vertices
  size : vertices.length=7
  start : Fin N
  first : vertices.head?=some start
  startPart : part start=preferred shade
  loss : ∀ b,(vertices.filter (fun x => decide (part x=b))).length≤4
  alternates : ∀ (i : Nat) (hi : i<vertices.length),
    part vertices[i]=(if i%2=0 then preferred shade else !(preferred shade))

/-- Recruit k disjoint actual cut paths. The exact invariant4k+9 in
each part leaves thirteen vertices at every nonempty extraction step. -/
theorem recruit {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green) (preferred : Fin 3 → Bool)
    (k : Nat) (left right : List (Fin N)) (distinct : (left++right).Nodup)
    (leftPart : ∀ x∈left,part x=true) (rightPart : ∀ x∈right,part x=false)
    (palette : ∀ x∈left,∀ y∈right,colour x y=red ∨ colour x y=green)
    (leftStock : 4*k+9≤left.length) (rightStock : 4*k+9≤right.length) :
    ∃ packets : List (Packet colour part red green preferred),packets.length=k ∧
      (packets.map Packet.vertices).flatten.Nodup ∧
      ∀ p∈packets,p.vertices⊆left++right := by
  classical
  induction k generalizing left right with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨c,vertices,start,choice,simple,size,first,correct,inside,loss,alternates⟩ :=
      MajorityCutSixPath.recruit colour symmetric part red green different left right distinct leftPart rightPart palette
        (by omega) (by omega) preferred
    let packet : Packet colour part red green preferred := {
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
    have lLoss := removal_loss part true left vertices (List.nodup_append.mp distinct).1 leftPart 4 (loss true)
    have rLoss := removal_loss part false right vertices (List.nodup_append.mp distinct).2.1 rightPart 4 (loss false)
    have remaining : (left'++right').Nodup := by
      apply List.nodup_append.mpr
      refine ⟨(List.nodup_append.mp distinct).1.filter _,(List.nodup_append.mp distinct).2.1.filter _,?_⟩
      intro x hx y hy
      exact (List.nodup_append.mp distinct).2.2 x (lsub hx) y (rsub hy)
    have leftEnough : 4*k+9≤left'.length := by change left.length≤left'.length+4 at lLoss;omega
    have rightEnough : 4*k+9≤right'.length := by change right.length≤right'.length+4 at rLoss;omega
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

#print axioms Erdos556External.DisjointSixPaths.recruit
end Erdos556External.DisjointSixPaths
