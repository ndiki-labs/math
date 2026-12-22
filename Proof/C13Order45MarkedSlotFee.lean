module
import all C13Order45MaxChord

/-! Christian Hissibini, private. Count the ear positions available to
marked rows with a prescribed exterior return, including the zero return. -/
namespace Erdos556External.C13Order45MarkedSlotFee

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueEarGeometry (slots witnessed)
open C13SmallCliqueMarkedBlocks (threshold)
open C13Order45AnchorProfile (Position Chord active vertex Allowed blocks)
open C13Order45ChordRoutes (distance)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false

def lengthsAt (b : Option (Nat × Nat)) (i j : Nat) : List Nat :=
  distance i j :: (match b with
    | none => []
    | some (a,c) =>
      (if C13Order45AnchorProfile.disjointIntervals i a c j then [distance i a+1+distance c j] else [])++
      (if C13Order45AnchorProfile.disjointIntervals i c a j then [distance i c+1+distance a j] else []))

def permitted (t p q : Nat) (b : Option (Nat × Nat)) (i : Nat) : Bool :=
  [0,p].all (fun j=>([0,q].all (fun s=> !(lengthsAt b i j).any
      (fun d=>decide (t≤s+1+d ∧ s+1+d<p)))))

def count (t p q : Nat) (b : Option (Nat × Nat)) : Nat :=
  ((List.range (p+1)).filter (permitted t p q b)).length

private theorem activeFirst {n : Nat} {G : Graph n} (T : Triangular G) :
    (0 : Position T)∈active T := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨T.route.route.a,?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [show vertex T 0=T.route.route.x from T.route.route.path.first]
    exact T.route.route.first⟩

private theorem activeLast {n : Nat} {G : Graph n} (T : Triangular G) :
    Fin.last T.route.length∈active T := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨T.route.route.b,?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [show vertex T (Fin.last T.route.length)=T.route.route.y from T.route.route.path.last]
    exact T.route.route.last⟩

theorem countSlots {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T))
    {q : Nat} {x z : Fin n} (xMark : x∈marked T) (zMark : z∈marked T)
    (P : On (relation G) q x z (↑(exterior T) : Set (Fin n))) :
    (slots T.route z).card≤count (threshold T.a) T.route.length q
      (C.map (fun c=>(c.a.val,c.b.val))) := by
  classical
  have proj (i j : Position T) : C13Order45AnchorProfile.lengths C i j =
      lengthsAt (C.map (fun c=>(c.a.val,c.b.val))) i.val j.val := by
    cases C <;> rfl
  let listed := (List.range (T.route.length+1)).filter
    (permitted (threshold T.a) T.route.length q (C.map (fun c=>(c.a.val,c.b.val))))
  have sub : slots T.route z⊆listed.toFinset := by
    intro k hk
    obtain ⟨i,rfl,edge⟩ := (witnessed T.route z k).mp hk
    have rules := C13Order45AnchorProfile.markedAllowed T C xMark zMark P i edge
    have fromFirst := rules 0 (activeFirst T)
    have fromLast := rules (Fin.last T.route.length) (activeLast T)
    simp only [blocks,proj,Fin.val_zero,Fin.val_last] at fromFirst fromLast
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr i.isLt,?_⟩
    unfold permitted
    change _=true
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.not_eq_true'] using fromFirst.1,by simpa only [Bool.not_eq_true'] using fromFirst.2⟩,
        Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.not_eq_true'] using fromLast.1,by simpa only [Bool.not_eq_true'] using fromLast.2⟩⟩
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem zero {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T)) {z : Fin n}
    (mark : z∈marked T) :
    (slots T.route z).card≤count (threshold T.a) T.route.length 0
      (C.map (fun c=>(c.a.val,c.b.val))) :=
  countSlots T C mark mark
    ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>(Finset.mem_filter.mp mark).1⟩

theorem endpoint {n q : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T)) {z : Fin n}
    (endAt : z∈C13Order45ReturnCounts.endpoints G (exterior T) (marked T) q) :
    (slots T.route z).card≤count (threshold T.a) T.route.length q
      (C.map (fun c=>(c.a.val,c.b.val))) := by
  obtain ⟨zMark,y,yMark,⟨P⟩⟩ := Finset.mem_filter.mp endAt
  exact countSlots T C yMark zMark ⟨P.path.reverse,fun i=>P.contained (Fin.rev i)⟩

end Erdos556External.C13Order45MarkedSlotFee
