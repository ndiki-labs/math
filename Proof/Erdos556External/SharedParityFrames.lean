module
import all Erdos556External.RequiredWitnessSelection
import all Erdos556External.SourceParityAttachments798
import all Erdos556External.TwoColourConcentration

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-HALL-SUPPORTS-ET-PONTS-RARES.md, bridge concentration;
IMPAIRS-BLOC2-COUPLAGE-DES-ORDRES.md, separated codegree blocks.
Recruit both parity attachments on all witnesses remaining after the
separator, then select exactly m, preserving the four marked witnesses
and seven witnesses in each block. Thus the two colours use the same
actual partition, rather than two independently selected partitions.
The cleaned sides, clique ceiling and internal codegrees are premises.
-/
namespace Erdos556External.SharedParityFrames

open Erdos556 Erdos556Splices CommonNeighbourPools BridgeOrders BridgeConcentration

structure Attachment {N : Nat} (vertices family : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) where
  a : Fin N
  b : Fin N
  u : Fin N
  v : Fin N
  aIn : a ∈ vertices
  bIn : b ∈ vertices
  different : a ≠ b
  edge : colour a b=c
  uIn : u ∈ family
  vIn : v ∈ family
  uv : u ≠ v
  exit : colour b u=c
  enter : colour v a=c

theorem recruit_attachment {N m ceiling : Nat} (two : 2 ≤ m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (outside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ family.length)
    (manySides : ∀ i,m+ceiling+2 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < ceiling)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    Nonempty (Attachment (sides 0++sides 1) family colour green) := by
  obtain ⟨i,a,aIn,b,bIn,different,edge,aDegree,bDegree⟩ :=
    SourceParityRecruitment.exists_parity_edge two sides family sidesDistinct familyDistinct
      disjointSides outside manyWitnesses manySides colour symmetric red green
      internalPalette cutPalette cliqueBound cycleFree
  obtain ⟨u,uIn,v,vIn,uv,exit,enter⟩ :=
    SourceParityAttachments798.distinct_attachments family familyDistinct colour symmetric green a b aDegree bDegree
  have included : sides i ⊆ sides 0++sides 1 := by
    intro x hx
    have bound := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=0 := Fin.ext zero
      subst i
      exact List.mem_append_left _ hx
    · have equal : i=1 := Fin.ext one
      subst i
      exact List.mem_append_right _ hx
  exact ⟨⟨a,b,u,v,included aIn,included bIn,different,edge,uIn,vIn,uv,exit,enter⟩⟩

def Shared {N m : Nat} (vertices A B : List (Fin N)) (colour : EdgeColouring N)
    (red green : Fin 3) (f g : Frame N m) : Prop :=
  f.vertices=vertices ∧ g.vertices=f.vertices ∧ f.A ⊆ A ∧ f.B ⊆ B ∧
    g.A=f.A ∧ g.B=f.B ∧ f.colour=colour ∧ g.colour=f.colour ∧
    f.c=red ∧ g.c=green ∧ 7 ≤ f.A.length ∧ 7 ≤ f.B.length

theorem frames_from_attachments {N m : Nat} (large : 18 ≤ m)
    (vertices A B : List (Fin N))
    (verticesDistinct : vertices.Nodup) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (apart : Disjoint A B) (aSeven : 7 ≤ A.length) (bSeven : 7 ≤ B.length)
    (many : m ≤ A.length+B.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (outside : ∀ w ∈ A++B,∀ x ∈ vertices,w ≠ x)
    (internal : ∀ w z,Internal A B w z →
      m+1 ≤ (common vertices colour red w z).length ∧ m+1 ≤ (common vertices colour green w z).length)
    (r : Attachment vertices (A++B) colour red) (s : Attachment vertices (A++B) colour green) :
    ∃ f g : Frame N m,Shared vertices A B colour red green f g := by
  let marks := [r.u,r.v,s.u,s.v]
  have marksSubset : marks ⊆ A++B := by
    intro x hx
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with eq | eq | eq | eq
    · simpa only [eq] using r.uIn
    · simpa only [eq] using r.vIn
    · simpa only [eq] using s.uIn
    · simpa only [eq] using s.vIn
  obtain ⟨P,Q,pDistinct,qDistinct,pSubset,qSubset,size,pSeven,qSeven,kept⟩ :=
    RequiredWitnessSelection.preserve_blocks_and_marks A B marks aDistinct bDistinct apart
      marksSubset m 7 aSeven bSeven (by simp [marks]; omega) many
  have subset : P++Q ⊆ A++B := by
    intro x hx
    rcases List.mem_append.mp hx with p | q
    · exact List.mem_append_left _ (pSubset p)
    · exact List.mem_append_right _ (qSubset q)
  have inherited : ∀ w z,Internal P Q w z → Internal A B w z := by
    intro w z h
    refine ⟨h.1,?_⟩
    rcases h.2 with p | q
    · exact Or.inl ⟨pSubset p.1,pSubset p.2⟩
    · exact Or.inr ⟨qSubset q.1,qSubset q.2⟩
  let make (c : Fin 3) (h : Attachment vertices (A++B) colour c)
      (uKept : h.u ∈ P++Q) (vKept : h.v ∈ P++Q)
      (codegrees : ∀ w z,Internal P Q w z → m+1 ≤ (common vertices colour c w z).length) : Frame N m := {
    vertices := vertices, A := P, B := Q,
    verticesDistinct := verticesDistinct, aDistinct := pDistinct, bDistinct := qDistinct,
    apart := fun x hx y hy => apart x (pSubset hx) y (qSubset hy), size := size,
    aFour := by omega, bFour := by omega, colour := colour, symmetric := symmetric, c := c,
    outside := fun w hw x hx => outside w (subset hw) x hx, internalDegree := codegrees,
    a := h.a, b := h.b, u := h.u, v := h.v,
    aIn := h.aIn, bIn := h.bIn, marksDifferent := h.different, parityEdge := h.edge,
    uIn := uKept, vIn := vKept, uv := h.uv, exit := h.exit, enter := h.enter }
  let f := make red r (kept (by simp [marks])) (kept (by simp [marks]))
    (fun w z h => (internal w z (inherited w z h)).1)
  let g := make green s (kept (by simp [marks])) (kept (by simp [marks]))
    (fun w z h => (internal w z (inherited w z h)).2)
  exact ⟨f,g,rfl,rfl,pSubset,qSubset,rfl,rfl,rfl,rfl,rfl,rfl,pSeven,qSeven⟩

theorem shared_frames_from_sides {N m ceiling : Nat} (large : 18 ≤ m)
    (sides : Fin 2 → List (Fin N)) (A B : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b) (apart : Disjoint A B)
    (aSeven : 7 ≤ A.length) (bSeven : 7 ≤ B.length)
    (outside : ∀ i,∀ w ∈ A++B,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ A.length+B.length)
    (manySides : ∀ i,m+ceiling+2 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ A++B,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < ceiling)
    (internal : ∀ w z,Internal A B w z →
      m+1 ≤ (common (sides 0++sides 1) colour red w z).length ∧
        m+1 ≤ (common (sides 0++sides 1) colour green w z).length)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ f g : Frame N m,Shared (sides 0++sides 1) A B colour red green f g := by
  have familyDistinct : (A++B).Nodup := List.nodup_append.mpr ⟨aDistinct,bDistinct,apart⟩
  have many : m+3 ≤ (A++B).length := by simpa only [List.length_append] using manyWitnesses
  obtain ⟨s⟩ := recruit_attachment (by omega) sides (A++B) sidesDistinct familyDistinct
    disjointSides outside many manySides colour symmetric red green internalPalette cutPalette cliqueBound cycleFree
  obtain ⟨r⟩ := recruit_attachment (by omega) sides (A++B) sidesDistinct familyDistinct
    disjointSides outside many manySides colour symmetric green red
    (by intro i a ha b hb h; exact (internalPalette i a ha b hb h).symm)
    (by intro i a ha w hw; exact (cutPalette i a ha w hw).symm)
    (by intro i xs c h nd sub mono; exact cliqueBound i xs c h.symm nd sub mono) cycleFree
  exact frames_from_attachments large (sides 0++sides 1) A B
    (List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,disjointSides⟩)
    aDistinct bDistinct apart aSeven bSeven (by omega) colour symmetric red green
    (by intro w hw x hx; rcases List.mem_append.mp hx with a | b
        · exact outside 0 w hw x a
        · exact outside 1 w hw x b) internal r s

#check recruit_attachment
#print axioms recruit_attachment
#check frames_from_attachments
#print axioms frames_from_attachments
#check shared_frames_from_sides
#print axioms shared_frames_from_sides

end Erdos556External.SharedParityFrames
