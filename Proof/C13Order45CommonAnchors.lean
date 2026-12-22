module
import all C13ColourAfterOrder44

/-! Christian Hissibini, private. Every chord motif path in the original
return can be used to constrain its anchors and those of marked rows. -/
namespace Erdos556External.C13Order45CommonAnchors

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C12ShortCircumference (relation)
set_option autoImplicit false

theorem coincident {n : Nat} {G : Graph n} (T : Triangular G)
    {x y : Fin n} {d : Nat}
    (P : On (relation G) d x y (Set.range T.route.route.path.vertex))
    {u v : Fin (clique T.a)}
    (first : G.adj x (T.vertices u)=true) (last : G.adj y (T.vertices v)=true)
    (long : threshold T.a≤d) (short : d<T.route.length) : u=v := by
  by_contra distinct
  have clean (i : Fin (d+1)) : P.path.vertex i∉Set.range T.vertices := by
    obtain ⟨j,eq⟩ := P.contained i
    exact eq ▸ T.route.route.exterior j
  exact (Nat.not_le_of_gt short)
    (T.route.minimal d long ⟨x,y,u,v,distinct,first,last,P.path,clean⟩)

theorem noMarkedAttachment {n : Nat} {G : Graph n} (T : Triangular G)
    {q d : Nat} {x z v w : Fin n} (mark : x∈marked T)
    (P : On (relation G) q x z (↑(exterior T) : Set (Fin n)))
    (Q : On (relation G) d v w (Set.range T.route.route.path.vertex))
    {a : Fin (clique T.a)} (anchor : G.adj w (T.vertices a)=true)
    (long : threshold T.a≤q+1+d) (short : q+1+d<T.route.length) :
    ¬(relation G).Adj z v := by
  intro edge
  have apart : Disjoint (↑(exterior T) : Set (Fin n)) (Set.range T.route.route.path.vertex) := by
    apply Set.disjoint_left.mpr
    intro b out
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out
  let R := connect P Q apart edge
  obtain ⟨b,distinct,first⟩ :=
    (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.anchors) T mark a
  have clean (i : Fin (q+1+d+1)) : R.path.vertex i∉Set.range T.vertices := by
    rcases R.contained i with out|⟨j,eq⟩
    · exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out
    exact eq ▸ T.route.route.exterior j
  exact (Nat.not_le_of_gt short)
    (T.route.minimal (q+1+d) long ⟨x,w,b,a,distinct,first,anchor,R.path,clean⟩)

#print axioms coincident
#print axioms noMarkedAttachment
end Erdos556External.C13Order45CommonAnchors
