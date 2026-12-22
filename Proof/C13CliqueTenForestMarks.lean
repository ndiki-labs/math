module
import all C13CliqueTenForest
import all C13CliqueTenShortEars

/-! Christian Hissibini, private. In an acyclic exterior with no long
return, a component containing two marked vertices has no other
attachment, and at most one two-vertex component has two heavy ends. -/
namespace Erdos556External.C13CliqueTenForestMarks

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
open C13CliqueTenForest SimpleGraph
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}

abbrev Vertex (f : Fin 10 ↪ Fin n) := ↥(Set.range f)ᶜ

abbrev Component (G : Graph n) (f : Fin 10 ↪ Fin n) := (graph G f).ConnectedComponent

noncomputable def vertices (C : Component G f) : Finset (Vertex f) := by
  classical
  exact Finset.univ.filter (fun x=>x∈C.supp)

theorem in_support (C : Component G f) (x : Vertex f) : x∈vertices C ↔ x∈C.supp := by
  simp [vertices]

theorem memberOf (C : Component G f) (x : Vertex f) :
    x∈vertices C ↔ (graph G f).connectedComponentMk x=C := by
  rw [in_support,ConnectedComponent.mem_supp_iff]

abbrev contacts (G : Graph n) (f : Fin 10 ↪ Fin n) (x : Vertex f) :=
  (attachments G f x.val).card

theorem adjacency {x y : Vertex f} (reachable : (graph G f).Reachable x y) (ne : x≠y)
    {a b : Fin 10} (different : a≠b) (xa : G.adj x.val (f a)=true) (yb : G.adj y.val (f b)=true)
    (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) : (graph G f).Adj x y := by
  obtain ⟨P,simple,_⟩ := reachable.exists_path_of_dist
  have positive : 0<P.length := by
    by_contra! zero
    exact ne (simple.nil_iff_eq.mp (Walk.length_eq_zero_iff.mp (by omega : P.length=0)))
  have bound : P.length≤1 := by
    by_contra! long
    apply noLong
    let q (i : Fin (P.length+1)) : Fin n := (P.getVert i.val).val
    let Q : (relation G).SimplePath P.length x.val y.val :=
      ⟨q,(fun i j eq=>Fin.ext (simple.getVert_injOn (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) (Subtype.ext eq))),
        congrArg Subtype.val P.getVert_zero,congrArg Subtype.val P.getVert_length,
        fun i=>P.adj_getVert_succ i.isLt⟩
    exact ⟨P.length,long,⟨⟨x.val,y.val,a,b,different,xa,yb,Q,fun i=>(P.getVert i.val).property⟩⟩⟩
  have one : P.length=1 := by omega
  have edge := P.adj_getVert_succ (i:=0) positive
  change (graph G f).Adj (P.getVert 0) (P.getVert 1) at edge
  rw [P.getVert_zero,←one,P.getVert_length] at edge
  exact edge

theorem no_third {C : Component G f} {x y z : Vertex f}
    (hx : x∈vertices C) (hy : y∈vertices C) (hz : z∈vertices C)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (mx : 2≤contacts G f x) (my : 2≤contacts G f y)
    (live : 0<contacts G f z)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  have inC (t : Vertex f) (here : t∈vertices C) : t∈C.supp := (in_support C t).mp here
  have contact (t : Vertex f) (ht : t∈vertices C) (ne : t≠z) (mark : 2≤contacts G f t) :
      (graph G f).Adj t z := by
    obtain ⟨a,b,neLabel,ta,zb⟩ := distinct_labels mark live
    exact adjacency (C.reachable_of_mem_supp (inC t ht) (inC z hz)) ne neLabel ta zb noLong
  have reachX := contact x hx xz mx
  have reachY := contact y hy yz my
  have same := disjoint_neighbors G f clique avoid x.property z.property y.property mx my reachX reachY.symm
  exact xy (Subtype.ext same)

noncomputable def exceptional (C : Component G f) : Prop :=
  (vertices C).card=2 ∧ ∀ x∈vertices C,4≤contacts G f x

theorem exceptional_unique {C D : Component G f}
    (left : exceptional C) (right : exceptional D) (ne : C≠D)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < (vertices C).card by rw [left.1];decide)
  obtain ⟨z,hz,w,hw,zw⟩ := Finset.one_lt_card.mp (show 1 < (vertices D).card by rw [right.1];decide)
  have crossing {a b : Vertex f} (aC : a∈vertices C) (bD : b∈vertices D) : a.val≠b.val := by
    intro same
    have equal : a=b := Subtype.ext same
    exact ne (((memberOf C a).mp aC).symm.trans (equal.symm ▸ (memberOf D b).mp bD))
  have hit {T : Component G f} {a b : Vertex f} (ha : a∈vertices T) (hb : b∈vertices T)
      (ne : a≠b) (left : 4≤contacts G f a) (right : 4≤contacts G f b) :
      (graph G f).Adj a b := by
    obtain ⟨i,j,neq,ai,bj⟩ := distinct_labels (show 2≤contacts G f a by omega)
      (show 0<contacts G f b by omega)
    exact adjacency (T.reachable_of_mem_supp ((in_support T a).mp ha) ((in_support T b).mp hb)) ne neq ai bj noLong
  have first := hit hx hy xy (left.2 x hx) (left.2 y hy)
  have last := hit hz hw zw (right.2 z hz) (right.2 w hw)
  apply avoid (C13CliqueTenShortEars.closes G f clique first last ?_ ?_
    (left.2 x hx) (left.2 y hy) (right.2 z hz) (right.2 w hw))
  · apply Set.disjoint_left.mpr
    intro t l r
    rcases l with e|e <;> rcases r with h|h
    · exact crossing hx hz (e.symm.trans h)
    · exact crossing hx hw (e.symm.trans h)
    · exact crossing hy hz (e.symm.trans h)
    exact crossing hy hw (e.symm.trans h)
  intro t mem
  rcases mem with (e|e)|(e|e)
  · exact e.symm ▸ x.property
  · exact e.symm ▸ y.property
  · exact e.symm ▸ z.property
  exact e.symm ▸ w.property

#print axioms adjacency
#print axioms no_third
#print axioms exceptional_unique
end Erdos556External.C13CliqueTenForestMarks
