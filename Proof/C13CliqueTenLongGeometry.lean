module
import all C13CliqueRestrictedEar

/-! Christian Hissibini, private. Geometry of a shortest exterior route
of length at least two at a clique of order ten. -/
namespace Erdos556External.C13CliqueTenLongGeometry

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Multiple {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n) (x : Fin n) :=
  2≤(attachments G f x).card

private theorem different_label {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    {x : Fin n} (many : Multiple G f x) (a : Fin 10) :
    ∃ b,b≠a ∧ G.adj x (f b)=true := by
  obtain ⟨b,mem,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 10)).card<(attachments G f x).card by simp;omega)
  exact ⟨b,by simpa using out,attached mem⟩

theorem disjoint_neighbors {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {x y z : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f) (zOut : z∉Set.range f)
    (left : Multiple G f x) (right : Multiple G f z) (xy : G.adj x y=true) (yz : G.adj y z=true) :
    x=z := by
  by_contra distinct
  obtain ⟨a,b,ne,ax,bz⟩ := distinct_labels left (by omega : 0<(attachments G f z).card)
  obtain ⟨E⟩ := ear_three G f (fun i h=>xOut ⟨i,h.symm⟩)
    (fun i h=>yOut ⟨i,h.symm⟩) (fun i h=>zOut ⟨i,h.symm⟩) distinct xy yz ne ax bz
  exact avoid (C13CliqueEar.cycle_of_ear G f f.injective clique (by decide) E (by decide) (by decide))

theorem length {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    (M : Shortest G f 2) : 11≤M.length := by
  by_contra! brief
  have lower := M.above
  exact avoid (forbidden_length G f clique (by omega) (by omega) M.route)

theorem no_internal_multiple {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (long : 11≤M.length) (i : Fin (M.length+1))
    (positive : 0 < i.val) (before : i.val<M.length) :
    ¬Multiple G f (M.route.path.vertex i) := by
  intro marked
  let R := M.route
  let P := R.path
  by_cases early : 2 ≤ i.val
  · obtain ⟨b,ne,link⟩ := different_label marked R.a
    let part := segment P 0 i (Nat.zero_le _)
    let Q := part.path.reframe P.first rfl
    have clean (j : Fin (i.val+1)) : Q.vertex j∉Set.range f := by
      obtain ⟨k,_,_,same⟩ := part.contained j
      exact same ▸ R.exterior k
    have check := M.minimal i.val early ⟨R.x,P.vertex i,R.a,b,ne.symm,R.first,link,Q,clean⟩
    omega
  obtain ⟨a,ne,link⟩ := different_label marked R.b
  let part := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let Q := part.path.reframe rfl P.last
  have clean (j : Fin (M.length-i.val+1)) : Q.vertex j∉Set.range f := by
    obtain ⟨k,_,_,same⟩ := part.contained j
    exact same ▸ R.exterior k
  have check := M.minimal (M.length-i.val) (by omega) ⟨P.vertex i,R.y,a,R.b,ne,link,R.last,Q,clean⟩
  omega

private def point {n : Nat} (G : Graph n) (z : Fin n) :
    On (relation G) 0 z z ({z} : Set (Fin n)) :=
  ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩

theorem no_early_attachment {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (i : Fin (M.length+1)) (early : 1 ≤ i.val)
    (before : i.val+2≤M.length) (z : Fin n)
    (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (link : G.adj (M.route.path.vertex i) z=true)
    (a b : Fin 10) (atStart : G.adj M.route.x (f a)=true)
    (touch : G.adj z (f b)=true) (distinct : a≠b) : False := by
  let P := M.route.path
  let part := segment P 0 i (Nat.zero_le _)
  have apart : Disjoint (Interval P 0 i) ({z} : Set (Fin n)) := Set.disjoint_left.mpr (by
    rintro _ ⟨j,_,_,eq⟩ rfl
    exact fresh ⟨j,eq⟩)
  let Q := connect part (point G z) apart link
  let path : (relation G).SimplePath (i.val+1) M.route.x z := Q.path.reframe P.first rfl
  have exterior (j : Fin (i.val+1+1)) : path.vertex j∉Set.range f := by
    have h : path.vertex j∈Interval P 0 i∪({z} : Set (Fin n)) := Q.contained j
    rcases h with ⟨k,_,_,eq⟩|eq
    · exact eq ▸ M.route.exterior k
    rw [show path.vertex j=z from eq]
    exact outside
  have minimum := M.minimal (i.val+1) (by omega)
    ⟨M.route.x,z,a,b,distinct,atStart,touch,path,exterior⟩
  omega

theorem no_late_attachment {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (i : Fin (M.length+1)) (early : 2 ≤ i.val)
    (before : i.val<M.length) (z : Fin n)
    (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (link : G.adj z (M.route.path.vertex i)=true)
    (a b : Fin 10) (touch : G.adj z (f a)=true)
    (atEnd : G.adj M.route.y (f b)=true) (distinct : a≠b) : False := by
  let P := M.route.path
  let part := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  have apart : Disjoint ({z} : Set (Fin n)) (Interval P i (Fin.last M.length)) :=
    Disjoint.symm (Set.disjoint_left.mpr (by
      rintro _ ⟨k,_,_,eq⟩ rfl
      exact fresh ⟨k,eq⟩))
  let Q := connect (point G z) part apart link
  let path : (relation G).SimplePath (1+(M.length-i.val)) z M.route.y := Q.path.reframe rfl P.last
  have exterior (j : Fin (1+(M.length-i.val)+1)) : path.vertex j∉Set.range f := by
    have h : path.vertex j∈({z} : Set (Fin n))∪Interval P i (Fin.last M.length) := Q.contained j
    rcases h with eq|⟨k,_,_,eq⟩
    · rw [show path.vertex j=z from eq]
      exact outside
    exact eq ▸ M.route.exterior k
  have minimum := M.minimal (1+(M.length-i.val)) (by omega)
    ⟨z,M.route.y,a,b,distinct,touch,atEnd,path,exterior⟩
  omega

theorem spaced {n : Nat} {G : Graph n} {f : Fin 10 ↪ Fin n}
    (M : Shortest G f 2) (i j : Fin (M.length+1)) (gap : i.val+3≤j.val)
    {z : Fin n} (outside : z∉Set.range f) (fresh : z∉Set.range M.route.path.vertex)
    (first : G.adj (M.route.path.vertex i) z=true) (last : G.adj z (M.route.path.vertex j)=true) :
    False := by
  let P := M.route.path
  let initial := segment P 0 i (Nat.zero_le _)
  let suffix := segment P j (Fin.last M.length) (Nat.le_of_lt_succ j.isLt)
  have clean {s t : Fin (M.length+1)} : Disjoint (Interval P s t) ({z} : Set (Fin n)) :=
    Set.disjoint_left.mpr (by rintro _ ⟨k,_,_,eq⟩ rfl; exact fresh ⟨k,eq⟩)
  let left := connect initial (point G z) clean first
  have split : Disjoint (Interval P 0 i∪{z}) (Interval P j (Fin.last M.length)) :=
    Set.disjoint_union_left.mpr ⟨disjoint P 0 i j (Fin.last M.length) (by omega),clean.symm⟩
  let both := connect left suffix split last
  let path : (relation G).SimplePath (i.val+1+1+(M.length-j.val)) M.route.x M.route.y :=
    both.path.reframe P.first P.last
  have exterior (u : Fin (i.val+1+1+(M.length-j.val)+1)) : path.vertex u∉Set.range f := by
    have h : path.vertex u∈(Interval P 0 i∪({z} : Set (Fin n)))∪Interval P j (Fin.last M.length) :=
      both.contained u
    rcases h with (⟨k,_,_,eq⟩|eq)|⟨k,_,_,eq⟩
    · exact eq ▸ M.route.exterior k
    · rw [show path.vertex u=z from eq]
      exact outside
    exact eq ▸ M.route.exterior k
  have bound := j.isLt
  have lower := M.minimal (i.val+1+1+(M.length-j.val)) (by omega)
    ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,M.route.first,M.route.last,path,exterior⟩
  omega

#print axioms disjoint_neighbors
#print axioms length
#print axioms no_internal_multiple
#print axioms no_early_attachment
#print axioms no_late_attachment
#print axioms spaced
end Erdos556External.C13CliqueTenLongGeometry
