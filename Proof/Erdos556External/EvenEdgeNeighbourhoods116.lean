module
import all Erdos556External.BicycleCyclePair
import all Erdos556External.BipartiteShortPaths

/-! Christian Hissibini. The actual bipartite cut between the two
neighbourhoods of an edge, with the two endpoints removed. A path in
this cut closes with the original edge to a cycle in the actual graph. -/
namespace Erdos556External.EvenEdgeNeighbourhoods116

open SimpleGraph Erdos556.OddWindows Erdos556.IndexedPaths
open LayerRoutes ActualOddBase
set_option autoImplicit false
universe u

def NoTriangle {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ P : Path G.Adj 3, ¬ G.Adj (P.vertex 2) (P.vertex 0)

def side {V : Type u} (G : SimpleGraph V) (a b : V) : Set V :=
  {z | G.Adj a z ∧ z ≠ b}

def cut {V : Type u} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧
    ((x ∈ side G a b ∧ y ∈ side G b a) ∨ (x ∈ side G b a ∧ y ∈ side G a b))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩⟩
  loopless := ⟨fun _ edge => G.irrefl edge.1⟩

theorem rules_out_triangle {V : Type u} {G : SimpleGraph V} (absent : NoTriangle G)
    {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) : False := by
  let P : Path G.Adj 3 := ofList [x,y,z]
    ⟨by simp [List.nodup_cons,xy.ne,zx.ne',yz.ne],.cons xy (.cons yz (.single _))⟩ rfl
  exact absent P zx

theorem sides_disjoint {V : Type u} {G : SimpleGraph V} (absent : NoTriangle G)
    {a b : V} (ab : G.Adj a b) : Disjoint (side G a b) (side G b a) := by
  apply Set.disjoint_left.2
  intro x inA inB
  exact rules_out_triangle absent ab inB.1 inA.1.symm

theorem side_independent {V : Type u} {G : SimpleGraph V} (absent : NoTriangle G)
    {a b x y : V} (hx : x ∈ side G a b) (hy : y ∈ side G a b) : ¬ G.Adj x y :=
  fun edge => rules_out_triangle absent hx.1 edge hy.1.symm

private theorem outside_ends {V : Type u} {G : SimpleGraph V} {a b x : V}
    (whereAt : x ∈ side G a b ∨ x ∈ side G b a) : x ≠ a ∧ x ≠ b := by
  rcases whereAt with left | right
  · exact ⟨left.1.ne',left.2⟩
  · exact ⟨right.2,right.1.ne'⟩

private theorem vertices_on_sides {V : Type u} {G : SimpleGraph V} {a b : V} {p : Nat}
    (positive : 0 < p) (P : Path (cut G a b).Adj (p+1)) (i : Fin (p+1)) :
    P.vertex i ∈ side G a b ∨ P.vertex i ∈ side G b a := by
  by_cases before : i.val < p
  · have step := P.step ⟨i.val,before⟩
    exact step.2.elim (fun loc => .inl loc.1) (fun loc => .inr loc.1)
  · have last : i = ⟨p-1+1,by omega⟩ := by
      apply Fin.ext
      change i.val=p-1+1
      have bound := i.isLt
      omega
    have step := P.step ⟨p-1,by omega⟩
    rw [last]
    exact step.2.elim (fun loc => .inr loc.2) (fun loc => .inl loc.2)

private theorem close_oriented {V : Type u} [Fintype V] {G : SimpleGraph V} {a b : V}
    (ab : G.Adj a b) {p : Nat} (positive : 0 < p) (P : Path (cut G a b).Adj (p+1))
    (first : P.vertex ⟨0,by omega⟩ ∈ side G a b)
    (last : P.vertex ⟨p,by omega⟩ ∈ side G b a) : (labelled G).HasCycleLength (p+3) := by
  classical
  let Q : Path G.Adj (p+1) := ⟨P.vertex,P.injective,fun i => (P.step i).1⟩
  let pool := List.ofFn P.vertex
  let route : Route G.Adj pool p (P.vertex ⟨0,by omega⟩) (P.vertex ⟨p,by omega⟩) :=
    ⟨Q,rfl,rfl,fun i => List.mem_ofFn.2 ⟨i,rfl⟩⟩
  have excludes {x : V} (found : x ∈ pool) : x ≠ a ∧ x ≠ b := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 found
    exact outside_ends (vertices_on_sides positive P i)
  obtain ⟨joined⟩ := attach_two_ends route a b (fun found => (excludes found).1 rfl)
    (fun found => (excludes found).2 rfl) ab.ne first.1 last.1.symm
  let indexed := BicycleCyclePair.labelledPath G joined.path
  have close : (labelled G).Adj (indexed.vertex ⟨p+2,by omega⟩) (indexed.vertex ⟨0,by omega⟩) := by
    change G.Adj ((Fintype.equivFin V).symm ((Fintype.equivFin V) (joined.path.vertex ⟨p+2,by omega⟩)))
      ((Fintype.equivFin V).symm ((Fintype.equivFin V) (joined.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,joined.starts,joined.ends] using ab.symm
  exact ⟨indexed.vertex,indexed.injective,(labelled G).cycle_embedding_of_closed_path indexed close⟩

/-- For every odd edge count, close a path in the edge's actual neighbourhood cut.
In particular one edge gives a quadrilateral and (2c+1) gives a (2c+4)-cycle. -/
theorem close_path {V : Type u} [Fintype V] {G : SimpleGraph V} {a b : V}
    (ab : G.Adj a b) (absent : NoTriangle G) {p : Nat} (odd : p%2=1)
    (P : Path (cut G a b).Adj (p+1)) : (labelled G).HasCycleLength (p+3) := by
  classical
  have disjoint := sides_disjoint absent ab
  let part (x : V) := decide (x ∈ side G a b)
  have proper (x y : V) (edge : (cut G a b).Adj x y) : part x ≠ part y := by
    rcases edge.2 with left | right
    · have yNot : y ∉ side G a b := fun hit => Set.disjoint_left.1 disjoint hit left.2
      simp [part,left.1,yNot]
    · have xNot : x ∉ side G a b := fun hit => Set.disjoint_left.1 disjoint hit right.1
      simp [part,xNot,right.2]
  have parity := BipartiteShortPaths.path_parity (cut G a b) part proper P
  have different : part (P.vertex ⟨0,by omega⟩) ≠ part (P.vertex ⟨p,by omega⟩) := by
    intro equal
    have even : p%2=0 := by simpa only [BipartiteLayerTransport.parity,ite_eq_left equal] using parity
    omega
  have first := vertices_on_sides (by omega : 0 < p) P ⟨0,by omega⟩
  have last := vertices_on_sides (by omega : 0 < p) P ⟨p,by omega⟩
  rcases first with leftFirst | rightFirst <;> rcases last with leftLast | rightLast
  · have firstBit : part (P.vertex ⟨0,by omega⟩)=true := decide_eq_true leftFirst
    have lastBit : part (P.vertex ⟨p,by omega⟩)=true := decide_eq_true leftLast
    exact (different (firstBit.trans lastBit.symm)).elim
  · exact close_oriented ab (by omega) P leftFirst rightLast
  · let Q : Path (cut G b a).Adj (p+1) := ⟨P.vertex,P.injective,fun i => ⟨(P.step i).1,(P.step i).2.symm⟩⟩
    exact close_oriented ab.symm (by omega) Q rightFirst leftLast
  · have firstNot : P.vertex ⟨0,by omega⟩ ∉ side G a b := fun hit => Set.disjoint_left.1 disjoint hit rightFirst
    have lastNot : P.vertex ⟨p,by omega⟩ ∉ side G a b := fun hit => Set.disjoint_left.1 disjoint hit rightLast
    have firstBit : part (P.vertex ⟨0,by omega⟩)=false := decide_eq_false firstNot
    have lastBit : part (P.vertex ⟨p,by omega⟩)=false := decide_eq_false lastNot
    exact (different (firstBit.trans lastBit.symm)).elim

/-- The exact absent path in the bipartite graph used by the extremal estimate. -/
theorem path_free {V : Type u} [Fintype V] {G : SimpleGraph V} {a b : V} (ab : G.Adj a b)
    (absent : NoTriangle G) (c : Nat) (absentCycle : ¬ (labelled G).HasCycleLength (2*c+4)) :
    ¬ Nonempty (Path (cut G a b).Adj (2*c+2)) := by
  rintro ⟨P⟩
  exact absentCycle (close_path ab absent (p := 2*c+1) (by omega) P)

#check sides_disjoint
#check side_independent
#check close_path
#check path_free
#print axioms sides_disjoint
#print axioms side_independent
#print axioms close_path
#print axioms path_free

end Erdos556External.EvenEdgeNeighbourhoods116
