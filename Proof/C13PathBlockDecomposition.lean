module
public meta import Lean.PrivateName
import all C13BlockEarConfinement
import all Erdos556.IndexedPaths

/-! Christian Hissibini, private. The cut-vertex decomposition specifies
that any outside path meets one block at at most one attachment vertex. -/
namespace Erdos556External.C13PathBlockDecomposition

open RamseyC9
set_option autoImplicit false

macro "c9BlockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition name.getId))

def NoEar {n : Nat} (G : Graph n) (B : VertexSubset n) : Prop :=
  ∀ {length : Nat} {i j : Fin B.order} (path : G.SimplePath length (B.vertex i) (B.vertex j)),
    2≤length → (∀ k : Fin (length+1),0<k.val → k.val<length → ∀ a,B.vertex a≠path.vertex k) →
      i=j

structure Blocks {n : Nat} (G : Graph n) where
  decomposition : G.BlockDecomposition
  sealed : ∀ B,B∈decomposition.blocks → NoEar G B

private theorem attachment {n : Nat} {G : Graph n} {B : VertexSubset n} (sealed : NoEar G B)
    (x : Fin n) (fresh : ∀ k,B.vertex k≠x) (i j : Fin B.order)
    (first : G.Adj x (B.vertex i)) (last : G.Adj x (B.vertex j)) : i=j := by
  by_contra distinct
  have endNe : B.vertex i≠B.vertex j := fun eq=>distinct (B.injective eq)
  let P : Erdos556.OddWindows.Path G.Adj 3 := Erdos556.IndexedPaths.ofList [B.vertex i,x,B.vertex j]
    ⟨by simp [fresh i,(fresh j).symm,endNe],.cons (G.symmetric first) (.cons last (.single _))⟩ rfl
  let Q : G.SimplePath 2 (B.vertex i) (B.vertex j) := ⟨P.vertex,P.injective,rfl,rfl,P.step⟩
  apply distinct (sealed Q (by decide) ?_)
  intro k lower upper a
  have one : k=(⟨1,by decide⟩ : Fin 3) := Fin.ext (by change k.val=1;omega)
  change B.vertex a≠P.vertex k
  rw [one]
  exact fresh a

private theorem lift_no_ear {n : Nat} {G : Graph n} {side : Fin n→Prop}
    [DecidablePred side] (joint : Fin n)
    (only : ∀ x y,side x → ¬side y → G.Adj x y → x=joint)
    (B : VertexSubset ((c9BlockFact% RamseyC9.VertexSubset.select) side).order)
    (sealed : NoEar (G.induced ((c9BlockFact% RamseyC9.VertexSubset.select) side).vertex) B) :
    NoEar G ((c9BlockFact% RamseyC9.VertexSubset.lift) ((c9BlockFact% RamseyC9.VertexSubset.select) side) B) := by
  classical
  intro length i j path long outside
  let S := (c9BlockFact% RamseyC9.VertexSubset.select) side
  have side_of (z : Fin S.order) : side (S.vertex z) :=
    (c9BlockFact% RamseyC9.VertexSubset.select_mem) side z
  have contained := C13BlockEarConfinement.confined path side joint only
    (side_of (B.vertex i)) (side_of (B.vertex j))
  have embeds (k : Fin (length+1)) : ∃ z : Fin S.order,S.vertex z=path.vertex k :=
    (c9BlockFact% RamseyC9.VertexSubset.select_surj) side (contained k)
  let labels (k : Fin (length+1)) := Classical.choose (embeds k)
  have picture (k : Fin (length+1)) : S.vertex (labels k)=path.vertex k :=
    Classical.choose_spec (embeds k)
  have injective : Function.Injective labels := fun a b equal=>
    path.injective ((picture a).symm.trans ((congrArg S.vertex equal).trans (picture b)))
  let route : (G.induced S.vertex).SimplePath length (B.vertex i) (B.vertex j) :=
    ⟨labels,injective,S.injective ((picture _).trans path.first),
      S.injective ((picture _).trans path.last),by
        intro k
        change G.Adj (S.vertex (labels k.castSucc)) (S.vertex (labels k.succ))
        rw [picture,picture]
        exact path.consecutive k⟩
  apply sealed route long
  intro k a b vertex equal
  exact outside k a b vertex ((congrArg S.vertex equal).trans (picture k))

private theorem merge {n : Nat} {G : Graph n} (S : (c9BlockFact% RamseyC9.Graph.VertexSplit) G)
    [DecidablePred ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S)] [DecidablePred ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S)]
    (left : Blocks (G.induced ((c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S)).vertex))
    (right : Blocks (G.induced ((c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S)).vertex)) :
    Nonempty (Blocks G) := by
  let lift (U : VertexSubset n) := (c9BlockFact% RamseyC9.VertexSubset.lift) U
  let A := (c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S)
  let B := (c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S)
  let L := left.decomposition
  let R := right.decomposition
  let pieces := L.blocks.map (lift A)++R.blocks.map (lift B)
  have positions (b : VertexSubset n) (hb : b∈pieces) :
      (∃ x∈L.blocks,lift A x=b) ∨ (∃ x∈R.blocks,lift B x=b) := by
    simpa only [pieces,List.mem_append,List.mem_map] using hb
  have sealed (b : VertexSubset n) (hb : b∈pieces) : NoEar G b := by
    rcases positions b hb with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · refine lift_no_ear ((c9BlockFact% RamseyC9.Graph.VertexSplit.joint) S) ?_ v (left.sealed v hv)
      intro x y hx hy edge
      have yr := (((c9BlockFact% RamseyC9.Graph.VertexSplit.cover) S) y).resolve_left hy
      have xr : ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S) x := Classical.byContradiction fun no=>((c9BlockFact% RamseyC9.Graph.VertexSplit.no_cross) S) hx no yr hy edge
      exact ((c9BlockFact% RamseyC9.Graph.VertexSplit.overlap) S) x hx xr
    refine lift_no_ear ((c9BlockFact% RamseyC9.Graph.VertexSplit.joint) S) ?_ v (right.sealed v hv)
    intro x y hx hy edge
    have yl := (((c9BlockFact% RamseyC9.Graph.VertexSplit.cover) S) y).resolve_right hy
    have xl : ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S) x := Classical.byContradiction fun no=>((c9BlockFact% RamseyC9.Graph.VertexSplit.no_cross) S) yl hy hx no (G.symmetric edge)
    exact ((c9BlockFact% RamseyC9.Graph.VertexSplit.overlap) S) x xl hx
  let D : G.BlockDecomposition := {
    blocks := pieces
    order_ge_two := by
      intro b hb
      rcases positions b hb with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact L.order_ge_two x hx
      exact R.order_ge_two x hx
    connected := by
      intro b hb
      rcases positions b hb with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
      · exact L.connected x hx
      exact R.connected x hx
    vertex_budget := by
      have total := (c9BlockFact% RamseyC9.Graph.VertexSplit.side_orders) S
      have posA := (c9BlockFact% RamseyC9.VertexSubset.select_order_pos) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left_joint) S)
      have posB := (c9BlockFact% RamseyC9.VertexSubset.select_order_pos) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right_joint) S)
      have l := L.vertex_budget
      have r := R.vertex_budget
      simp only [pieces,List.map_append,List.map_map,List.sum_append,Function.comp_def]
      change (L.blocks.map (fun b=>b.order-1)).sum+(R.blocks.map (fun b=>b.order-1)).sum≤n-1
      omega
    edge_sum := by
      rw [(c9BlockFact% RamseyC9.Graph.VertexSplit.edge_count) S,L.edge_sum,R.edge_sum]
      simp only [pieces,List.map_append,List.map_map,List.sum_append,Function.comp_def]
      rfl
    outside_attachment := fun b hb=>attachment (sealed b hb) }
  exact ⟨⟨D,sealed⟩⟩

private theorem single {n : Nat} (G : Graph n) (hn : 2≤n)
    (two : n=2 ∨ G.IsTwoConnected) : Nonempty (Blocks G) := by
  let block : VertexSubset n := ⟨n,id,fun _ _ eq=>eq⟩
  have idGraph : G.induced id=G := by cases G;rfl
  have sealed : NoEar G block := by
    intro length i j path long outside
    let middle : Fin (length+1) := ⟨1,by omega⟩
    exact (outside middle (by change 0<1;decide) (by change 1<length;omega) (path.vertex middle) rfl).elim
  let D : G.BlockDecomposition := {
    blocks := [block]
    order_ge_two := by intro b hb;rw [List.mem_singleton.mp hb];exact hn
    connected := by
      intro b hb
      rw [List.mem_singleton.mp hb]
      simpa only [block,idGraph] using two
    vertex_budget := by simp [block]
    edge_sum := by simpa [block] using congrArg Graph.edgeCount idGraph.symm
    outside_attachment := by
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact attachment sealed }
  refine ⟨⟨D,?_⟩⟩
  intro b hb
  have eq : b=block := List.mem_singleton.mp hb
  subst b
  intro length i j path long outside
  exact sealed path long outside

theorem exists_blocks {n : Nat} (G : Graph n) : Nonempty (Blocks G) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases empty : G.edgeCount=0
    · let D : G.BlockDecomposition := {
        blocks := []
        order_ge_two := by simp
        connected := by simp
        vertex_budget := by simp
        edge_sum := by simpa using empty
        outside_attachment := by simp }
      exact ⟨⟨D,by simp [D]⟩⟩
    have room : 2≤n := by
      apply Nat.le_of_not_lt
      exact fun h=>empty ((c9BlockFact% RamseyC9.Graph.edge_count_zero_of_order_lt_two) G h)
    by_cases size : n=2
    · exact single G room (Or.inl size)
    by_cases two : G.IsTwoConnected
    · exact single G room (Or.inr two)
    obtain ⟨S⟩ := (c9BlockFact% RamseyC9.Graph.exists_vertex_split) G (by omega) two
    obtain ⟨_,_,someRight⟩ := ((c9BlockFact% RamseyC9.Graph.VertexSplit.right_only) S)
    obtain ⟨_,_,someLeft⟩ := ((c9BlockFact% RamseyC9.Graph.VertexSplit.left_only) S)
    obtain ⟨L⟩ := ih _ ((c9BlockFact% RamseyC9.VertexSubset.select_order_lt) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S) someRight)
      (G.induced ((c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.left) S)).vertex)
    obtain ⟨R⟩ := ih _ ((c9BlockFact% RamseyC9.VertexSubset.select_order_lt) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S) someLeft)
      (G.induced ((c9BlockFact% RamseyC9.VertexSubset.select) ((c9BlockFact% RamseyC9.Graph.VertexSplit.right) S)).vertex)
    exact merge S L R

#print axioms exists_blocks
end Erdos556External.C13PathBlockDecomposition
