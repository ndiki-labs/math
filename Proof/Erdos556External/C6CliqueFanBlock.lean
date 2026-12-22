module
public meta import Lean.PrivateName
import all Erdos556External.C6TriangleFanBlock
import all Erdos556External.C6FiveVertexBlock
import Lean

/-! Christian Hissibini. The actual four-vertex clique and its fan.
An extra leaf chord forces a hexagon unless the block has a single
leaf. In that case every constituent meets the restoring square. -/
namespace Erdos556External.C6CliqueFanBlock

open C6SquareBlocks C6MaximalBicliques C6ShortCyclePaths C6FanEdgePaths
open C6StrongInduction C6BlockDisjointnessAdjacent C6TriangleFanBlock SimpleGraph
set_option autoImplicit false
universe u

macro "fiveFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.C6FiveVertexBlock name.getId))

private def list_labels {V : Type u} (xs : List V) (distinct : xs.Nodup) : Fin xs.length ↪ V where
  toFun i := xs[i.val]'(i.isLt)
  inj' := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)

theorem induced {V : Type u} [Finite V] {G : SimpleGraph V} (family : Block G) (H : Fans (graph family))
    (no6 : ¬ HasCycle G 6) {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a)
    {x y : V} (hx : x ∈ (graph family).support) (hy : y ∈ (graph family).support) (xy : G.Adj x y) :
    (graph family).Adj x y := by
  classical
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have coreEdge {v w : V} (hv : v ∈ H.core) (hw : w ∈ H.core) (ne : v ≠ w) : G.Adj v w :=
    sub (H.central hv hw ne)
  have apart {v : V} (core : v ∈ H.core) (l : H.leaves) : v ≠ l.val :=
    fun equal => Set.disjoint_left.1 H.separate core (equal.symm ▸ l.property)
  have secondary (l : H.leaves) : (graph family).Adj a l.val := attachment l ▸ H.at_other l
  have wrong (l : H.leaves) {v w : V} (hv : v ∈ H.core) (hw : w ∈ H.core)
      (vHub : v ≠ H.hub) (wHub : w ≠ H.hub) (va : v ≠ a) (wa : w ≠ a) (vw : v ≠ w)
      (coverCore : ∀ u ∈ H.core, u = H.hub ∨ u = a ∨ u = v ∨ u = w)
      (edge : G.Adj l.val v) : (graph family).Adj l.val v := by
    have onlyLeaf (r : H.leaves) : r.val = l.val := by
      by_contra different
      exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
        edge (coreEdge hv hw vw) (coreEdge hw H.hub_mem wHub) (sub (H.at_hub r))
        (sub (secondary r).symm) (sub (secondary l))
        (by simp [List.nodup_cons, edge.ne, (apart hw l).symm, (apart H.hub_mem l).symm,
          (Ne.symm (show r.val ≠ l.val from different)), (apart ha l).symm, vw, vHub, apart hv r, va, wHub,
          apart hw r, wa, apart H.hub_mem r, hubA, (apart ha r).symm]))
    let f : Fin 5 ↪ V := list_labels [l.val,v,w,H.hub,a]
      (by simp [List.nodup_cons, edge.ne, (apart hw l).symm, (apart H.hub_mem l).symm,
        (apart ha l).symm, vw, vHub, va, wHub, wa, hubA])
    have within : (graph family).support ⊆ Set.range f := by
      intro u supported
      rcases support_cases H supported with isCore | isLeaf
      · rcases coverCore u isCore with atHub | atA | atV | atW
        · exact ⟨3,atHub.symm⟩
        · exact ⟨4,atA.symm⟩
        · exact ⟨1,atV.symm⟩
        · exact ⟨2,atW.symm⟩
      · exact ⟨0,(onlyLeaf ⟨u,isLeaf⟩).symm⟩
    exact absorb_square family edge (coreEdge hv hw vw) (coreEdge hw H.hub_mem wHub)
      (sub (H.at_hub l)) (apart hw l).symm vHub
      (fun i member => (fiveFact% Erdos556External.C6FiveVertexBlock.touches_square) family f within i member)
  have leafCore (l : H.leaves) {v : V} (vCore : v ∈ H.core) (edge : G.Adj l.val v) :
      (graph family).Adj l.val v := by
    rcases onlyCore v vCore with atHub | atA | atB | atC
    · rw [atHub]
      exact (H.at_hub l).symm
    · rw [atA]
      exact (secondary l).symm
    · rw [atB] at edge ⊢
      exact wrong l hb hc hubB.symm hubC.symm ab.symm ac.symm bc onlyCore edge
    · rw [atC] at edge ⊢
      have swapped (u : V) (hu : u ∈ H.core) :
          u = H.hub ∨ u = a ∨ u = c ∨ u = b :=
        (onlyCore u hu).imp id (fun e => e.imp id (fun tail => tail.symm))
      exact wrong l hc hb hubC.symm hubB.symm ac.symm ab.symm bc.symm swapped edge
  rcases support_cases H hx with xCore | xLeaf <;> rcases support_cases H hy with yCore | yLeaf
  · exact H.central xCore yCore xy.ne
  · exact (leafCore ⟨y,yLeaf⟩ xCore xy.symm).symm
  · exact leafCore ⟨x,xLeaf⟩ yCore xy
  let l : H.leaves := ⟨x,xLeaf⟩
  let r : H.leaves := ⟨y,yLeaf⟩
  have xApart {u : V} (hu : u∈H.core) : x≠u := (apart hu l).symm
  have yApart {u : V} (hu : u∈H.core) : y≠u := (apart hu r).symm
  exact False.elim (no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    xy (sub (secondary r).symm) (coreEdge ha hb ab) (coreEdge hb hc bc)
    (coreEdge hc H.hub_mem hubC.symm) (sub (H.at_hub l))
    (by simp [List.nodup_cons,xy.ne,xApart ha,xApart hb,xApart hc,xApart H.hub_mem,
      yApart ha,yApart hb,yApart hc,yApart H.hub_mem,ab,ac,hubA.symm,bc,hubB.symm,hubC.symm])))

private theorem common_neighbours {V : Type u} [Finite V] {G : SimpleGraph V} (family : Block G)
    (H : Fans (graph family)) {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a) {z : V}
    (hz : G.Adj H.hub z) (az : G.Adj a z) : z ∈ (graph family).support := by
  classical
  by_cases someLeaf : H.leaves.Nonempty
  · obtain ⟨v,hv⟩ := someLeaf
    let l : H.leaves := ⟨v,hv⟩
    exact C6FanBicliques.common_neighbours family H l hz ((attachment l).symm ▸ az)
  by_contra outside
  let f : Fin 4 ↪ V := list_labels [H.hub,a,b,c] (by simp [List.nodup_cons,hubA,hubB,hubC,ab,ac,bc])
  have covered : (graph family).support ⊆ Set.range f := by
    intro w hw
    rcases support_cases H hw with core | leaf
    · rcases onlyCore w core with one | two | three | four
      · exact ⟨0,one.symm⟩
      · exact ⟨1,two.symm⟩
      · exact ⟨2,three.symm⟩
      · exact ⟨3,four.symm⟩
    · exact (someLeaf ⟨w,leaf⟩).elim
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have bHub : (graph family).Adj b H.hub := H.central hb H.hub_mem hubB.symm
  have zb : z ≠ b := fun equal => outside (equal.symm ▸ bHub.mem_support_left)
  have absorbed := C6BlockMaximality.absorb_four_core_path family f covered
    ⟨0,rfl⟩ ⟨1,rfl⟩ ⟨2,rfl⟩ hz az.symm (sub (H.central ha hb ab)) (sub bHub) hubA zb
  exact outside absorbed.symm.mem_support_left

/-- The actual clique-fan shape supplies its local geometry and its star cut. -/
theorem retain {V : Type u} [Fintype V] {G : SimpleGraph V} (family : Block G) (H : Fans (graph family))
    (no6 : ¬ HasCycle G 6) {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a) :
    (StronglyInduced G (graph family) ∧ AdjacentThroughThird (graph family)) ∧
    ∃ J : SimpleGraph V, J ≤ graph family ∧ Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J →
        AvoidsShortCyclesOn X (graph family) := by
  classical
  have closed := C6FanStrongInduction.clique family H no6
    (fun hx hy edge => induced family H no6 ha hb hc hubA hubB hubC ab ac bc onlyCore attachment hx hy edge)
    ha hb hc hubA hubB hubC ab ac bc onlyCore attachment
    (fun _ hz az => common_neighbours family H ha hb hc hubA hubB hubC ab ac bc onlyCore attachment hz az)
  have exactCore : H.core.toFinset = ({H.hub,a,b,c} : Finset V) := by
    ext v
    simp only [Set.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨onlyCore v,?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact H.hub_mem
    · exact ha
    · exact hb
    · exact hc
  have count : Nat.card H.core = 4 := by
    have size : H.core.toFinset.card = 4 := by rw [exactCore]; simp [hubA,hubB,hubC,ab,ac,bc]
    simpa only [Set.toFinset_card,Nat.card_eq_fintype_card] using size
  exact ⟨⟨closed,C6FanEdgePaths.through_third H⟩,C6FanEdgePaths.retain H (.inr count) closed⟩

#check induced
#check retain
#print axioms induced
#print axioms retain

end Erdos556External.C6CliqueFanBlock
