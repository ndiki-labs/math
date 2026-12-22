module
import all Erdos556External.C6ShortCyclePaths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-! Christian Hissibini. A single smallest template for the five-vertex,
minimum-degree-three blocks. Larger instances contain this template
after relabelling the missing-edge matching. The table records only
the interior of a selected complementary path. -/
namespace Erdos556External.C6FiveVertexTemplate

open Erdos556.OddWindows Erdos556.IndexedPaths Erdos556Splices C6ShortCyclePaths SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def adj (a b : Fin 5) : Prop :=
  a ≠ b ∧ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))

instance : DecidableRel adj := fun a b => inferInstanceAs <| Decidable
  (a ≠ b ∧ ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))

private def interiors (a b : Nat) : List (Fin 5) × List (Fin 5) × List (Fin 5) :=
  match a, b with
  | 0, 1 => ([2], [2,4], [2,4,3])
  | 0, 2 => ([4], [3,1], [3,1,4])
  | 0, 3 => ([4], [2,1], [2,1,4])
  | 0, 4 => ([2], [2,1], [2,1,3])
  | 1, 2 => ([4], [3,0], [3,0,4])
  | 1, 3 => ([4], [2,0], [2,0,4])
  | 1, 4 => ([2], [2,0], [2,0,3])
  | 2, 3 => ([0], [0,4], [0,4,1])
  | 2, 4 => ([0], [0,3], [0,3,1])
  | 3, 4 => ([0], [0,2], [0,2,1])
  | _, _ => ([], [], [])

private def listed (a b : Fin 5) (k : Fin 3) : List (Fin 5) :=
  let entries := interiors a.val b.val
  let internal := if k.val = 0 then entries.1 else if k.val = 1 then entries.2.1 else entries.2.2
  a :: (internal ++ [b])

private def vertices (a b : Fin 5) (k : Fin 3) : List (Fin 5) :=
  if a < b then listed a b k else (listed b a k).reverse

private def walkOk (xs : List (Fin 5)) : Bool :=
  (xs.zip xs.tail).all (fun pair => decide (adj pair.1 pair.2))

private theorem walkOk_sound (xs : List (Fin 5)) (ok : walkOk xs = true) : Chain adj xs := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact .single a
    | cons b tail =>
      have both : (decide (adj a b) && walkOk (b :: tail)) = true := ok
      obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp both
      exact .cons (of_decide_eq_true first) (ih remaining)

private theorem checked : ∀ (a b : Fin 5) (k : Fin 3), a ≠ b →
    (vertices a b k).Nodup ∧ walkOk (vertices a b k) = true ∧
    (vertices a b k).length = k.val + 3 ∧
    (vertices a b k).head? = some a ∧ (vertices a b k).getLast? = some b := by
  decide

/-- Exact paths of two, three and four edges, inside the five labelled
vertices, with the chosen distinct endpoints in the requested order. -/
theorem paths {V : Type u} (G : SimpleGraph V) (f : Fin 5 ↪ V)
    (image_adj : ∀ a b, adj a b → G.Adj (f a) (f b)) (a b : Fin 5) (ab : a ≠ b) (k : Fin 3) :
    ∃ P : Path G.Adj (k.val + 3),
      P.vertex ⟨0, by omega⟩ = f a ∧
      P.vertex ⟨k.val + 3 - 1, by omega⟩ = f b ∧
      ∀ i, ∃ j : Fin 5, P.vertex i = f j := by
  obtain ⟨distinct, ok, size, head, last⟩ := checked a b k ab
  let simple : Simple adj (vertices a b k) := ⟨distinct, walkOk_sound _ ok⟩
  let base := ofList (vertices a b k) simple size
  let P : Path G.Adj (k.val + 3) :=
    { vertex := f ∘ base.vertex
      injective := f.injective.comp base.injective
      step := fun i => image_adj _ _ (base.step i) }
  refine ⟨P, ?_, ?_, fun i => ⟨base.vertex i, rfl⟩⟩
  · exact congrArg f (ofList_first _ simple size (by omega) a head)
  · exact congrArg f (ofList_last _ simple size (by omega) b last)

private def pentagonEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,2), s(2,1), s(1,3), s(3,4), s(4,0)}

private def pentagon : SimpleGraph (Fin 5) :=
  fromEdgeSet (pentagonEdges : Set (Sym2 (Fin 5)))

private instance : DecidableRel pentagon.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeSet (pentagonEdges : Set (Sym2 (Fin 5)))).Adj)

private theorem pentagon_sub : ∀ a b : Fin 5, pentagon.Adj a b → adj a b := by
  decide

private theorem pentagon_no3 : ¬ HasCycle pentagon 3 := by
  have incompatible : ∀ a b c : Fin 5, pentagon.Adj a b → pentagon.Adj b c →
      pentagon.Adj c a → False := by decide
  rintro ⟨vertices, _, adjacent⟩
  exact incompatible (vertices 0) (vertices 1) (vertices 2) (adjacent 0) (adjacent 1) (adjacent 2)

private theorem pentagon_no4 : ¬ HasCycle pentagon 4 := by
  have incompatible : ∀ a b c d : Fin 5, pentagon.Adj a b → pentagon.Adj b c →
      pentagon.Adj c d → pentagon.Adj d a → a ≠ c → b ≠ d → False := by decide
  rintro ⟨vertices, injective, adjacent⟩
  exact incompatible (vertices 0) (vertices 1) (vertices 2) (vertices 3)
    (adjacent 0) (adjacent 1) (adjacent 2) (adjacent 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (injective h))
    (fun h => (by decide : (1 : Fin 4) ≠ 3) (injective h))

private theorem pentagon_count : pentagon.edgeFinset.card = 5 := by decide +kernel

private theorem cycle_preimage {V : Type u} (f : Fin 5 ↪ V) {n : Nat}
    (cycle : HasCycle (pentagon.map f) n) : HasCycle pentagon n := by
  classical
  obtain ⟨vertices, injective, adjacent⟩ := cycle
  have pre (i : Fin n) : ∃ a : Fin 5, f a = vertices i := by
    obtain ⟨a, _, _, first, _⟩ := (map_adj f pentagon _ _).1 (adjacent i)
    exact ⟨a, first⟩
  let p (i : Fin n) := Classical.choose (pre i)
  have located (i : Fin n) : f (p i) = vertices i := Classical.choose_spec (pre i)
  refine ⟨p, ?_, ?_⟩
  · intro i j equal
    exact injective ((located i).symm.trans ((congrArg f equal).trans (located j)))
  · intro i
    obtain ⟨a, b, edge, first, last⟩ := (map_adj f pentagon _ _).1 (adjacent i)
    have ha : a = p i := f.injective (first.trans (located i).symm)
    have hb : b = p (Erdos556.next i) := f.injective (last.trans (located _).symm)
    simpa only [ha, hb] using edge

/-- On the five labelled vertices, the same template provides a
five-edge choice with no shorter cycle. -/
theorem retain {V : Type u} [Fintype V] (G : SimpleGraph V) (f : Fin 5 ↪ V)
    (inside : G.support ⊆ Set.range f) (image_adj : ∀ a b, adj a b → G.Adj (f a) (f b)) :
    ∃ J : SimpleGraph V, J ≤ G ∧ ¬ HasCycle J 3 ∧ ¬ HasCycle J 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card J.edgeSet := by
  classical
  let J := pentagon.map f
  have sub : J ≤ G := map_le_of_le_comap (fun a b h => image_adj a b (pentagon_sub a b h))
  let U := G.comap f
  have same : U.map f = G := by
    apply le_antisymm (map_comap_le f G)
    intro a b ab
    obtain ⟨a', rfl⟩ := inside ((mem_support G).2 ⟨b, ab⟩)
    obtain ⟨b', rfl⟩ := inside ((mem_support G).2 ⟨f a', ab.symm⟩)
    exact (map_adj f U _ _).2 ⟨a', b', ab, rfl, rfl⟩
  have lifted (K : SimpleGraph (Fin 5)) [DecidableRel K.Adj] :
      Nat.card (K.map f).edgeSet=K.edgeFinset.card := by
    have maps : (K.map f).edgeFinset = K.edgeFinset.image (Sym2.map f) := by
      ext e
      simp [edgeSet_map]
    calc
      Nat.card (K.map f).edgeSet = (K.map f).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card,card_edgeSet]
      _ = K.edgeFinset.card := by
        rw [maps,Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  have ambientCount : Nat.card G.edgeSet = U.edgeFinset.card :=
    (congrArg (fun K : SimpleGraph V=>Nat.card K.edgeSet) same).symm.trans (lifted U)
  have upper : U.edgeFinset.card ≤ 10 :=
    U.card_edgeFinset_le_card_choose_two.trans (by decide)
  have kept : Nat.card J.edgeSet=5 := (lifted pentagon).trans pentagon_count
  refine ⟨J, sub, fun h => pentagon_no3 (cycle_preimage f h),
    fun h => pentagon_no4 (cycle_preimage f h), ?_⟩
  omega

#check paths
#check retain
#print axioms paths
#print axioms retain

end Erdos556External.C6FiveVertexTemplate
