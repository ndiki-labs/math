module
import all C13Order45TuranReturn
import all C13Order43MotifPaid
import all C13SixGoodCut

/-! On a cleaned shore of the eleven-edge triangular return,
a vertex with three contacts forbids a second vertex with two. -/
namespace Erdos556External.C13Order48TriangleElevenShore

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V := C13Order43MotifModel.V 0
private abbrev graph := C13Order43MotifModel.graph 0

private def label (i : Nat) : V := ⟨i % 15, Nat.mod_lt _ (by decide)⟩
private def origin : V := label 0

private def witnesses : List (List V) :=
  ([[0, 1],
  [11, 10],
  [10, 11, 13, 14, 12, 0],
  [10, 11],
  [13, 12],
  [0, 1, 2, 3, 4, 5],
  [12, 14, 13, 11, 10, 9],
  [11, 10, 9, 8, 7, 6],
  [7, 8, 9, 10, 11, 13, 12, 0],
  [6, 5, 4, 3, 2, 1, 0, 12, 13, 11],
  [2, 1, 0, 12, 14, 13],
  [1, 0, 12, 14, 13, 11, 10, 9, 8, 7],
  [13, 14, 12, 0, 1, 2],
  [1, 0, 12, 13, 11, 10],
  [9, 10, 11, 13, 14, 12],
  [5, 4, 3, 2, 1, 0, 12, 14],
  [14, 13, 11, 10, 9, 8, 7, 6, 5, 4],
  [11, 13, 14, 12, 0, 1],
  [4, 5],
  [9, 8, 7, 6, 5, 4, 3, 2],
  [6, 7, 8, 9, 10, 11, 13, 14, 12, 0],
  [7, 6],
  [14, 13, 11, 10, 9, 8],
  [8, 9, 10, 11, 13, 14],
  [5, 4, 3, 2, 1, 0, 12, 13, 11, 10],
  [1, 0, 12, 14, 13, 11],
  [3, 2, 1, 0, 12, 13, 11, 10, 9, 8],
  [13, 14],
  [8, 9, 10, 11, 13, 12, 0, 1, 2, 3],
  [5, 6, 7, 8, 9, 10, 11, 13, 14, 12],
  [13, 11, 10, 9, 8, 7, 6, 5, 4, 3],
  [14, 12, 0, 1, 2, 3, 4, 5, 6, 7],
  [9, 10, 11, 13, 12, 14],
  [7, 8, 9, 10, 11, 13, 12, 0, 1, 2],
  [8, 9, 10, 11, 13, 12],
  [4, 3],
  [2, 1],
  [12, 0, 1, 2, 3, 4, 5, 6],
  [11, 13],
  [0, 12, 14, 13, 11, 10],
  [4, 3, 2, 1, 0, 12, 13, 11, 10, 9],
  [13, 11, 10, 9, 8, 7],
  [1, 0, 12, 13, 11, 10, 9, 8, 7, 6],
  [12, 0, 1, 2, 3, 4, 5, 6, 7, 8],
  [12, 0, 1, 2, 3, 4],
  [10, 9, 8, 7, 6, 5],
  [6, 5, 4, 3, 2, 1, 0, 12, 14, 13],
  [5, 4, 3, 2, 1, 0, 12, 14, 13, 11],
  [4, 3, 2, 1, 0, 12, 13, 14],
  [9, 10],
  [8, 7],
  [6, 5, 4, 3, 2, 1],
  [11, 13, 14, 12, 0, 1, 2, 3, 4, 5],
  [5, 4, 3, 2, 1, 0],
  [0, 12],
  [2, 1, 0, 12, 13, 11],
  [2, 1, 0, 12, 13, 11, 10, 9, 8, 7],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
  [10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
  [1, 0],
  [7, 8, 9, 10, 11, 13, 12, 14],
  [4, 3, 2, 1, 0, 12, 14, 13],
  [9, 8, 7, 6, 5, 4],
  [14, 12, 0, 1, 2, 3],
  [0, 12, 14, 13, 11, 10, 9, 8, 7, 6],
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 2],
  [9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
  [13, 11],
  [6, 5],
  [4, 3, 2, 1, 0, 12],
  [4, 3, 2, 1, 0, 12, 14, 13, 11, 10],
  [7, 8, 9, 10, 11, 13],
  [7, 8, 9, 10, 11, 13, 14, 12, 0, 1],
  [5, 6],
  [3, 2, 1, 0, 12, 14, 13, 11],
  [10, 11, 13, 14, 12, 0, 1, 2, 3, 4],
  [0, 12, 14, 13, 11, 10, 9, 8],
  [2, 1, 0, 12, 14, 13, 11, 10],
  [10, 9],
  [12, 14],
  [2, 1, 0, 12, 13, 14],
  [7, 8],
  [12, 14, 13, 11, 10, 9, 8, 7, 6, 5],
  [13, 14, 12, 0, 1, 2, 3, 4, 5, 6],
  [3, 2, 1, 0, 12, 13],
  [5, 4],
  [6, 7],
  [14, 13, 12, 0, 1, 2],
  [2, 3],
  [3, 2],
  [3, 2, 1, 0, 12, 14],
  [7, 8, 9, 10, 11, 13, 14, 12],
  [8, 9],
  [9, 8],
  [0, 1, 2, 3],
  [11, 10, 9, 8],
  [0, 12, 14, 13],
  [2, 3, 4, 5],
  [4, 3, 2, 1],
  [7, 8, 9, 10],
  [11, 13, 14, 12],
  [3, 4, 5, 6],
  [13, 11, 10, 9],
  [14, 13],
  [1, 2, 3, 4],
  [2, 1, 0, 12, 14, 13, 11, 10, 9, 8],
  [8, 9, 10, 11, 13, 14, 12, 0, 1, 2],
  [9, 10, 11, 13, 14, 12, 0, 1, 2, 3],
  [4, 5, 6, 7],
  [14, 12],
  [5, 4, 3, 2],
  [8, 9, 10, 11],
  [9, 10, 11, 13],
  [3, 2, 1, 0, 12, 14, 13, 11, 10, 9],
  [6, 5, 4, 3]] : List (List Nat)).map (List.map label)

private def length (w : List V) : Nat := w.length-1

private def Valid (w : List V) : Prop :=
  length w ∈ ([1,3,5,7,9] : List Nat) ∧ w.Nodup ∧
    ∀ i : Fin (length w), graph.Adj (w.getD i.val origin) (w.getD (i.val+1) origin)

private instance (w : List V) : Decidable (Valid w) := by
  unfold Valid graph
  change Decidable (_ ∧ _ ∧ ∀ i : Fin (length w), C13Order43MotifModel.edge 0 _ _ = true)
  infer_instance

private theorem valid : witnesses.all (fun w => decide (Valid w)) = true := by decide +kernel

private def reachable (S : List V) (b : V) : Bool :=
  witnesses.any (fun w => S.contains (w.getD 0 origin) && w.getD (length w) origin == b)

private abbrev triples := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 0 3

private abbrev doubles := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 0 2

private theorem cover : triples.all (fun S =>
    let R := (List.finRange (C13Order43MotifModel.width 0)).filter (reachable S)
    doubles.all (fun T => T.any (fun b => R.contains b))) = true := by decide +kernel

private def path (w : List V) (checked : Valid w) :
    graph.SimplePath (length w) (w.getD 0 origin) (w.getD (length w) origin) := by
  refine ⟨fun i => w.getD i.val origin, ?_, rfl, rfl, checked.2.2⟩
  intro i j eq
  have hi : i.val < w.length := by
    have h := i.isLt
    have wSize := checked.1
    simp [length] at wSize h
    omega
  have hj : j.val < w.length := by
    have h := j.isLt
    have wSize := checked.1
    simp [length] at wSize h
    omega
  exact Fin.ext ((checked.2.1.getD_inj hi hj).mp eq)

theorem no_pair {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (t : Nat) (room : 6≤(kept G A B t).card) (far : 5+2*t≤B.card) {x y : Fin n}
    (ax : x∈kept G A B t) (ay : y∈kept G A B t) (ne : x≠y)
    (fx : 3≤(support v x).length) (fy : 2≤(support v y).length) : False := by
  classical
  have xW : x∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ax))
  have yW : y∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ay))
  let S := (support v x).take 3
  let R := (support v y).take 2
  have sSub : S.Sublist (support v x) := List.take_sublist _ _
  have rSub : R.Sublist (support v y) := List.take_sublist _ _
  have admissible {z : Fin n} (out : z∈exterior T) {F : List V} {k : Nat}
      (sub : F.Sublist (support v z)) (len : F.length=k) :
      F∈(priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 0 k :=
    (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member)
      0 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v out sub avoid)
  have sc : S∈triples := admissible xW sSub (by simp [S,fx])
  have rc : R∈doubles := admissible yW rSub (by simp [R,fy])
  obtain ⟨b,br,located⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cover S sc) R rc)
  have sees := (List.mem_filter.mp (List.contains_iff_mem.mp located)).2
  obtain ⟨w,listed,hit⟩ := List.any_eq_true.mp sees
  obtain ⟨hitLeft,hitRight⟩ := Bool.and_eq_true_iff.mp hit
  have wValid : Valid w := of_decide_eq_true (List.all_eq_true.mp valid w listed)
  have aEdge : G.adj x (embedding v (w.getD 0 origin))=true :=
    (List.mem_filter.mp (sSub.subset (List.contains_iff_mem.mp hitLeft))).2
  have bEdge : G.adj y (embedding v (w.getD (length w) origin))=true := by
    rw [beq_iff_eq.mp hitRight]
    exact (List.mem_filter.mp (rSub.subset br)).2
  have size := wValid.1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at size
  let r := (11-length w)/2
  have pos : 0<r := by rcases size with s|s|s|s|s <;> simp [r,s]
  have small : r≤5 := by dsimp [r];omega
  have exactLength : length w+1+2*r+1=13 := by rcases size with s|s|s|s|s <;> simp [r,s]
  obtain ⟨P⟩ := C13SixGoodCut.even G apart t pos (by omega) (by omega) ax ay ne
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G graph (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e) (path w wValid)
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ inside out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v out inside)
  let away : On (relation G) (2*r) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>coverW (P.contained (Fin.rev j))⟩
  exact avoid (exactLength ▸ closes G (connect C away disjoint ((relation G).symmetric bEdge)) aEdge)

theorem fee {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (t : Nat) (room : 6≤(kept G A B t).card)
    (far : 5+2*t≤B.card) :
    (∑ z∈kept G A B t,(support v z).length)≤2*(kept G A B t).card := by
  classical
  let K := kept G A B t
  let f (z : Fin n) := (support v z).length
  by_cases low : ∀ x∈K,f x≤2
  · have sum := Finset.sum_le_sum low
    simpa [Nat.mul_comm] using sum
  push Not at low
  obtain ⟨x,hx,fx⟩ := low
  have atExterior : x∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_filter.mp hx).1)
  have boundX : f x≤6 := C13Order43MotifPaid.row_le v atExterior avoid
  have remaining (y : Fin n) (hy : y∈K.erase x) : f y≤1 := by
    obtain ⟨ne,side⟩ := Finset.mem_erase.mp hy
    by_contra! too
    exact no_pair v avoid apart coverW t room far hx side ne.symm fx too
  have paid := Finset.sum_le_sum remaining
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_erase_of_mem hx] at paid
  change (∑ z∈K,f z)≤2*K.card
  rw [←Finset.sum_erase_add K f hx]
  change 6≤K.card at room
  omega

#print axioms fee
end Erdos556External.C13Order48TriangleElevenShore
