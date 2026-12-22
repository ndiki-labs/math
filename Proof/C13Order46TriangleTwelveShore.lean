module
import all C13Order45TuranReturn
import all C13Order43MotifPaid
import all C13SixGoodCut

/-! Christian Hissibini, private. Two clean vertices on the same shore of
the dense exterior cannot both attach to three positions of the triangle
and its twelve-edge return. The finite test uses only that fixed motif. -/
namespace Erdos556External.C13Order46TriangleTwelveShore

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V := C13Order43MotifModel.V 1
private abbrev graph := C13Order43MotifModel.graph 1

private def label (i : Nat) : V := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
private def origin : V := label 0

private def witnesses : List (List V) :=
  ([[13, 14],
  [14, 13],
  [2, 1, 0, 13],
  [13, 0, 1, 2],
  [10, 11, 12, 14],
  [14, 12, 11, 10],
  [0, 13, 15, 14, 12, 11],
  [11, 12, 14, 15, 13, 0],
  [1, 0, 13, 15, 14, 12],
  [12, 14, 15, 13, 0, 1],
  [2, 1, 0, 13, 14, 12, 11, 10],
  [10, 11, 12, 14, 13, 0, 1, 2],
  [0, 1, 2, 3, 4, 5, 6, 7],
  [7, 6, 5, 4, 3, 2, 1, 0],
  [5, 4, 3, 2, 1, 0, 13, 14, 12, 11],
  [11, 12, 14, 13, 0, 1, 2, 3, 4, 5],
  [6, 5, 4, 3, 2, 1, 0, 13, 14, 12],
  [12, 14, 13, 0, 1, 2, 3, 4, 5, 6],
  [1, 0, 13, 15],
  [15, 13, 0, 1],
  [1, 0, 13, 14, 12, 11, 10, 9],
  [9, 10, 11, 12, 14, 13, 0, 1],
  [11, 12],
  [12, 11],
  [0, 13, 14, 12],
  [12, 14, 13, 0],
  [3, 2, 1, 0, 13, 14],
  [14, 13, 0, 1, 2, 3],
  [7, 8, 9, 10, 11, 12, 14, 13],
  [13, 14, 12, 11, 10, 9, 8, 7],
  [1, 2, 3, 4],
  [4, 3, 2, 1],
  [14, 15],
  [15, 14],
  [7, 8, 9, 10],
  [10, 9, 8, 7],
  [6, 7, 8, 9],
  [9, 8, 7, 6],
  [2, 3],
  [3, 2],
  [0, 13, 14, 12, 11, 10, 9, 8],
  [8, 9, 10, 11, 12, 14, 13, 0],
  [5, 6, 7, 8],
  [8, 7, 6, 5],
  [10, 11],
  [11, 10],
  [5, 4, 3, 2, 1, 0, 13, 15, 14, 12],
  [12, 14, 15, 13, 0, 1, 2, 3, 4, 5],
  [6, 5, 4, 3, 2, 1, 0, 13, 14, 15],
  [15, 14, 13, 0, 1, 2, 3, 4, 5, 6],
  [11, 12, 14, 13],
  [13, 14, 12, 11],
  [0, 1, 2, 3],
  [3, 2, 1, 0],
  [6, 5, 4, 3, 2, 1, 0, 13, 15, 14],
  [14, 15, 13, 0, 1, 2, 3, 4, 5, 6],
  [2, 1, 0, 13, 14, 15],
  [15, 14, 13, 0, 1, 2],
  [1, 0, 13, 15, 14, 12, 11, 10, 9, 8],
  [8, 9, 10, 11, 12, 14, 15, 13, 0, 1],
  [3, 2, 1, 0, 13, 15, 14, 12],
  [12, 14, 15, 13, 0, 1, 2, 3],
  [4, 5, 6, 7],
  [7, 6, 5, 4],
  [3, 2, 1, 0, 13, 14, 12, 11, 10, 9],
  [9, 10, 11, 12, 14, 13, 0, 1, 2, 3],
  [1, 0, 13, 14],
  [14, 13, 0, 1],
  [0, 13],
  [13, 0],
  [4, 5],
  [5, 4],
  [2, 1, 0, 13, 15, 14, 12, 11, 10, 9],
  [9, 10, 11, 12, 14, 15, 13, 0, 1, 2],
  [9, 10, 11, 12],
  [12, 11, 10, 9],
  [5, 4, 3, 2, 1, 0, 13, 15],
  [15, 13, 0, 1, 2, 3, 4, 5],
  [4, 3, 2, 1, 0, 13, 14, 12],
  [12, 14, 13, 0, 1, 2, 3, 4],
  [6, 5, 4, 3, 2, 1, 0, 13],
  [13, 0, 1, 2, 3, 4, 5, 6],
  [0, 13, 14, 12, 11, 10],
  [10, 11, 12, 14, 13, 0],
  [2, 1, 0, 13, 15, 14],
  [14, 15, 13, 0, 1, 2],
  [3, 4, 5, 6],
  [6, 5, 4, 3],
  [7, 6, 5, 4, 3, 2, 1, 0, 13, 14],
  [14, 13, 0, 1, 2, 3, 4, 5, 6, 7],
  [9, 10, 11, 12, 14, 13],
  [13, 14, 12, 11, 10, 9],
  [1, 0, 13, 14, 12, 11],
  [11, 12, 14, 13, 0, 1],
  [3, 4],
  [4, 3],
  [12, 14, 13, 15],
  [15, 13, 14, 12],
  [4, 3, 2, 1, 0, 13, 14, 12, 11, 10],
  [10, 11, 12, 14, 13, 0, 1, 2, 3, 4],
  [4, 3, 2, 1, 0, 13, 15, 14, 12, 11],
  [11, 12, 14, 15, 13, 0, 1, 2, 3, 4],
  [6, 7],
  [7, 6],
  [8, 9],
  [9, 8],
  [0, 1],
  [1, 0],
  [1, 0, 13, 15, 14, 12, 11, 10],
  [10, 11, 12, 14, 15, 13, 0, 1]] : List (List Nat)).map (List.map label)

private def length (w : List V) : Nat := w.length-1

private def Valid (w : List V) : Prop :=
  length w ∈ ([1,3,5,7,9] : List Nat) ∧ w.Nodup ∧
    ∀ i : Fin (length w), graph.Adj (w.getD i.val origin) (w.getD (i.val+1) origin)

private instance (w : List V) : Decidable (Valid w) := by
  unfold Valid graph
  change Decidable (_ ∧ _ ∧ ∀ i : Fin (length w), C13Order43MotifModel.edge 1 _ _ = true)
  infer_instance

private theorem valid : witnesses.all (fun w => decide (Valid w)) = true := by decide +kernel

private def reachable (S : List V) (b : V) : Bool :=
  witnesses.any (fun w => S.contains (w.getD 0 origin) && w.getD (length w) origin == b)

private abbrev domains := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 1 3

private theorem cover : domains.all (fun S =>
    let R := (List.finRange (C13Order43MotifModel.width 1)).filter (reachable S)
    domains.all (fun T => T.any (fun b => R.contains b))) = true := by decide +kernel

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

theorem atMostOne {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (room : 6≤(kept G A B 1).card) (far : 11≤B.card) :
    ((kept G A B 1).filter (fun z => 3≤(support v z).length)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨ax,fx⟩ := Finset.mem_filter.mp hx
  obtain ⟨ay,fy⟩ := Finset.mem_filter.mp hy
  have xW : x∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ax))
  have yW : y∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ay))
  let S := (support v x).take 3
  let R := (support v y).take 3
  have sSub : S.Sublist (support v x) := List.take_sublist _ _
  have rSub : R.Sublist (support v y) := List.take_sublist _ _
  have admissible {z : Fin n} (out : z∈exterior T) {F : List V}
      (sub : F.Sublist (support v z)) (len : F.length=3) : F∈domains :=
    (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member)
      1 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v out sub avoid)
  have sc : S∈domains := admissible xW sSub (by simp [S,fx])
  have rc : R∈domains := admissible yW rSub (by simp [R,fy])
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
  obtain ⟨P⟩ := C13SixGoodCut.even G apart 1 pos (by omega) (by omega) ax ay ne
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G graph (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e) (path w wValid)
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ inside out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v out inside)
  let away : On (relation G) (2*r) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>coverW (P.contained (Fin.rev j))⟩
  exact avoid (exactLength ▸ closes G (connect C away disjoint ((relation G).symmetric bEdge)) aEdge)

#print axioms atMostOne
end Erdos556External.C13Order46TriangleTwelveShore
