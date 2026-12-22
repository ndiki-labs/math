module
import all C13Order46ThreeFourShore

namespace Erdos556External.C13Order47FourTwelveShore

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order44CrownEmbedding (ModeOf embedding)
open C13Order44CrownPaid (support)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev V := C13Order44CrownModel.V 3
private abbrev graph := C13Order44CrownModel.graph 3

private def label (i : Nat) : V := ⟨i % 17, Nat.mod_lt _ (by decide)⟩
private def origin : V := label 0

private def witnesses : List (List V) :=
  ([[1, 0, 13, 14, 12, 11],
   [12, 14, 16, 13, 0, 1],
   [1, 0],
   [13, 16, 14, 12],
   [10, 11, 12, 14, 13, 0, 1, 2],
   [10, 11, 12, 14],
   [14, 12, 11, 10],
   [14, 13],
   [2, 1, 0, 13, 14, 12, 11, 10],
   [2, 1, 0, 13],
   [6, 5, 4, 3, 2, 1],
   [0, 1],
   [11, 12],
   [0, 13, 14, 12],
   [11, 12, 14, 13, 0, 1],
   [13, 14],
   [6, 5, 4, 3, 2, 1, 0, 13, 14, 12],
   [13, 0, 1, 2],
   [12, 14, 13, 0],
   [12, 11],
   [8, 9, 10, 11, 12, 14, 16, 13],
   [4, 3, 2, 1, 0, 13, 16, 14],
   [7, 8, 9, 10],
   [0, 13, 14, 12, 11, 10, 9, 8, 7, 6],
   [11, 10, 9, 8, 7, 6],
   [5, 4, 3, 2],
   [15, 16],
   [13, 16, 14, 12, 11, 10, 9, 8],
   [14, 16, 13, 0, 1, 2, 3, 4],
   [10, 9],
   [2, 3],
   [3, 2, 1, 0, 13, 15],
   [9, 10, 11, 12, 14, 15],
   [16, 15],
   [4, 5, 6, 7, 8, 9],
   [8, 7, 6, 5, 4, 3],
   [12, 11, 10, 9, 8, 7, 6, 5],
   [15, 14, 12, 11, 10, 9],
   [7, 8, 9, 10, 11, 12, 14, 13],
   [8, 9, 10, 11, 12, 14, 13, 16],
   [15, 13, 0, 1, 2, 3],
   [6, 7],
   [4, 3, 2, 1, 0, 13, 14, 16],
   [1, 0, 13, 14, 12, 11, 10, 9, 8, 7],
   [5, 4, 3, 2, 1, 0, 13, 14],
   [3, 4, 5, 6, 7, 8],
   [1, 2, 3, 4],
   [7, 6, 5, 4],
   [8, 9],
   [16, 14, 12, 11, 10, 9, 8, 7],
   [4, 3],
   [10, 9, 8, 7],
   [9, 8],
   [5, 6],
   [15, 16, 13, 0, 1, 2, 3, 4],
   [14, 13, 0, 1, 2, 3],
   [13, 14, 12, 11, 10, 9, 8, 7],
   [3, 4],
   [6, 5],
   [10, 11, 12, 14, 16, 13, 0, 1]] : List (List Nat)).map (List.map label)

private def length (w : List V) : Nat := w.length-1

private def Valid (w : List V) : Prop :=
  length w ∈ ([1,3,5,7,9] : List Nat) ∧ w.Nodup ∧
    ∀ i : Fin (length w), graph.Adj (w.getD i.val origin) (w.getD (i.val+1) origin)

private instance (w : List V) : Decidable (Valid w) := by
  unfold Valid graph
  change Decidable (_ ∧ _ ∧ ∀ i : Fin (length w), C13Order44CrownModel.edge 3 _ _ = true)
  infer_instance

private theorem valid : witnesses.all (fun w => decide (Valid w)) = true := by decide +kernel

private def reachable (S : List V) (b : V) : Bool :=
  witnesses.any (fun w => S.contains (w.getD 0 origin) && w.getD (length w) origin == b)

private abbrev domains := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 3 3

private abbrev large := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 3 4

private theorem cover : domains.all (fun S =>
    let R := (List.finRange (C13Order44CrownModel.width 3)).filter (reachable S)
    large.all (fun T => T.any (fun b => R.contains b))) = true := by decide +kernel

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

theorem incompatible {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 3)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (room : 6≤(kept G A B 1).card) (far : 11≤B.card)
    {x y : Fin n} (ax : x∈kept G A B 1) (ay : y∈kept G A B 1)
    (ne : x≠y) (fx : 3≤(support v x).length) (fy : 4≤(support v y).length) : False := by
  classical
  have xW : x∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ax))
  have yW : y∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ay))
  let S := (support v x).take 3
  let R := (support v y).take 4
  have sSub : S.Sublist (support v x) := List.take_sublist _ _
  have rSub : R.Sublist (support v y) := List.take_sublist _ _
  have admissible {z : Fin n} {j : Nat} (out : z∈exterior T) {F : List V}
      (sub : F.Sublist (support v z)) (len : F.length=j) : F∈(priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 3 j :=
    (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member)
      3 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted) v out sub avoid)
  have sc : S∈domains := admissible (j:=3) xW sSub (by simp [S,fx])
  have rc : R∈large := admissible (j:=4) yW rSub (by simp [R,fy])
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
    G graph (embedding v) (fun e=>C13Order44CrownEmbedding.edges v e) (path w wValid)
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ inside out=>
      (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.fresh) v out inside)
  let away : On (relation G) (2*r) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>coverW (P.contained (Fin.rev j))⟩
  exact avoid (exactLength ▸ closes G (connect C away disjoint ((relation G).symmetric bEdge)) aEdge)

#print axioms incompatible
end Erdos556External.C13Order47FourTwelveShore
