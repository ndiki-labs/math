module
import all C13Order45TriangleElevenShore
import all C13Order45FourElevenMotif
import all C13Order45Dense30

open scoped Classical BigOperators

namespace Erdos556External.C13Order46FourElevenTernaryShore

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

private abbrev V := C13Order43MotifModel.V 2
private abbrev graph := C13Order43MotifModel.graph 2

private def label (i : Nat) : V := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
private def origin : V := label 0

private def witnesses : List (List V) :=
  ([[0, 12, 13, 11],
   [11, 13, 12, 0],
   [12, 13],
   [13, 12],
   [1, 0, 12, 13, 11, 10],
   [10, 11, 13, 12, 0, 1],
   [0, 12],
   [11, 13],
   [12, 0],
   [13, 11],
   [0, 12, 14, 13, 11, 10],
   [1, 0, 12, 14, 13, 11],
   [1, 2, 3, 4, 5, 6],
   [5, 6, 7, 8, 9, 10],
   [10, 11, 13, 14, 12, 0],
   [11, 13, 14, 12, 0, 1],
   [6, 5, 4, 3, 2, 1],
   [10, 9, 8, 7, 6, 5],
   [2, 1, 0, 12, 14, 13],
   [12, 14, 13, 11, 10, 9],
   [6, 5, 4, 3, 2, 1, 0, 12, 14, 13],
   [12, 14, 13, 11, 10, 9, 8, 7, 6, 5],
   [2, 1, 0, 12, 13, 11, 10, 9],
   [9, 10, 11, 13, 14, 12],
   [13, 14, 12, 0, 1, 2],
   [5, 6, 7, 8, 9, 10, 11, 13, 14, 12],
   [13, 14, 12, 0, 1, 2, 3, 4, 5, 6],
   [9, 8, 7, 6, 5, 4, 3, 2],
   [0, 1],
   [10, 11],
   [14, 15],
   [3, 2, 1, 0, 12, 14],
   [14, 13, 11, 10, 9, 8],
   [8, 9, 10, 11, 13, 14, 12, 0],
   [11, 13, 14, 12, 0, 1, 2, 3],
   [0, 12, 14, 13],
   [12, 14, 13, 11],
   [3, 4, 5, 6, 7, 8],
   [2, 1, 0, 12, 13, 15],
   [15, 12, 13, 11, 10, 9],
   [15, 14],
   [6, 5],
   [8, 7, 6, 5, 4, 3],
   [8, 9, 10, 11, 13, 14],
   [14, 12, 0, 1, 2, 3],
   [3, 4],
   [7, 8],
   [11, 13, 14, 12],
   [13, 14, 12, 0],
   [1, 0, 12, 14, 13, 11, 10, 9, 8, 7],
   [4, 3, 2, 1, 0, 12, 14, 13, 11, 10],
   [7, 8, 9, 10, 11, 13, 12, 15],
   [15, 13, 12, 0, 1, 2, 3, 4],
   [5, 4, 3, 2],
   [9, 8, 7, 6],
   [5, 6],
   [1, 2],
   [4, 5],
   [6, 7],
   [9, 10],
   [4, 3, 2, 1],
   [10, 9, 8, 7],
   [1, 0, 12, 13],
   [12, 13, 11, 10],
   [9, 10, 11, 13, 14, 12, 0, 1],
   [10, 11, 13, 14, 12, 0, 1, 2],
   [0, 12, 14, 13, 11, 10, 9, 8, 7, 6],
   [5, 4, 3, 2, 1, 0, 12, 14, 13, 11],
   [7, 6, 5, 4],
   [8, 9, 10, 11, 13, 12],
   [13, 12, 0, 1, 2, 3],
   [13, 15],
   [15, 12],
   [2, 3, 4, 5],
   [4, 5, 6, 7],
   [6, 7, 8, 9],
   [4, 3, 2, 1, 0, 12],
   [13, 11, 10, 9, 8, 7],
   [1, 0, 12, 14],
   [14, 13, 11, 10],
   [0, 12, 14, 13, 11, 10, 9, 8],
   [3, 2, 1, 0, 12, 14, 13, 11],
   [4, 3, 2, 1, 0, 12, 13, 15],
   [15, 12, 13, 11, 10, 9, 8, 7],
   [0, 1, 2, 3],
   [5, 4, 3, 2, 1, 0, 12, 13],
   [6, 5, 4, 3, 2, 1, 0, 12],
   [8, 9, 10, 11],
   [0, 1, 2, 3, 4, 5, 6, 7],
   [1, 0],
   [2, 1, 0, 12, 13, 11],
   [10, 9]] : List (List Nat)).map (List.map label)

private def length (w : List V) : Nat := w.length-1

private def Valid (w : List V) : Prop :=
  length w ∈ ([1,3,5,7,9] : List Nat) ∧ w.Nodup ∧
    ∀ i : Fin (length w), graph.Adj (w.getD i.val origin) (w.getD (i.val+1) origin)

private instance (w : List V) : Decidable (Valid w) := by
  unfold Valid graph
  change Decidable (_ ∧ _ ∧ ∀ i : Fin (length w), C13Order43MotifModel.edge 2 _ _ = true)
  infer_instance

private theorem valid : witnesses.all (fun w => decide (Valid w)) = true := by decide +kernel

private def reachable (S : List V) (b : V) : Bool :=
  witnesses.any (fun w => S.contains (w.getD 0 origin) && w.getD (length w) origin == b)

private abbrev domains := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 2 3

private theorem cover : domains.all (fun S =>
    let R := (List.finRange (C13Order43MotifModel.width 2)).filter (reachable S)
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

theorem incompatible {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (room : 6≤(kept G A B 1).card) (far : 11≤B.card)
    {x y : Fin n} (ax : x∈kept G A B 1) (ay : y∈kept G A B 1)
    (ne : x≠y) (fx : 3≤(support v x).length) (fy : 3≤(support v y).length) : False := by
  classical
  have xW : x∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ax))
  have yW : y∈exterior T := coverW (Finset.mem_union_left B (Finset.mem_of_mem_filter _ ay))
  let S := (support v x).take 3
  let R := (support v y).take 3
  have sSub : S.Sublist (support v x) := List.take_sublist _ _
  have rSub : R.Sublist (support v y) := List.take_sublist _ _
  have admissible {z : Fin n} {j : Nat} (out : z∈exterior T) {F : List V}
      (sub : F.Sublist (support v z)) (len : F.length=j) : F∈(priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 2 j :=
    (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member)
      2 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v out sub avoid)
  have sc : S∈domains := admissible (j:=3) xW sSub (by simp [S,fx])
  have rc : R∈domains := admissible (j:=3) yW rSub (by simp [R,fy])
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

#print axioms incompatible
end Erdos556External.C13Order46FourElevenTernaryShore

namespace Erdos556External.C13Order46FourElevenDenseBudget

open RamseyC12
open C13Order44DenseCut (DenseParts)
open C13Order44CleanFee (clean)
open C13SixGoodCut (kept)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem shore {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Nat)
    (top : ∀ x∈S,f x≤6)
    (pair : ∀ {x y}, x∈S→y∈S→x≠y→3≤f x→3≤f y→False) :
    (∑ x∈S,f x)≤2*S.card+4 := by
  classical
  let H := S.filter (fun i=>3≤f i)
  have small : H.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xS,xHigh⟩ := Finset.mem_filter.mp hx
    obtain ⟨yS,yHigh⟩ := Finset.mem_filter.mp hy
    exact pair xS yS ne xHigh yHigh
  have quota (x : ι) (hx : x∈S) : f x≤2+(if 3≤f x then 4 else 0) := by
    by_cases high : 3≤f x
    · simpa [high] using top x hx
    simp only [high,ite_false,Nat.add_zero]
    omega
  have sum := Finset.sum_le_sum quota
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at sum
  change (∑ x∈S,f x)≤S.card*2+H.card*4 at sum
  omega

theorem paid {n : Nat} {G : Graph n} {W : Finset (Fin n)} (D : DenseParts G W) (f : Fin n → Nat)
    (top : ∀ x∈W,f x≤6)
    (splitA : ∀ {x y}, x∈kept G D.A D.B 1→y∈kept G D.A D.B 1→x≠y→3≤f x→3≤f y→False)
    (splitB : ∀ {x y}, x∈kept G D.B D.A 1→y∈kept G D.B D.A 1→x≠y→3≤f x→3≤f y→False) :
    (∑ x∈W,f x)≤2*W.card+8+4*(W \ clean D).card := by
  classical
  let A := kept G D.A D.B 1
  let B := kept G D.B D.A 1
  let C := clean D
  let R := W \ C
  have u : A⊆D.A := Finset.filter_subset _ _
  have v : B⊆D.B := Finset.filter_subset _ _
  have sub : C⊆W := D.cover ▸ Finset.union_subset_union u v
  have intoA : A⊆W := fun _ hx=>sub (Finset.mem_union_left B hx)
  have intoB : B⊆W := fun _ hx=>sub (Finset.mem_union_right A hx)
  have ha := shore A f (fun z hz=>top z (intoA hz)) splitA
  have hb := shore B f (fun z hz=>top z (intoB hz)) splitB
  have apart : Disjoint A B := D.apart.mono u v
  have joined := Finset.sum_union (f:=f) apart
  have nClean := Finset.card_union_of_disjoint apart
  change (∑ x∈C,f x)=(∑ x∈A,f x)+(∑ x∈B,f x) at joined
  change C.card=A.card+B.card at nClean
  have cleanCost : (∑ x∈C,f x)≤2*C.card+8 := by omega
  have dirtyCost := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at dirtyCost
  have sep : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have cover : C∪R=W := Finset.union_sdiff_of_subset sub
  have both := Finset.sum_union (f:=f) sep
  have nAll := Finset.card_union_of_disjoint sep
  rw [cover] at both nAll
  change (∑ x∈W,f x)≤2*W.card+8+4*R.card
  omega

#print axioms paid
end Erdos556External.C13Order46FourElevenDenseBudget
