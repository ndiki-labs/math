module
import all C13Order45TriangleElevenShore
import all C13Order45FourElevenMotif
import all C13Order45Dense30

/-! The order-47 four-clique with an eleven-edge return cannot have
a dense exterior. Each endpoint used for a return may miss three vertices
on the opposite shore, with the missing edges paid for in both shores. -/
namespace Erdos556External.C13Order47FourElevenDense

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C13SixGoodCut (kept totalDefect)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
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

private theorem incompatible {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (room : 6≤(kept G A B 3).card) (far : 11≤B.card)
    {x y : Fin n} (ax : x∈kept G A B 3) (ay : y∈kept G A B 3)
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
  obtain ⟨P⟩ := C13SixGoodCut.even G apart 3 pos (by omega) (by omega) ax ay ne
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G graph (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e) (path w wValid)
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ inside out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v out inside)
  let away : On (relation G) (2*r) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>coverW (P.contained (Fin.rev j))⟩
  exact avoid (exactLength ▸ closes G (connect C away disjoint ((relation G).symmetric bEdge)) aEdge)


def threshold (m : Nat) : Nat := (m-1)*(m-1)/4+2

private theorem resources : ∀ m a : Fin 32, 27 ≤ m.val → a.val ≤ m.val →
    threshold m.val ≤ a.val*(m.val-a.val) →
    11≤a.val ∧ 11≤m.val-a.val ∧
    6≤a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
    6≤m.val-a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
    a.val*(m.val-a.val)≤240 ∧
    2*m.val+8+8*((a.val*(m.val-a.val)-threshold m.val)/4)+6*(31-m.val)≤106 ∧
    (m.val=31 → 2*m.val+8+8*((a.val*(m.val-a.val)-threshold m.val)/4)≤94) := by
  decide +kernel

private theorem excludes_on {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (eleven : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 27≤W.card)
    (large : threshold W.card ≤ G.edgeCountIn W.toList)
    (outside : W=exterior T ∨ G.edgeCountIn (exterior T).toList≤226) : False := by
  classical
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  let v : ModeOf T 2 := ⟨eleven.symm,by rw [four];decide⟩
  let fee (z : Fin n) := (support v z).length
  have limit : W.card≤31 := (Finset.card_le_card inside).trans_eq width
  have exactEdges : F.edgeCount=e := (oldExteriorEdges%) G W
  have bip : (relation F).Bipartite := by
    by_contra odd
    have smallClique : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨f,edges⟩
      have no := T.maximal
      rw [show clique T.a=4 by rw [four];decide] at no
      let clip : Fin 5 ↪ Fin 7 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact no ⟨(clip.trans f).trans tag,fun i j ne=>edges (clip i) (clip j) (fun eq=>ne (clip.injective eq))⟩
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨f,once,edges⟩
      exact avoid ⟨tag∘f,tag.injective.comp once,edges⟩
    have cap := C13SixLightCircumference.nonBipartite F (by omega) (by omega) smallClique odd free
    rw [exactEdges] at cap
    have numerical : ∀ m : Fin 32,27≤m.val →
        C13SixLightCircumference.cap m.val < threshold m.val := by decide +kernel
    exact (not_lt_of_ge (large.trans cap)) (numerical ⟨W.card,by omega⟩ small)
  obtain ⟨A,B,apart,coverW,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have counted := (denseThirtyCross%) G apart coverW qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [coverW] at sizes
  have product : e≤A.card*B.card := by
    change G.edgeCountIn W.toList≤_
    rw [counted,directed_rows]
    have cap := Finset.sum_le_sum (s:=A) (fun z _=>
      Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using cap
  let idx : Fin 32 := ⟨A.card,by omega⟩
  let sz : Fin 32 := ⟨W.card,by omega⟩
  have bSize : W.card - A.card = B.card := by omega
  have best : threshold sz.val ≤ idx.val*(sz.val-idx.val) := by
    change threshold W.card≤A.card*(W.card-A.card)
    rw [bSize]
    exact large.trans product
  obtain ⟨aFar,bFar,aRoom,bRoom,cap,bulk,fullFee⟩ := resources sz idx small (by change A.card≤W.card;omega) best
  change 11≤A.card at aFar
  change 11≤W.card-A.card at bFar
  change 6≤A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at aRoom
  change 6≤W.card-A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at bRoom
  change A.card*(W.card-A.card)≤240 at cap
  change 2*W.card+8+8*((A.card*(W.card-A.card)-threshold W.card)/4)+6*(31-W.card)≤106 at bulk
  change (W.card=31 → 2*W.card+8+8*((A.card*(W.card-A.card)-threshold W.card)/4)≤94) at fullFee
  rw [bSize] at bFar aRoom bRoom cap bulk fullFee
  have dA : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=A.card*B.card-e := by
    rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  let U := kept G A B 3
  let V := kept G B A 3
  have uStock := C13SixGoodCut.size G A B 3
  have vStock := C13SixGoodCut.size G B A 3
  rw [dA] at uStock
  rw [dB] at vStock
  change A.card-(A.card*B.card-e)/4≤U.card at uStock
  change B.card-(A.card*B.card-e)/4≤V.card at vStock
  change threshold W.card≤e at large
  have difference := Nat.div_le_div_right (Nat.sub_le_sub_left large (A.card*B.card)) (c:=4)
  have roomU : 6≤U.card := by omega
  have roomV : 6≤V.card := by omega
  have uSubset : U⊆A := Finset.filter_subset _ _
  have vSubset : V⊆B := Finset.filter_subset _ _
  have cApart : Disjoint U V := apart.mono uSubset vSubset
  let C := U∪V
  let R := W\C
  have sub : C⊆W := coverW ▸ Finset.union_subset_union uSubset vSubset
  have cardC : C.card=U.card+V.card := Finset.card_union_of_disjoint cApart
  have cardR : R.card=W.card-C.card := Finset.card_sdiff_of_subset sub
  have dirty : R.card≤2*((A.card*B.card-e)/4) := by omega
  have top (z : Fin n) (hz : z∈W) : fee z≤6 := C13Order43MotifPaid.row_le v (inside hz) avoid
  have topU : ∀ z∈U,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_left V hz))
  have topV : ∀ z∈V,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_right U hz))
  have rows : A∪B⊆exterior T := coverW.symm ▸ inside
  have reverse : B∪A⊆exterior T := Finset.union_comm A B ▸ rows
  have aFee := shore U fee topU
    (incompatible v avoid apart rows roomU bFar)
  have bFee := shore V fee topV
    (incompatible v avoid apart.symm reverse roomV aFar)
  have cFee := Finset.sum_union (f:=fee) cApart
  change (∑ z∈C,fee z)=(∑ z∈U,fee z)+(∑ z∈V,fee z) at cFee
  have rFee := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at rFee
  change (∑ z∈R,fee z)≤R.card*6 at rFee
  have cR : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have whole := Finset.sum_union (f:=fee) cR
  rw [show C∪R=W from Finset.union_sdiff_of_subset sub] at whole
  change (∑ z∈W,fee z)=(∑ z∈C,fee z)+(∑ z∈R,fee z) at whole
  have ledger := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 eleven.symm avoid v
  rw [show C13SmallCliqueDenseRows.fixed T.a 0=49 by rw [four];decide] at ledger
  change G.edgeCount≤49+G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,fee z) at ledger
  have pay : (∑ z∈W,fee z)≤2*W.card+8+4*R.card := by
    have cSize := Finset.card_le_card sub
    clear * - aFee bFee cFee rFee whole cardC cardR cSize
    omega
  rcases outside with eq|smallCut
  · have size : W.card=31 := (congrArg Finset.card eq).trans width
    have endFee : (∑ z∈W,fee z)≤94 := by
      have total := fullFee size
      clear * - total pay dirty difference
      omega
    rw [←eq] at ledger
    change G.edgeCount≤49+e+(∑ z∈W,fee z) at ledger
    have exteriorCap : e≤240 := product.trans cap
    omega
  let dropped := exterior T \ W
  have droppedSize : dropped.card=31-W.card := (Finset.card_sdiff_of_subset inside).trans (congrArg (·-W.card) width)
  have disjoint : Disjoint W dropped :=
    Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have sum := Finset.sum_union (f:=fee) disjoint
  rw [show W∪dropped=exterior T from Finset.union_sdiff_of_subset inside] at sum
  have lost := Finset.sum_le_sum (s:=dropped)
    (fun z hz=>(C13Order43MotifPaid.row_le v (Finset.sdiff_subset hz) avoid : fee z≤6))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at lost
  change (∑ z∈dropped,fee z)≤dropped.card*6 at lost
  have remainderFee : (∑ z∈exterior T,fee z)≤106 := by
    clear * - sum lost droppedSize bulk pay dirty difference
    omega
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (eleven : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (large : 227≤G.edgeCountIn (exterior T).toList) : False := by
  apply excludes_on T four eleven width avoid dense (exterior T) (Finset.Subset.rfl) (by omega) ?_ (.inl rfl)
  rwa [width, show threshold 31=227 by decide]

theorem hereditary {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (eleven : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 27≤W.card) :
    G.edgeCountIn W.toList < threshold W.card := by
  by_contra! large
  have wCap : G.edgeCountIn (exterior T).toList≤226 := by
    by_contra! many
    exact excludes T four eleven width avoid dense many
  exact excludes_on T four eleven width avoid dense W inside small large (.inr wCap)

#print axioms excludes
#print axioms hereditary
end Erdos556External.C13Order47FourElevenDense
