module
import all C13Order45TriangleElevenShore
import all C13Order45Dense30

/-! For the eleven-edge triangular return, a dense induced exterior
has a bipartite cut with at most one high-contact vertex on either
retained shore. The missing-edge charge also controls induced subsets. -/
namespace Erdos556External.C13Order47TriangleElevenDense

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

private abbrev V := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.V)
private abbrev graph := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.graph)
private abbrev origin := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.origin)
private abbrev witnesses := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.witnesses)
private abbrev length := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.length)
private abbrev Valid := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.Valid)
private abbrev valid := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.valid)
private abbrev reachable := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.reachable)
private abbrev domains := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.domains)
private abbrev cover := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.cover)
private abbrev path := (priorTuran% C13Order45TriangleElevenShore Erdos556External.C13Order45TriangleElevenShore.path)

private theorem atMostOne {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (avoid : ¬G.ContainsCycle 13) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (coverW : A∪B⊆exterior T) (t : Nat) (room : 6≤(kept G A B t).card) (far : 5+2*t≤B.card) :
    ((kept G A B t).filter (fun z => 3≤(support v z).length)).card≤1 := by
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
      0 (sub.trans List.filter_sublist) len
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
  have pos : 0<r := by rcases size with s|s|s|s <;> simp [r,s]
  have small : r≤5 := by dsimp [r];omega
  have exactLength : length w+1+2*r+1=13 := by rcases size with s|s|s|s <;> simp [r,s]
  obtain ⟨P⟩ := C13SixGoodCut.even G apart t pos (by omega) (by omega) ax ay ne
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G graph (embedding v) (fun e=>C13Order43MotifEmbedding.edges v e) (path w wValid)
  have disjoint : Disjoint (Set.range (embedding v)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ inside out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v out inside)
  let away : On (relation G) (2*r) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>coverW (P.contained (Fin.rev j))⟩
  exact avoid (exactLength ▸ closes G (connect C away disjoint ((relation G).symmetric bEdge)) aEdge)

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

def threshold (m : Nat) : Nat := (m-1)*(m-1)/4+2

private def tolerance (a b : Nat) : Nat := if min a b < 11 then 2 else 3

private theorem resources : ∀ m a : Fin 33, 25 ≤ m.val → a.val ≤ m.val →
    threshold m.val ≤ a.val*(m.val-a.val) →
    let t := tolerance a.val (m.val-a.val)
    5+2*t≤a.val ∧ 5+2*t≤m.val-a.val ∧
    6≤a.val-(a.val*(m.val-a.val)-threshold m.val)/(t+1) ∧
    6≤m.val-a.val-(a.val*(m.val-a.val)-threshold m.val)/(t+1) ∧
    a.val*(m.val-a.val)≤256 ∧
    2*m.val+8+8*((a.val*(m.val-a.val)-threshold m.val)/(t+1))+6*(32-m.val)≤116 ∧
    (m.val=32 → t=3) := by
  decide +kernel

private theorem excludes_on {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 25≤W.card)
    (large : threshold W.card ≤ G.edgeCountIn W.toList)
    (outside :
      (W=exterior T ∧ G.edgeCount≤41+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) ∨
      (G.edgeCountIn (exterior T).toList≤241 ∧ G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length))) : False := by
  classical
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  let fee (z : Fin n) := (support v z).length
  have limit : W.card≤32 := (Finset.card_le_card inside).trans_eq width
  have exactEdges : F.edgeCount=e := (oldExteriorEdges%) G W
  have bip : (relation F).Bipartite := by
    by_contra odd
    have smallClique : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨f,edges⟩
      have no := T.maximal
      rw [show clique T.a=3 by rw [tri];decide] at no
      let clip : Fin 4 ↪ Fin 7 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact no ⟨(clip.trans f).trans tag,fun i j ne=>edges (clip i) (clip j) (fun eq=>ne (clip.injective eq))⟩
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨f,once,edges⟩
      exact avoid ⟨tag∘f,tag.injective.comp once,edges⟩
    have cap := C13SixLightCircumference.nonBipartite F (by omega) (by omega) smallClique odd free
    rw [exactEdges] at cap
    have numerical : ∀ m : Fin 33,25≤m.val →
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
  let idx : Fin 33 := ⟨A.card,by omega⟩
  let sz : Fin 33 := ⟨W.card,by omega⟩
  have bSize : W.card - A.card = B.card := by omega
  have best : threshold sz.val ≤ idx.val*(sz.val-idx.val) := by
    change threshold W.card≤A.card*(W.card-A.card)
    rw [bSize]
    exact large.trans product
  let t := tolerance A.card B.card
  obtain ⟨aFar,bFar,aRoom,bRoom,cap,bulk,fullTolerance⟩ := resources sz idx small (by change A.card≤W.card;omega) best
  change 5+2*tolerance A.card (W.card-A.card)≤A.card at aFar
  change 5+2*tolerance A.card (W.card-A.card)≤W.card-A.card at bFar
  change 6≤A.card-(A.card*(W.card-A.card)-threshold W.card)/(tolerance A.card (W.card-A.card)+1) at aRoom
  change 6≤W.card-A.card-(A.card*(W.card-A.card)-threshold W.card)/(tolerance A.card (W.card-A.card)+1) at bRoom
  change A.card*(W.card-A.card)≤256 at cap
  change 2*W.card+8+8*((A.card*(W.card-A.card)-threshold W.card)/(tolerance A.card (W.card-A.card)+1))+6*(32-W.card)≤116 at bulk
  change (W.card=32 → tolerance A.card (W.card-A.card)=3) at fullTolerance
  rw [bSize] at aFar bFar aRoom bRoom cap bulk fullTolerance
  change 5+2*t≤A.card at aFar
  change 5+2*t≤B.card at bFar
  change 6≤A.card-(A.card*B.card-threshold W.card)/(t+1) at aRoom
  change 6≤B.card-(A.card*B.card-threshold W.card)/(t+1) at bRoom
  change 2*W.card+8+8*((A.card*B.card-threshold W.card)/(t+1))+6*(32-W.card)≤116 at bulk
  change (W.card=32 → t=3) at fullTolerance
  have dA : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=A.card*B.card-e := by
    rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  let U := kept G A B t
  let V := kept G B A t
  have uStock := C13SixGoodCut.size G A B t
  have vStock := C13SixGoodCut.size G B A t
  rw [dA] at uStock
  rw [dB] at vStock
  change A.card-(A.card*B.card-e)/(t+1)≤U.card at uStock
  change B.card-(A.card*B.card-e)/(t+1)≤V.card at vStock
  change threshold W.card≤e at large
  have difference := Nat.div_le_div_right (Nat.sub_le_sub_left large (A.card*B.card)) (c:=t+1)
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
  have dirty : R.card≤2*((A.card*B.card-e)/(t+1)) := by omega
  have top (z : Fin n) (hz : z∈W) : fee z≤6 := C13Order43MotifPaid.row_le v (inside hz) avoid
  have topU : ∀ z∈U,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_left V hz))
  have topV : ∀ z∈V,fee z≤6 := fun z hz=>top z (sub (Finset.mem_union_right U hz))
  have rows : A∪B⊆exterior T := coverW.symm ▸ inside
  have reverse : B∪A⊆exterior T := Finset.union_comm A B ▸ rows
  have aFee := shore U fee topU
    (by
      intro x y hx hy ne fx fy
      exact ne (Finset.card_le_one.mp (atMostOne v avoid apart rows t roomU bFar)
        _ (Finset.mem_filter.mpr ⟨hx,fx⟩) _ (Finset.mem_filter.mpr ⟨hy,fy⟩)))
  have bFee := shore V fee topV
    (by
      intro x y hx hy ne fx fy
      exact ne (Finset.card_le_one.mp (atMostOne v avoid apart.symm reverse t roomV aFar)
        _ (Finset.mem_filter.mpr ⟨hx,fx⟩) _ (Finset.mem_filter.mpr ⟨hy,fy⟩)))
  have cFee := Finset.sum_union (f:=fee) cApart
  change (∑ z∈C,fee z)=(∑ z∈U,fee z)+(∑ z∈V,fee z) at cFee
  have rFee := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at rFee
  change (∑ z∈R,fee z)≤R.card*6 at rFee
  have cR : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have whole := Finset.sum_union (f:=fee) cR
  rw [show C∪R=W from Finset.union_sdiff_of_subset sub] at whole
  change (∑ z∈W,fee z)=(∑ z∈C,fee z)+(∑ z∈R,fee z) at whole
  have pay : (∑ z∈W,fee z)≤2*W.card+8+4*R.card := by
    have cSize := Finset.card_le_card sub
    clear * - aFee bFee cFee rFee whole cardC cardR cSize
    omega
  rcases outside with ⟨eq,cash⟩|⟨smallCut,cash⟩
  · have size : W.card=32 := (congrArg Finset.card eq).trans width
    have tol : t=3 := fullTolerance size
    have floor : 242≤e := by
      change threshold W.card≤e at large
      rw [size,show threshold 32=242 by decide] at large
      exact large
    rw [←eq] at cash
    change G.edgeCount≤41+e+(∑ z∈W,fee z) at cash
    have mul := Nat.div_mul_le_self (A.card*B.card-e) 4
    have dirt := dirty
    rw [tol] at dirt
    change R.card≤2*((A.card*B.card-e)/4) at dirt
    clear * - dense floor size cash pay dirt product cap mul
    omega
  let dropped := exterior T \ W
  have droppedSize : dropped.card=32-W.card := (Finset.card_sdiff_of_subset inside).trans (congrArg (·-W.card) width)
  have disjoint : Disjoint W dropped :=
    Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have sum := Finset.sum_union (f:=fee) disjoint
  rw [show W∪dropped=exterior T from Finset.union_sdiff_of_subset inside] at sum
  have lost := Finset.sum_le_sum (s:=dropped)
    (fun z hz=>(C13Order43MotifPaid.row_le v (Finset.sdiff_subset hz) avoid : fee z≤6))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at lost
  change (∑ z∈dropped,fee z)≤dropped.card*6 at lost
  have remainderFee : (∑ z∈exterior T,fee z)≤116 := by
    clear * - sum lost droppedSize bulk pay dirty difference
    omega
  change G.edgeCount≤28+G.edgeCountIn (exterior T).toList+∑ z∈exterior T,fee z at cash
  omega

theorem sparse {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤41+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) :
    G.edgeCountIn (exterior T).toList≤241 := by
  by_contra! large
  apply excludes_on T tri eleven width avoid dense (exterior T) (Finset.Subset.rfl) (by omega) ?_ (.inl ⟨rfl,cash⟩)
  rw [width,show threshold 32=242 by decide]
  omega

theorem hereditary {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
        (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length))
    (W : Finset (Fin n)) (inside : W⊆exterior T) (small : 25≤W.card) :
    G.edgeCountIn W.toList < threshold W.card := by
  by_contra! large
  have bound := sparse tri eleven width avoid dense (by omega)
  exact excludes_on T tri eleven width avoid dense W inside small large (.inr ⟨bound,cash⟩)

#print axioms sparse
#print axioms hereditary
end Erdos556External.C13Order47TriangleElevenDense
