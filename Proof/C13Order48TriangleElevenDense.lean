module
import all C13Order47TriangleElevenDense
import all C13Order48TriangleElevenShore
import all C13KeptCutDefects

/-! The refined support and defect counts on the full exterior of
the order-48 block, when its triangular return has eleven edges. -/
namespace Erdos556External.C13Order48TriangleElevenDense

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


open C13Order47TriangleElevenDense (threshold)

private theorem resources (m a : Fin 34) (lo : 27≤m.val) (fit : a.val≤m.val)
    (enough : threshold m.val≤a.val*(m.val-a.val)) :
    11≤a.val ∧ 11≤m.val-a.val ∧
    6≤a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
    6≤m.val-a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧ a.val*(m.val-a.val)≤m.val*m.val/4 := by
  have certified : ∀ m a : Fin 34,27≤m.val→a.val≤m.val→
      threshold m.val≤a.val*(m.val-a.val)→11≤a.val ∧ 11≤m.val-a.val ∧
      6≤a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
      6≤m.val-a.val-(a.val*(m.val-a.val)-threshold m.val)/4 ∧
      a.val*(m.val-a.val)≤m.val*m.val/4 := by decide +kernel
  exact certified m a lo fit enough

private theorem finiteDebt : ∀ a d : Fin 15, d.val≤a.val→∀ x y : Fin 4,
    x.val≤d.val/4→y.val≤d.val/4→4*(x.val+y.val)≤d.val+x.val*y.val→
    258+a.val-d.val+4*(x.val+y.val)≤278 := by decide +kernel

private structure Budget (m e bill : Nat) where
  product : Nat
  rejectedLeft : Nat
  rejectedRight : Nat
  capacity : product≤m*m/4
  edges : e≤product
  one : rejectedLeft≤(product-e)/4
  two : rejectedRight≤(product-e)/4
  joint : 4*(rejectedLeft+rejectedRight)≤product-e+rejectedLeft*rejectedRight
  fee : bill≤2*m+4*(rejectedLeft+rejectedRight)

private theorem count {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (avoid : ¬G.ContainsCycle 13)
    (W : Finset (Fin n)) (inside : W⊆exterior T) (lower : 27≤W.card) (upper : W.card≤33)
    (large : threshold W.card≤G.edgeCountIn W.toList) :
    Nonempty (Budget W.card (G.edgeCountIn W.toList)
      (∑ z∈W,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) := by
  classical
  let e := G.edgeCountIn W.toList
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  let fee (z : Fin n) := (support v z).length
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
    change F.edgeCount≤_ at cap
    rw [exactEdges] at cap
    have comparison : ∀ i : Fin 34, (27 ≤ i.val) → C13SixLightCircumference.cap i.val < C13Order47TriangleElevenDense.threshold i.val := by
      decide +kernel
    exact (not_lt_of_ge (large.trans cap)) (comparison ⟨W.card,by omega⟩ lower)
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
  let t := 3
  have bSize : W.card-A.card=B.card := by omega
  have aFit : A.card<34 := by omega
  have largeProduct : threshold W.card≤A.card*(W.card-A.card) := by rw [bSize];exact large.trans product
  obtain ⟨aFar,bFar,aRoom,bRoom,capacity⟩ := resources ⟨W.card,by omega⟩ ⟨A.card,aFit⟩ lower
    (by change A.card≤W.card;omega) largeProduct
  change 11≤W.card-A.card at bFar
  change 6≤A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at aRoom
  change 6≤W.card-A.card-(A.card*(W.card-A.card)-threshold W.card)/4 at bRoom
  change A.card*(W.card-A.card)≤W.card*W.card/4 at capacity
  rw [bSize] at bFar aRoom bRoom capacity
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
  have difference := Nat.div_le_div_right (Nat.sub_le_sub_left large (A.card*B.card)) (c:=t+1)
  change _/4≤_/4 at difference
  have roomU : 6≤U.card := by change _-_/4≤_ at uStock;omega
  have roomV : 6≤V.card := by change _-_/4≤_ at vStock;omega
  have uSubset : U⊆A := Finset.filter_subset _ _
  have vSubset : V⊆B := Finset.filter_subset _ _
  have cApart : Disjoint U V := apart.mono uSubset vSubset
  let C := U∪V
  let R := W\C
  have sub : C⊆W := coverW ▸ Finset.union_subset_union uSubset vSubset
  have cardC : C.card=U.card+V.card := Finset.card_union_of_disjoint cApart
  have cardR : R.card=W.card-C.card := Finset.card_sdiff_of_subset sub
  have top (z : Fin n) (hz : z∈W) : fee z≤6 := C13Order43MotifPaid.row_le v (inside hz) avoid
  have rows : A∪B⊆exterior T := coverW.symm ▸ inside
  have reverse : B∪A⊆exterior T := Finset.union_comm A B ▸ rows
  have aFee := C13Order48TriangleElevenShore.fee v avoid apart rows t roomU bFar
  have bFee := C13Order48TriangleElevenShore.fee v avoid apart.symm reverse t roomV aFar
  have cFee := Finset.sum_union (f:=fee) cApart
  change (∑ z∈C,fee z)=(∑ z∈U,fee z)+(∑ z∈V,fee z) at cFee
  have rFee := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at rFee
  change (∑ z∈R,fee z)≤R.card*6 at rFee
  have cR : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have whole := Finset.sum_union (f:=fee) cR
  rw [show C∪R=W from Finset.union_sdiff_of_subset sub] at whole
  change (∑ z∈W,fee z)=(∑ z∈C,fee z)+(∑ z∈R,fee z) at whole
  have pay : (∑ z∈W,fee z)≤2*W.card+4*R.card := by
    have cSize := Finset.card_le_card sub
    change (∑ z∈U,fee z)≤2*U.card at aFee
    change (∑ z∈V,fee z)≤2*V.card at bFee
    clear * - aFee bFee cFee rFee whole cardC cardR cSize
    omega
  let x := A.card-U.card
  let y := B.card-V.card
  let d := A.card*B.card-e
  have lfit : U.card≤A.card := Finset.card_le_card uSubset
  have rfit : V.card≤B.card := Finset.card_le_card vSubset
  have ls : x≤d/4 := by dsimp only [x,d];change _-_/4≤_ at uStock;omega
  have rs : y≤d/4 := by dsimp only [y,d];change _-_/4≤_ at vStock;omega
  have joint := C13KeptCutDefects.paid G A B t
  rw [dA] at joint
  change 4*(x+y)≤d+x*y at joint
  have rejected : R.card=x+y := by dsimp only [x,y];omega
  rw [rejected] at pay
  exact ⟨⟨A.card*B.card,x,y,capacity,product,ls,rs,joint,pay⟩⟩

theorem sparse {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=33)
    (avoid : ¬G.ContainsCycle 13) (dense : 391≤G.edgeCount)
    (cash : G.edgeCount≤41+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) :
    G.edgeCountIn (exterior T).toList≤257 := by
  by_contra! excess
  have h : threshold (exterior T).card=258 := by rw [width] <;> decide
  obtain ⟨C⟩ := count tri eleven avoid (exterior T) (Finset.Subset.rfl) (by omega) (by omega)
    (h.symm ▸ excess)
  let e := G.edgeCountIn (exterior T).toList
  let product := C.product
  let x := C.rejectedLeft
  let y := C.rejectedRight
  let d := product-e
  have amount : (exterior T).card*(exterior T).card/4=272 := by rw [width] <;> decide
  have top : product≤272 := C.capacity.trans_eq amount
  have he : e≤product := C.edges
  have one : x≤d/4 := C.one
  have two : y≤d/4 := C.two
  have joint : 4*(x+y)≤d+x*y := C.joint
  have xa : x<4 := by dsimp only [d,e] at one;omega
  have ya : y<4 := by dsimp only [d,e] at two;omega
  have aa : product-258<15 := by omega
  have dd : d<15 := by dsimp only [d,e];omega
  have dfit : d≤product-258 := by dsimp only [d,e];omega
  have capPaid := finiteDebt ⟨product-258,aa⟩ ⟨d,dd⟩ dfit ⟨x,xa⟩ ⟨y,ya⟩ one two joint
  change 258+(product-258)-d+4*(x+y)≤278 at capPaid
  have fee := C.fee
  rw [show 2*(exterior T).card=66 by rw [width] <;> decide] at fee
  change (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)≤
    66+4*(x+y) at fee
  dsimp only [d,e] at capPaid
  omega

private theorem totalFee : ∀ m : Fin 34,27≤m.val→∀ d : Fin 15,
    d.val≤m.val*m.val/4-threshold m.val→∀ x y : Fin 4,
    x.val≤d.val/4→y.val≤d.val/4→4*(x.val+y.val)≤d.val+x.val*y.val→
    2*m.val+4*(x.val+y.val)+6*(33-m.val)≤102 := by decide +kernel

theorem hereditary {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (eleven : T.route.length=11) (width : (exterior T).card=33)
    (avoid : ¬G.ContainsCycle 13) (dense : 391≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length))
    (W : Finset (Fin n)) (inside : W⊆exterior T) (lo : 27≤W.card) :
    G.edgeCountIn W.toList<threshold W.card := by
  classical
  by_contra! large
  have hi : W.card≤33 := (Finset.card_le_card inside).trans_eq width
  obtain ⟨C⟩ := count tri eleven avoid W inside lo hi large
  let m := W.card
  let e := G.edgeCountIn W.toList
  let d := C.product-e
  let x := C.rejectedLeft
  let y := C.rejectedRight
  have edge := C.edges
  have top := C.capacity
  have dc : d≤m*m/4-threshold m := by change C.product-e≤_;dsimp only [m,e];omega
  have maxD : ∀ j : Fin 34,27≤j.val→j.val*j.val/4-threshold j.val≤14 := by decide +kernel
  have upper := maxD ⟨m,by dsimp only [m];omega⟩ lo
  change m*m/4-threshold m≤14 at upper
  have one : x≤d/4 := C.one
  have two : y≤d/4 := C.two
  have joint : 4*(x+y)≤d+x*y := C.joint
  have xa : x<4 := by omega
  have ya : y<4 := by omega
  have boundW := totalFee ⟨m,by dsimp only [m];omega⟩ lo ⟨d,by omega⟩ dc
    ⟨x,xa⟩ ⟨y,ya⟩ one two joint
  change 2*m+4*(x+y)+6*(33-m)≤102 at boundW
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  let fee (z : Fin n) := (support v z).length
  let L := exterior T\W
  have clean : Disjoint W L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have equal := Finset.sum_union (f:=fee) clean
  rw [show W∪L=exterior T by exact Finset.union_sdiff_of_subset inside] at equal
  have quantity : L.card=33-m := (Finset.card_sdiff_of_subset inside).trans (congrArg (·-W.card) width)
  have cap := Finset.sum_le_sum (s:=L) (fun x hx=>C13Order43MotifPaid.row_le v (Finset.sdiff_subset hx) avoid)
  change (∑ z∈L,fee z)≤∑ z∈L,6 at cap
  rw [Finset.sum_const,Nat.nsmul_eq_mul,quantity] at cap
  have counted : (∑ z∈W,fee z)≤2*m+4*(x+y) := C.fee
  have sparseW := sparse tri eleven width avoid dense (by omega : _)
  change G.edgeCount≤28+G.edgeCountIn (exterior T).toList+∑ z∈exterior T,fee z at cash
  omega

#print axioms sparse
#print axioms hereditary
end Erdos556External.C13Order48TriangleElevenDense
