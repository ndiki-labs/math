module
import all C13AugmentedWitnesses
import all C13MixedBridgeLayouts

/-! Christian Hissibini, private. Opposite internal colours.
A pair with distinct red endpoints gives a red cycle. Otherwise
two nearly complete witnesses use eleven vertices of the green cliques. -/
namespace Erdos556External.C13AugmentedOppositeColour

open Erdos556 C13AugmentedKernel C13AugmentedWitnesses C13MixedBridgeLayouts
open scoped BigOperators
set_option autoImplicit false

private def pair (u v : Fin 49) (ne : u≠v) : Fin 2↪Fin 49 :=
  ⟨![u,v],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim⟩

private theorem pair_mem {u v : Fin 49} {ne : u≠v} {S : Finset (Fin 49)}
    (hu : u∈S) (hv : v∈S) (i : Fin 2) : pair u v ne i∈S := by
  fin_cases i
  · exact hu
  exact hv

private theorem redFrom (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (A B R W : Finset (Fin 49)) (aSize : 4≤A.card) (bSize : 4≤B.card) (rSize : 4≤R.card)
    (ab : Disjoint A B) (ar : Disjoint A R) (br : Disjoint B R)
    (wa : Disjoint W A) (wb : Disjoint W B) (wr : Disjoint W R)
    (cut : ∀ x∈A,∀ y∈B,colour x y=red)
    (inside : ∀ x∈R,∀ y∈R,x≠y→colour x y=red)
    (links : ∀ w∈W,∀ r∈R,colour w r=red)
    (u v p q : Fin 49) (uw : u∈W) (vw : v∈W) (uv : u≠v)
    (pa : p∈A) (side : Bool) (atQ : q∈if side then B else A) (pq : p≠q)
    (first : colour u p=red) (last : colour v q=red) : MonochromaticCycle 13 colour := by
  have placements :
      ∃ (a b : Fin 4↪Fin 49), (∀ i,a i∈A) ∧ (∀ i,b i∈B) ∧ a 0=p ∧
        (if side then b 0 else a 1)=q := by
    cases side
    · obtain ⟨a,h0,h1,home⟩ := selectPair A (by decide : 2≤4) aSize p q pa atQ pq
      obtain ⟨b,bHome⟩ := select B bSize
      exact ⟨a,b,home,bHome,h0,h1⟩
    obtain ⟨a,h0,home⟩ := selectFirst A aSize p pa
    obtain ⟨b,h1,bHome⟩ := selectFirst B bSize q atQ
    exact ⟨a,b,home,bHome,h0,h1⟩
  obtain ⟨a,b,homeA,homeB,a0,endAt⟩ := placements
  obtain ⟨r,homeR⟩ := select R rSize
  let w := pair u v uv
  have homeW (i : Fin 2) : w i∈W := pair_mem uw vw i
  have startAt : colour (w 0) (a 0)=red := by rw [a0];exact first
  have finishAt : colour (w 1) (if side then b 0 else a 1)=red := by rw [endAt];exact last
  exact redCycle colour symm red a b r w
    (fun i j eq=>Finset.disjoint_left.mp ab (homeA i) (eq.symm ▸ homeB j))
    (fun i j eq=>Finset.disjoint_left.mp ar (homeA i) (eq.symm ▸ homeR j))
    (fun i j eq=>Finset.disjoint_left.mp br (homeB i) (eq.symm ▸ homeR j))
    (fun i j eq=>Finset.disjoint_left.mp wa (homeW j) (eq ▸ homeA i))
    (fun i j eq=>Finset.disjoint_left.mp wb (homeW j) (eq ▸ homeB i))
    (fun i j eq=>Finset.disjoint_left.mp wr (homeW j) (eq ▸ homeR i))
    (fun i j=>cut _ (homeA i) _ (homeB j))
    (fun i j ne=>inside _ (homeR i) _ (homeR j) (fun eq=>ne (r.injective eq)))
    (fun i j=>links _ (homeW i) _ (homeR j)) side startAt finishAt

private theorem goodPair (colour : EdgeColouring 49) (green : Fin 3)
    (D : Finset (Fin 49)) (size : 4≤D.card) (u v : Fin 49)
    (uOne : ∀ x∈D,∀ y∈D,colour u x≠green → colour u y≠green → x=y)
    (vOne : ∀ x∈D,∀ y∈D,colour v x≠green → colour v y≠green → x=y) :
    ∃ x∈D,∃ y∈D,x≠y ∧ colour u x=green ∧ colour v y=green := by
  classical
  let good (w : Fin 49) := D.filter (fun x=>colour w x=green)
  let bad (w : Fin 49) := D.filter (fun x=>colour w x≠green)
  have split (w : Fin 49) : (good w).card+(bad w).card=D.card :=
    Finset.card_filter_add_card_filter_not ..
  have credit (w : Fin 49) (one : ∀ x∈D,∀ y∈D,colour w x≠green → colour w y≠green → x=y) :
      3≤(good w).card := by
    have cap : (bad w).card≤1 := by
      by_contra! large
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
      exact ne (one x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have h := split w
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(good u).card by have := credit u uOne;omega)
  have still : 0<((good v).erase x).card := by
    have size := credit v vOne
    by_cases mem : x∈good v
    · rw [Finset.card_erase_of_mem mem]
      omega
    rw [Finset.erase_eq_of_notMem mem]
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp still
  obtain ⟨yNe,yGood⟩ := Finset.mem_erase.mp hy
  exact ⟨x,(Finset.mem_filter.mp hx).1,y,(Finset.mem_filter.mp yGood).1,
    yNe.symm,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp yGood).2⟩

private theorem greenFrom (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (green : Fin 3) (A B : Finset (Fin 49)) (aSize : 4≤A.card) (bSize : 4≤B.card) (sum : 11≤A.card+B.card)
    (ab : Disjoint A B) (u v : Fin 49) (uv : u≠v)
    (away : ∀ x∈A∪B,x≠u ∧ x≠v)
    (insideA : ∀ x∈A,∀ y∈A,x≠y→colour x y=green)
    (insideB : ∀ x∈B,∀ y∈B,x≠y→colour x y=green)
    (fewU : ∀ x∈A∪B,∀ y∈A∪B,colour u x≠green→colour u y≠green→x=y)
    (fewV : ∀ x∈A∪B,∀ y∈A∪B,colour v x≠green→colour v y≠green→x=y) :
    MonochromaticCycle 13 colour := by
  let m := min 7 A.card
  let n := 11-m
  have hm : 4≤m ∧ m≤A.card := by dsimp [m];omega
  have hn : 4≤n ∧ n≤B.card := by dsimp [n,m];omega
  have total : m+n=11 := by dsimp [n,m];omega
  obtain ⟨p,hp,q,hq,pq,hpu,hqv⟩ := goodPair colour green A aSize u v
    (fun x hx y hy=>fewU x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
    (fun x hx y hy=>fewV x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
  obtain ⟨s,hs,t,ht,st,hsu,htv⟩ := goodPair colour green B bSize u v
    (fun x hx y hy=>fewU x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
    (fun x hx y hy=>fewV x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
  obtain ⟨a,a0,a1,onA⟩ := selectPair A (show 2≤m by omega) hm.2 p q hp hq pq
  obtain ⟨b,b0,b1,onB⟩ := selectPair B (show 2≤n by omega) hn.2 s t hs ht st
  let W := pair u v uv
  have aFresh (i : Fin m) (j : Fin 2) : a i≠W j := by
    have h := away _ (Finset.mem_union_left _ (onA i))
    fin_cases j
    · exact h.1
    exact h.2
  have bFresh (i : Fin n) (j : Fin 2) : b i≠W j := by
    have h := away _ (Finset.mem_union_right _ (onB i))
    fin_cases j
    · exact h.1
    exact h.2
  apply greenCycle colour symm green hm.1 hn.1 total a b W
    (fun i j eq=>Finset.disjoint_left.mp ab (onA i) (eq.symm ▸ onB j)) aFresh bFresh
    (fun i j ne=>insideA _ (onA i) _ (onA j) (fun eq=>ne (a.injective eq)))
    (fun i j ne=>insideB _ (onB i) _ (onB j) (fun eq=>ne (b.injective eq)))
  · intro w
    fin_cases w
    · exact (congrArg (colour u) a0).trans hpu
    exact (congrArg (colour v) a1).trans hqv
  intro w
  fin_cases w
  · exact (congrArg (colour u) b0).trans hsu
  exact (congrArg (colour v) b1).trans htv

theorem excludes (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) {a ax b bx : Finset (Fin 49)}
    (K : Nucleus colour symm green red a ax) (L : Nucleus colour symm red green b bx)
    (W : Finset (Fin 49)) (enough : 8≤W.card)
    (apart : Disjoint (a∪ax) (b∪bx)) (freshA : Disjoint W (a∪ax)) (freshB : Disjoint W (b∪bx))
    (paintA : ∀ w∈W,∀ x∈a,colour w x=green ∨ colour w x=red)
    (paintB : ∀ w∈W,∀ x∈b,colour w x=red ∨ colour w x=green)
    (no13 : ¬MonochromaticCycle 13 colour) : False := by
  classical
  let U := ↥(W : Set (Fin 49))
  have claim (w : U) : ∃ tag : Bool,∀ x∈clique K tag,colour w.val x=red :=
    choose colour symm green red K w.val (Finset.disjoint_left.mp freshA w.property) (paintA w.val w.property) no13
  let tag (w : U) := Classical.choose (claim w)
  let part (flag : Bool) : Finset U := Finset.univ.filter (fun w=>tag w=flag)
  have sum : (∑ f : Bool,(part f).card)=W.card := by
    have total := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset U) (Finset.univ : Finset Bool) tag
    simpa [part,U] using total
  have both : (part false).card+(part true).card=W.card := by
    rw [show (Finset.univ : Finset Bool)={false,true} by decide +kernel] at sum
    simpa using sum
  obtain ⟨flag,large⟩ : ∃ flag,4≤(part flag).card := by
    by_contra! small
    have h := small false
    have k := small true
    omega
  let R := clique K flag
  let Rw := (part flag).map ⟨Subtype.val,Subtype.val_injective⟩
  have rwSize : 4≤Rw.card := by simpa [Rw] using large
  have inW : Rw⊆W := by
    intro w hw
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hw
    exact u.property
  have certified (w : Fin 49) (hw : w∈Rw) (r : Fin 49) (hr : r∈R) : colour w r=red := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    have mark : tag u=flag := (Finset.mem_filter.mp hu).2
    apply Classical.choose_spec (claim u) r
    change r∈clique K (tag u)
    rw [mark]
    exact hr
  let A := L.small
  let B := L.large
  have sizeA : 4≤A.card := L.smallMin
  have sizeB : 4≤B.card := (by decide : 4≤5).trans L.largeMin
  have aBase : A⊆b := L.smallBase
  have bBase : B⊆b := L.largeBase
  have aSide : A⊆b∪bx := fun x hx=>Finset.mem_union_left _ (aBase hx)
  have bSide : B⊆b∪bx := fun x hx=>Finset.mem_union_left _ (bBase hx)
  have rSide : R⊆a∪ax := fun x hx=>Finset.mem_union_left _ (clique_subset K flag hx)
  have ab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,h⟩ := L.smallFull x hx
    obtain ⟨j,k⟩ := L.largeFull x hy
    exact L.cross.separate i j (h.trans k.symm))
  have disA : Disjoint A R := Disjoint.mono aSide rSide apart.symm
  have disB : Disjoint B R := Disjoint.mono bSide rSide apart.symm
  have wa : Disjoint Rw A := Disjoint.mono inW aSide freshB
  have wb : Disjoint Rw B := Disjoint.mono inW bSide freshB
  have wr : Disjoint Rw R := Disjoint.mono inW rSide freshA
  have cut : ∀ x∈A,∀ y∈B,colour x y=red := L.acrossClean
  have obstruct (u v : Fin 49) (hu : u∈Rw) (hv : v∈Rw) (uv : u≠v)
      (x y : Fin 49) (hx : x∈A∪B) (hy : y∈A∪B)
      (rx : colour u x=red) (ry : colour v y=red) : x=y := by
    by_contra different
    have sizeR := (card_range K flag).1
    have ring := inside K flag
    apply no13
    rcases Finset.mem_union.mp hx with hA|hB <;> rcases Finset.mem_union.mp hy with kA|kB
    · exact redFrom colour symm red A B R Rw sizeA sizeB sizeR ab disA disB wa wb wr
        cut ring certified u v x y hu hv uv hA false kA different rx ry
    · exact redFrom colour symm red A B R Rw sizeA sizeB sizeR ab disA disB wa wb wr
        cut ring certified u v x y hu hv uv hA true kB different rx ry
    · exact redFrom colour symm red B A R Rw sizeB sizeA sizeR ab.symm disB disA wb wa wr
        (fun x hx y hy=>(symm x y).trans (cut y hy x hx)) ring certified u v x y hu hv uv hB true kA different rx ry
    exact redFrom colour symm red B A R Rw sizeB sizeA sizeR ab.symm disB disA wb wa wr
      (fun x hx y hy=>(symm x y).trans (cut y hy x hx)) ring certified u v x y hu hv uv hB false kB different rx ry
  let bad (w : Fin 49) := ∃ x∈A∪B,∃ y∈A∪B,x≠y ∧ colour w x=red ∧ colour w y=red
  let poor := Rw.filter bad
  have cap : poor.card≤1 := by
    by_contra! more
    obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp more
    obtain ⟨ru,uPoor⟩ := Finset.mem_filter.mp hu
    obtain ⟨rv,vPoor⟩ := Finset.mem_filter.mp hv
    obtain ⟨x,hx,y,hy,ne,redX,redY⟩ := uPoor
    obtain ⟨z,hz,_,_,_,redZ,_⟩ := vPoor
    exact ne ((obstruct u v ru rv uv x z hx hz redX redZ).trans
      (obstruct u v ru rv uv y z hy hz redY redZ).symm)
  let ready := Rw\poor
  have readyCount : 1<ready.card := by
    change 1<(Rw\poor).card
    rw [Finset.card_sdiff_of_subset (show poor⊆Rw from Finset.filter_subset ..)]
    omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp readyCount
  have still (w : Fin 49) (hw : w∈ready) : w∈Rw ∧ ¬bad w := by
    obtain ⟨mem,notPoor⟩ := Finset.mem_sdiff.mp hw
    exact ⟨mem,fun h=>notPoor (Finset.mem_filter.mpr ⟨mem,h⟩)⟩
  have inBase : A∪B⊆b := Finset.union_subset aBase bBase
  have few (w : Fin 49) (hw : w∈ready) : ∀ x∈A∪B,∀ y∈A∪B,colour w x≠green → colour w y≠green→x=y := by
    obtain ⟨hw,notBad⟩ := still w hw
    intro x hx y hy noX noY
    by_contra ne
    exact notBad ⟨x,hx,y,hy,ne,(paintB w (inW hw) x (inBase hx)).resolve_right noX,
      (paintB w (inW hw) y (inBase hy)).resolve_right noY⟩
  exact no13 (greenFrom colour symm green A B sizeA sizeB L.combined ab u v uv
    (fun x hx=>⟨fun eq=>Finset.disjoint_left.mp freshB (inW (still u hu).1)
          (eq ▸ Finset.mem_union_left _ (inBase hx)),
        fun eq=>Finset.disjoint_left.mp freshB (inW (still v hv).1)
          (eq ▸ Finset.mem_union_left _ (inBase hx))⟩)
    L.insideSmall L.insideLarge (few u hu) (few v hv))

#print axioms excludes
end Erdos556External.C13AugmentedOppositeColour
