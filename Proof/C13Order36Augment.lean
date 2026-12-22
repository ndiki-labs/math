module
public meta import Lean.PrivateName
import all C13OutsideWitnessReserve
import all C13CleanAugmentedClosure

/-! Christian Hissibini, private. The exceptional shore of size
sixteen gets one vertex outside both blocks. If this vertex has a
blue neighbour in the reserve, that neighbour is the single
auxiliary of the opposite shore. -/
namespace Erdos556External.C13Order36Augment

open RamseyC9 C13PathBlockDecomposition C13TwelveVertexBlock C13OutsideWitnessReserve
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

macro "reserveFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13OutsideWitnessReserve name.getId))

private def Independent (G : Graph 49) (D : Finset (Fin 49)) : Prop :=
  ∀ x∈D,∀ y∈D,¬G.Adj x y

structure Shores (G : Graph 49) (B C : VertexSubset 49) where
  small : Finset (Fin 49)
  large : Finset (Fin 49)
  smallBase : small⊆points B\points C
  largeBase : large⊆points B\points C
  apart : Disjoint small large
  smallInd : Independent G small
  largeInd : Independent G large
  atLeast16 : 16≤small.card
  atLeast18 : 18≤large.card
  exceptional : small.card<17 → 19≤large.card

private theorem ready (G : Graph 49) (A B W : Finset (Fin 49)) (z : Fin 49)
    (aSize : A.card=17) (bSize : B.card=18) (wSize : W.card=11) (zMem : z∈W)
    (apart : Disjoint A B) (wA : Disjoint W A) (wB : Disjoint W B)
    (indA : Independent G A) (indB : Independent G B)
    (clearA : ∀ a∈A,∀ w∈W.erase z,¬G.Adj a w) (clearB : ∀ b∈B,∀ w∈W,¬G.Adj b w) :
    Nonempty (C13CleanAugmentedClosure.Input G) := by
  classical
  let U := W.erase z
  have uSize : U.card=10 := by rw [Finset.card_erase_of_mem zMem,wSize]
  obtain ⟨Y,inside,ySize⟩ := Finset.exists_subset_card_eq (show 2≤U.card by omega)
  let X := U\Y
  have xSize : X.card=8 := by rw [Finset.card_sdiff_of_subset inside,uSize,ySize]
  have yW : Y⊆W := fun x hx=>(Finset.mem_erase.mp (inside hx)).2
  have xW : X⊆W := fun x hx=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
  have xU : X⊆U := Finset.sdiff_subset
  have aY : Disjoint A Y := Disjoint.mono_right yW wA.symm
  have yB : Disjoint Y B := Disjoint.mono_left yW wB
  have xA : Disjoint X A := Disjoint.mono_left xW wA
  have xB : Disjoint X B := Disjoint.mono_left xW wB
  have xY : Disjoint X Y := Finset.disjoint_left.mpr (fun x hx=> (Finset.mem_sdiff.mp hx).2)
  have yZ : Disjoint Y ({z} : Finset (Fin 49)) := Finset.disjoint_left.mpr (by
    intro x hx hz
    exact (Finset.mem_erase.mp (inside hx)).1 (Finset.mem_singleton.mp hz))
  have xZ : Disjoint X ({z} : Finset (Fin 49)) := Finset.disjoint_left.mpr (by
    intro x hx hz
    exact (Finset.mem_erase.mp (xU hx)).1 (Finset.mem_singleton.mp hz))
  have az : Disjoint A ({z} : Finset (Fin 49)) :=
    Disjoint.mono_right (Finset.singleton_subset_iff.mpr zMem) wA.symm
  have bz : Disjoint B ({z} : Finset (Fin 49)) :=
    Disjoint.mono_right (Finset.singleton_subset_iff.mpr zMem) wB.symm
  refine ⟨⟨A,B,Y,{z},X,?_,?_,by omega,by simp,by omega,?_,?_,?_,?_,?_⟩⟩
  · rw [Finset.card_union_of_disjoint aY,aSize,ySize]
  · rw [Finset.card_union_of_disjoint bz,bSize,Finset.card_singleton]
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨apart,az⟩,
      Finset.disjoint_union_right.mpr ⟨yB,yZ⟩⟩
  · exact Finset.disjoint_union_right.mpr ⟨xA,xY⟩
  · exact Finset.disjoint_union_right.mpr ⟨xB,xZ⟩
  · intro a ha v hv
    rcases Finset.mem_union.mp hv with av|x
    · rcases Finset.mem_union.mp av with ma|y
      · exact indA a ha v ma
      exact clearA a ha v (inside y)
    exact clearA a ha v (xU x)
  intro b hb v hv
  rcases Finset.mem_union.mp hv with bv|x
  · rcases Finset.mem_union.mp bv with same|zOnly
    · exact indB b hb v same
    exact clearB b hb v ((Finset.mem_singleton.mp zOnly).symm ▸ zMem)
  exact clearB b hb v (xW x)

theorem augment (G : Graph 49) (D : G.BlockDecomposition) (B C : VertexSubset 49)
    (pickedB : B∈D.blocks) (pickedC : C∈D.blocks) (bOrder : B.order=36) (cOrder : C.order=12)
    (stable : StableCap G 20) (S : Shores G B C) (R : Reserve G B C) :
    Nonempty (C13CleanAugmentedClosure.Input G) := by
  classical
  let W := R.witnesses
  have countW : W.card=11 := R.count
  have wB (w : Fin 49) (hw : w∈W) : w∉points B := (Finset.mem_sdiff.mp (R.outside hw)).2
  have wC (w : Fin 49) (hw : w∈W) : w∈points C := (Finset.mem_sdiff.mp (R.outside hw)).1
  have wClean (T : Finset (Fin 49)) (sub : T⊆points B\points C) :
      ∀ t∈T,∀ w∈W,¬G.Adj t w := fun t ht w hw h=>R.free w hw t (sub ht) (G.symmetric h)
  have wDisjoint (T : Finset (Fin 49)) (sub : T⊆points B\points C) : Disjoint W T :=
    Finset.disjoint_left.mpr (fun w hw ht=>wB w hw (Finset.mem_sdiff.mp (sub ht)).1)
  obtain ⟨L,onLarge,lSize⟩ := Finset.exists_subset_card_eq S.atLeast18
  have lBase : L⊆points B\points C := onLarge.trans S.largeBase
  have lInd : Independent G L := fun x hx y hy=>S.largeInd x (onLarge hx) y (onLarge hy)
  have freeL := wDisjoint L lBase
  have cleanL := wClean L lBase
  by_cases ordinary : 17≤S.small.card
  · obtain ⟨A,onSmall,aSize⟩ := Finset.exists_subset_card_eq ordinary
    have aBase : A⊆points B\points C := onSmall.trans S.smallBase
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<W.card by omega)
    exact ready G A L W z aSize lSize countW hz (Disjoint.mono onSmall onLarge S.apart)
      (wDisjoint A aBase) freeL (fun x hx y hy=>S.smallInd x (onSmall hx) y (onSmall hy)) lInd
      (fun x hx y hy=>wClean A aBase x hx y (Finset.mem_erase.mp hy).2) cleanL
  let exterior := (Finset.univ : Finset (Fin 49))\(points B∪points C)
  have room : 0<exterior.card := by
    have cap := Finset.card_union_le (points B) (points C)
    rw [pointCount B,pointCount C,bOrder,cOrder] at cap
    change 0<((Finset.univ : Finset (Fin 49))\(points B∪points C)).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp room
  have uB : u∉points B := fun h=>(Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
  have uC : u∉points C := fun h=>(Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ h)
  have uW : u∉W := fun h=>uC (wC u h)
  have one (x y : Fin 49) (hx : x∈W) (hy : y∈W) (first : G.Adj u x) (second : G.Adj u y) : x=y :=
    (reserveFact% Erdos556External.C13OutsideWitnessReserve.atMostOne)
      D C pickedC uC (wC x hx) (wC y hy) first second
  obtain ⟨z,hz,remaining⟩ : ∃ z∈W,∀ w∈W.erase z,¬G.Adj u w := by
    by_cases knows : ∃ z∈W,G.Adj u z
    · obtain ⟨z,hz,uz⟩ := knows
      exact ⟨z,hz,fun w hw e=>(Finset.mem_erase.mp hw).1 (one w z (Finset.mem_erase.mp hw).2 hz e uz)⟩
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<W.card by omega)
    exact ⟨z,hz,fun w hw e=>knows ⟨w,(Finset.mem_erase.mp hw).2,e⟩⟩
  have uClean (x : Fin 49) (hx : x∈S.small) : ¬G.Adj u x := by
    intro h
    have other (y : Fin 49) (hy : y∈S.large) : ¬G.Adj u y := by
      intro linked
      have eq := (reserveFact% Erdos556External.C13OutsideWitnessReserve.atMostOne) D B pickedB uB
        (Finset.mem_sdiff.mp (S.smallBase hx)).1 (Finset.mem_sdiff.mp (S.largeBase hy)).1 h linked
      exact Finset.disjoint_left.mp S.apart hx (eq.symm ▸ hy)
    have plenty : (W.erase z).card=10 := by rw [Finset.card_erase_of_mem hz,countW]
    obtain ⟨v,rest⟩ := Finset.card_pos.mp (show 0<(W.erase z).card by omega)
    have hv := (Finset.mem_erase.mp rest).2
    have vFree := remaining v rest
    have different : u≠v := fun eq=>uW (eq.symm ▸ hv)
    have vn : v∉S.large := fun atLarge=>wB v hv (Finset.mem_sdiff.mp (S.largeBase atLarge)).1
    have un : u∉insert v S.large := by
      rintro inside
      rcases Finset.mem_insert.mp inside with eq|there
      · exact different eq
      exact uB (Finset.mem_sdiff.mp (S.largeBase there)).1
    let F := insert u (insert v S.large)
    have ind : Independent G F := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with atU|ha
      · rw [atU]
        rcases Finset.mem_insert.mp hb with atU|hb
        · rw [atU]
          exact G.loopless u
        rcases Finset.mem_insert.mp hb with atV|hb
        · rw [atV]
          exact vFree
        exact other b hb
      rcases Finset.mem_insert.mp hb with atU|hb
      · rw [atU]
        rcases Finset.mem_insert.mp ha with atV|ha
        · rw [atV]
          exact fun rel=>vFree (G.symmetric rel)
        exact fun rel=>other a ha (G.symmetric rel)
      rcases Finset.mem_insert.mp ha with atV|ha
      · rw [atV]
        rcases Finset.mem_insert.mp hb with atV|hb
        · rw [atV]
          exact G.loopless v
        exact R.free v hv b (S.largeBase hb)
      rcases Finset.mem_insert.mp hb with atV|hb
      · rw [atV]
        exact fun rel=>R.free v hv a (S.largeBase ha) (G.symmetric rel)
      exact S.largeInd a ha b hb
    have cap := stable F ind
    have large := S.exceptional (by omega)
    change (insert u (insert v S.large)).card≤20 at cap
    rw [Finset.card_insert_of_notMem un,Finset.card_insert_of_notMem vn] at cap
    omega
  let A := insert u S.small
  have aSize : A.card=17 := by
    have fresh : u∉S.small := fun mem=>uB (Finset.mem_sdiff.mp (S.smallBase mem)).1
    change (insert u S.small).card=17
    rw [Finset.card_insert_of_notMem fresh]
    have := S.atLeast16
    omega
  have apart : Disjoint A L := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact uB (Finset.mem_sdiff.mp (lBase hy)).1
    exact Finset.disjoint_left.mp S.apart hx (onLarge hy))
  have wA : Disjoint W A := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact uW hx
    exact wB x hx (Finset.mem_sdiff.mp (S.smallBase hy)).1)
  have insideA : Independent G A := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with atU|hx
    · rw [atU]
      rcases Finset.mem_insert.mp hy with atU|hy
      · rw [atU]
        exact G.loopless u
      exact uClean y hy
    rcases Finset.mem_insert.mp hy with atU|hy
    · rw [atU]
      exact fun rel=>uClean x hx (G.symmetric rel)
    exact S.smallInd x hx y hy
  have clearA (x : Fin 49) (hx : x∈A) (w : Fin 49) (hw : w∈W.erase z) : ¬G.Adj x w := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact remaining w hw
    exact wClean S.small S.smallBase x hx w (Finset.mem_erase.mp hw).2
  exact ready G A L W z aSize lSize countW hz apart wA freeL insideA lInd clearA cleanL

#print axioms augment
end Erdos556External.C13Order36Augment
