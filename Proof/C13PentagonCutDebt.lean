module
public meta import Lean.PrivateName
import all C13ProjectedCut
import all C13TerminalMarking

/-! Christian Hissibini, private. Missing edges within the retained
cut are distinct from all the missing rows and columns charged to
discarded vertices. -/
namespace Erdos556External.C13PentagonCutDebt

open C13BipartiteDefects C13TerminalMarking
open C12ShortCircumference (relation edge_count)
open scoped BigOperators
set_option autoImplicit false

macro "pentagonDebt%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))

macro "pentagonTotal%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private noncomputable def missingPairs {n : Nat} (G : RamseyC9.Graph n) (X Y : Finset (Fin n)) :=
  (pentagonDebt% Erdos556External.C13DefectPacking.missingPairs) G X Y

private theorem pair_spec {n : Nat} {G : RamseyC9.Graph n} {A B : Finset (Fin n)} {x y : Fin n} :
    (x,y)∈missingPairs G A B ↔ x∈A ∧ y∈B ∧ ¬G.Adj x y :=
  (pentagonDebt% Erdos556External.C13DefectPacking.pair_spec)

private theorem projected {n : Nat} (G : RamseyC12.Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,(relation G).Adj i j→part i≠part j)
    (U V : Finset (Fin n)) (insideU : U⊆side part c) (insideV : V⊆side part (!c)) :
    (G.induced (C13ProjectedCut.label (U∪V)) (C13ProjectedCut.label (U∪V)).injective).edgeCount+
      (missingPairs (relation G) U V).card=U.card*V.card := by
  let embed := C13ProjectedCut.label (U∪V)
  let view := part ∘ embed
  let H := relation (G.induced embed embed.injective)
  have valid (i j : Fin (U∪V).card) (link : H.Adj i j) : view i≠view j := proper _ _ link
  obtain ⟨left,right⟩ := C13ProjectedCut.exact_side part c U V insideU insideV
  change (side view c).map embed=U at left
  change (side view (!c)).map embed=V at right
  let φ : Fin (U∪V).card × Fin (U∪V).card ↪ Fin n × Fin n :=
    ⟨fun t=>(embed t.1,embed t.2),fun _ _ eq=>Prod.ext
      (embed.injective (congrArg Prod.fst eq)) (embed.injective (congrArg Prod.snd eq))⟩
  have image : (missingPairs H (side view c) (side view (!c))).map φ=missingPairs (relation G) U V := by
    ext z
    obtain ⟨x,y⟩ := z
    constructor
    · intro hz
      obtain ⟨⟨i,j⟩,missing,same⟩ := Finset.mem_map.mp hz
      obtain ⟨hi,hj,no⟩ := pair_spec.mp missing
      have xy : embed i=x := congrArg Prod.fst same
      have yx : embed j=y := congrArg Prod.snd same
      refine pair_spec.mpr ⟨?_,?_,?_⟩
      · rw [←left]
        exact Finset.mem_map.mpr ⟨i,hi,xy⟩
      · rw [←right]
        exact Finset.mem_map.mpr ⟨j,hj,yx⟩
      intro link
      apply no
      change (relation G).Adj (embed i) (embed j)
      rwa [xy,yx]
    intro hz
    obtain ⟨hx,hy,no⟩ := pair_spec.mp hz
    rw [←left] at hx
    rw [←right] at hy
    obtain ⟨i,hi,xy⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,yx⟩ := Finset.mem_map.mp hy
    refine Finset.mem_map.mpr ⟨(i,j),pair_spec.mpr ⟨hi,hj,?_⟩,Prod.ext xy yx⟩
    intro link
    change (relation G).Adj (embed i) (embed j) at link
    exact no (xy ▸ yx ▸ link)
  have leftCount := congrArg Finset.card left
  have rightCount := congrArg Finset.card right
  rw [Finset.card_map] at leftCount rightCount
  have pieces := congrArg Finset.card image
  rw [Finset.card_map] at pieces
  have rows := (pentagonDebt% Erdos556External.C13DefectPacking.count_rows) H view c (side view c)
  change (missingPairs H (side view c) (side view (!c))).card=_ at rows
  have counts := oriented H view valid c
  rw [leftCount,rightCount,←rows,pieces] at counts
  exact (edge_count (G.induced embed embed.injective)) ▸ counts

theorem account {n : Nat} (G : RamseyC12.Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,(relation G).Adj i j→part i≠part j)
    (leftSize : 8≤(side part c).card) (rightSize : 8≤(side part (!c)).card) :
    let H := relation G
    let A := weak H part c 8
    let B := weak H part (!c) 8
    let U := retained H part c 8
    let V := retained H part (!c) 8
    let da := A.card*((side part (!c)).card-8+1)
    let db := B.card*((side part c).card-8+1)
    let debt := max (max da db) (da+db-A.card*B.card)
    G.edgeCount+debt+U.card*V.card ≤ (side part c).card*(side part (!c)).card+
      (G.induced (C13ProjectedCut.label (U∪V)) (C13ProjectedCut.label (U∪V)).injective).edgeCount := by
  classical
  intro H A B U V da db debt
  let D := missingPairs H (side part c) (side part (!c))
  let R := missingPairs H A (side part (!c))
  let C := missingPairs H (side part c) B
  let T := missingPairs H U V
  have asub : A⊆side part c := Finset.filter_subset _ _
  have bsub : B⊆side part (!c) := Finset.filter_subset _ _
  have usub : U⊆side part c := Finset.filter_subset _ _
  have vsub : V⊆side part (!c) := Finset.filter_subset _ _
  have rowNo : Disjoint A U := Finset.disjoint_left.mpr
    (fun _ ha hu=>Nat.not_le_of_lt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hu).2)
  have colNo : Disjoint B V := Finset.disjoint_left.mpr
    (fun _ hb hv=>Nat.not_le_of_lt (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hv).2)
  have split : Disjoint (R∪C) T := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ xy inT
    have inside := pair_spec.mp inT
    rcases Finset.mem_union.mp xy with lowRow | lowCol
    · exact Finset.disjoint_left.mp rowNo (pair_spec.mp lowRow).1 inside.1
    exact Finset.disjoint_left.mp colNo (pair_spec.mp lowCol).2.1 inside.2.1
  have rSub : R⊆D := by
    rintro ⟨x,y⟩ has
    obtain ⟨ha,hb,no⟩ := pair_spec.mp has
    exact pair_spec.mpr ⟨asub ha,hb,no⟩
  have cSub : C⊆D := by
    rintro ⟨x,y⟩ has
    obtain ⟨ha,hb,no⟩ := pair_spec.mp has
    exact pair_spec.mpr ⟨ha,bsub hb,no⟩
  have tSub : T⊆D := by
    rintro ⟨x,y⟩ has
    obtain ⟨ha,hb,no⟩ := pair_spec.mp has
    exact pair_spec.mpr ⟨usub ha,vsub hb,no⟩
  have bound := Finset.card_le_card (Finset.union_subset (Finset.union_subset rSub cSub) tSub)
  rw [Finset.card_union_of_disjoint split] at bound
  have rowCap : R.card≤(R∪C).card := Finset.card_le_card Finset.subset_union_left
  have colCap : C.card≤(R∪C).card := Finset.card_le_card Finset.subset_union_right
  have intersect : R∩C⊆A ×ˢ B := by
    rintro ⟨x,y⟩ yes
    obtain ⟨atR,atC⟩ := Finset.mem_inter.mp yes
    exact Finset.mem_product.mpr ⟨(pair_spec.mp atR).1,(pair_spec.mp atC).2.1⟩
  have new := Finset.card_le_card intersect
  rw [Finset.card_product] at new
  have overlap := Finset.card_union_add_card_inter R C
  have low (d : Bool) (fit : 8≤(side part (!d)).card) (x : Fin n) (h : x∈weak H part d 8) :
      (side part (!d)).card-8+1≤(defects H part d x).card := by
    have cost := (pentagonTotal% Erdos556External.C13BipartiteDefects.row_total) H part d x
    have degree := (Finset.mem_filter.mp h).2
    omega
  have fromA := Finset.sum_le_sum (s:=A) (low c rightSize)
  have fromB := Finset.sum_le_sum (s:=B) (low (!c) (by simpa only [Bool.not_not] using leftSize))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Bool.not_not] at fromA fromB
  have rows := (pentagonDebt% Erdos556External.C13DefectPacking.count_rows) H part c A
  have cols := (pentagonDebt% Erdos556External.C13DefectPacking.count_columns) H part c B
  have full := (pentagonDebt% Erdos556External.C13DefectPacking.count_rows) H part c (side part c)
  change R.card=_ at rows
  change C.card=_ at cols
  change D.card=_ at full
  rw [←rows] at fromA
  rw [←cols] at fromB
  change da≤R.card at fromA
  change db≤C.card at fromB
  have whole := oriented H part proper c
  rw [←full] at whole
  have z : da+db-A.card*B.card+T.card≤D.card := by omega
  have y : max da db+T.card≤D.card := by
    rcases le_total da db with order | order
    · rw [max_eq_right order]
      omega
    rw [max_eq_left order]
    omega
  have extra : debt+T.card≤D.card := by
    change max (max da db) (da+db-A.card*B.card)+T.card≤D.card
    rcases le_total (max da db) (da+db-A.card*B.card) with order | order
    · rwa [max_eq_right order]
    rwa [max_eq_left order]
  have keep := projected G part c proper U V usub vsub
  change _+T.card=U.card*V.card at keep
  have exactCount : H.edgeCount=G.edgeCount := edge_count G
  rw [exactCount] at whole
  omega

set_option pp.fullNames true in
#check @account
#print axioms account

end Erdos556External.C13PentagonCutDebt
