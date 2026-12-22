module
import all Erdos556External.OddSaturatedBudget188

/-! Christian Hissibini, private. Weakening the accepted C129 post-departure contract to the m=21–64 ramp. -/
namespace Erdos556External.Odd21SaturatedBudget

open Erdos556 RamseyC9 OddCutGeometry188 OddCutDefect188 OddTwoCuts188 OddCutBudgetArithmetic188
open BipartiteLayerTransport BipartiteLayerCleaning SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false

private theorem balanced_product (a b : Nat) : a*b≤(a+b)^2/4 := by
  have square : (4*(a*b) : Nat)≤(a+b)^2 := by
    have signed : 4*(a : Int)*(b : Int)≤((a : Int)+(b : Int))^2 := by
      nlinarith only [sq_nonneg ((a : Int)-(b : Int))]
    exact_mod_cast (show 4*((a : Int)*(b : Int))≤((a : Int)+(b : Int))^2 from by
      simpa only [←mul_assoc] using signed)
  omega

theorem from_actual_saturation {m lower upper : Nat} (large : 21≤m)
    (sides : Bool → List (Fin (8*m+1))) (colour : Erdos556.EdgeColouring (8*m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (cutDistinct : (pool sides).Nodup) (initialOrder : 4*m+1≤(pool sides).length)
    (independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y → colour x y≠c)
    (paths : ExactPaths (fun x y => colour x y=c) sides lower upper)
    (low : lower≤2*m-1) (high : 2*m-1≤upper)
    (shoreCaps : ∀ i,(sides i).length≤3*m+1)
    (outsideLower : 2*m≤(ActualBipartiteLayers.exterior sides).length)
    (few : (multipleDomain sides (ActualBipartiteLayers.exterior sides) colour c).length≤1) :
    ∃ record : SaturatedCut colour symmetric c,
      record.excess = (ActualBipartiteLayers.exterior sides).length-2*m ∧
      record.cut=fromLists (sides false) (sides true) cutDistinct ∧
      (m=21 → record.excess=2 → (record.cut.missing colour c).card+
        (colourGraph colour symmetric c).edgeCount+1≤cap m record.excess) := by
  classical
  let ext := ActualBipartiteLayers.exterior sides
  let G := colourGraph colour symmetric c
  let simples := simpleDomain sides ext colour c
  let multiples := multipleDomain sides ext colour c
  let cut := fromLists (sides false) (sides true) cutDistinct
  have partition := ActualBipartiteLayers.exterior_partition sides cutDistinct
  have partExt := actual_partition sides ext colour c
  have whole : (sides false ++ sides true ++ (simples ++ multiples)).Perm (List.finRange (8*m+1)) :=
    (partExt.append_left (pool sides)).trans partition
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have outside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have apart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    have split := (List.nodup_append.mp cutDistinct).2.2
    intro i x hx y hy
    cases i
    · exact split x hx y hy
    · exact (split y hy x hx).symm
  obtain ⟨_,_,_,_,simple⟩ := simple_domain_data (by omega : 2≤m) sides ext extDistinct apart outside
    colour symmetric c paths low high absence
  have simpleDegree : ∀ x∈simples,G.degreeIn (pool sides) x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G (pool sides) cutDistinct x
    intro a ha b hb edgeA edgeB
    exact simple x hx a ha b hb edgeA.2 edgeB.2
  let larger := max (sides false).length (sides true).length
  have adjusted : larger≤3*m+1 := max_le (shoreCaps false) (shoreCaps true)
  have largePositive : 1≤larger := by
    have start := initialOrder
    simp only [pool,List.length_append] at start
    have f : (sides false).length≤larger := le_max_left _ _
    have t : (sides true).length≤larger := le_max_right _ _
    omega
  have multipleDegree : ∀ x∈multiples,G.degreeIn (pool sides) x≤larger := by
    intro x hx
    have inExt := multiple_subset sides ext colour c hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true)
      larger (le_max_left _ _) (le_max_right _ _) x
    intro a ha b hb xa xb
    exact no_opposite_touches (by omega : 2≤m) sides apart colour symmetric c paths low high absence
      x (outside x inExt) false a ha b hb xa.2 xb.2
  have budget := count_from_partition (sides false) (sides true) simples multiples cutDistinct
    colour symmetric c whole (independent false) (independent true) larger simpleDegree multipleDegree
  change (cut.missing colour c).card+G.edgeCount≤
    (sides false).length*(sides true).length+simples.length+larger*multiples.length+
      G.edgeCountIn (simples++multiples) at budget
  rw [G.edgeCountIn_perm partExt] at budget
  have outsideCount : simples.length+multiples.length=ext.length := by
    simpa only [List.length_append] using partExt.length_eq
  have fewMultiple : multiples.length≤1 := few
  have multiply := Nat.mul_le_mul_left (larger-1) fewMultiple
  have splitLarger : larger=larger-1+1 := by omega
  have expanded : larger*multiples.length=(larger-1)*multiples.length+multiples.length := by
    calc
      larger*multiples.length=(larger-1+1)*multiples.length := congrArg (fun k=>k*multiples.length) splitLarger
      _=(larger-1)*multiples.length+multiples.length := by rw [Nat.add_mul,Nat.one_mul]
  rw [expanded] at budget
  simp only [Nat.mul_one] at multiply
  have allCount := partition.length_eq
  change (sides false ++ sides true ++ ext).length=(List.finRange (8*m+1)).length at allCount
  simp only [List.length_append,List.length_finRange] at allCount
  have enough : 4*m+1≤(sides false).length+(sides true).length := by
    simpa only [pool,List.length_append] using initialOrder
  have extUpper : ext.length≤4*m := by omega
  let a := ext.length-2*m
  have extSize : ext.length=2*m+a := (Nat.add_sub_of_le outsideLower).symm
  have shoreSize : (sides false).length+(sides true).length=6*m+1-a := by
    calc
      _ = 8*m+1-ext.length := by omega
      _ = _ := by rw [extSize]; omega
  have FG := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m)
    ext extDistinct outsideLower extUpper colour symmetric c absence
  have offset : ext.length-2*m+1=a+1 := rfl
  rw [offset] at FG
  have firstChoose := InitialHereditaryCore.choose_twice (2*m)
  have lastChoose := InitialHereditaryCore.choose_twice (a+1)
  rw [show a+1-1=a by omega,Nat.mul_comm (a+1) a] at lastChoose
  have exteriorBound : G.edgeCountIn ext≤outsideEdges m a := by
    change G.edgeCountIn ext≤Nat.choose (2*m) 2+Nat.choose (a+1) 2 at FG
    unfold outsideEdges
    omega
  have product := balanced_product (sides false).length (sides true).length
  rw [shoreSize] at product
  have outsideEq := fromLists_outside (sides false) (sides true) ext cutDistinct partition
  change cut.outside=ext.toFinset at outsideEq
  have outsideCard : cut.outside.card=2*m+a := by
    rw [outsideEq,List.toFinset_card_of_nodup extDistinct,extSize]
  have leftSize : cut.left.card=(sides false).length :=
    List.toFinset_card_of_nodup (List.nodup_append.mp cutDistinct).1
  have rightSize : cut.right.card=(sides true).length :=
    List.toFinset_card_of_nodup (List.nodup_append.mp cutDistinct).2.1
  refine ⟨⟨cut,a,outsideCard,by rw [leftSize]; exact shoreCaps false,
    by rw [rightSize]; exact shoreCaps true,?_⟩,rfl,rfl,?_⟩
  · change (cut.missing colour c).card+G.edgeCount≤cap m a
    have outsideOrders := outsideCount.trans extSize
    unfold cap
    omega
  intro fixed two
  subst m
  change a=2 at two
  have quantities : ∀ x y : Fin 65, x.val+y.val=125 →
      x.val*y.val+max x.val y.val+1≤3970 := by decide +kernel
  have sumShore : (sides false).length+(sides true).length=125 := by rw [shoreSize,two]
  have cuts := quantities ⟨(sides false).length,by have h:=shoreCaps false;omega⟩
    ⟨(sides true).length,by have h:=shoreCaps true;omega⟩ sumShore
  change (sides false).length*(sides true).length+larger+1≤3970 at cuts
  change (cut.missing colour c).card+G.edgeCount+1≤cap 21 a
  have capTwo : cap 21 a=4877 := by rw [two]; decide
  have extSizeFixed : ext.length=44 := by rw [extSize,two]
  have outsideSmall : G.edgeCountIn ext≤864 := by
    have bound := exteriorBound
    rw [two] at bound
    exact bound.trans (by decide)
  omega

#print axioms from_actual_saturation

end Erdos556External.Odd21SaturatedBudget
