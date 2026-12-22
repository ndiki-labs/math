module
import all Erdos556External.OddFixedRamp188
import all Erdos556External.MultipleLayerBudget
import all Erdos556External.ExteriorStrictQuarter

/-! Christian Hissibini, private. Convert a physical saturated cut with
the retained prescribed paths to the exact missing-edge budget of the
two-cut argument. The exterior is the true complement of both shores. -/
namespace Erdos556External.OddSaturatedBudget188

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

theorem from_actual_saturation {m lower upper : Nat} (large : 87≤m)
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
      record.excess = (ActualBipartiteLayers.exterior sides).length-2*m := by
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
  have multipleDegree : ∀ x∈multiples,G.degreeIn (pool sides) x≤3*m+1 := by
    intro x hx
    have inExt := multiple_subset sides ext colour c hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true)
      (3*m+1) (shoreCaps false) (shoreCaps true) x
    intro a ha b hb xa xb
    exact no_opposite_touches (by omega : 2≤m) sides apart colour symmetric c paths low high absence
      x (outside x inExt) false a ha b hb xa.2 xb.2
  have budget := count_from_partition (sides false) (sides true) simples multiples cutDistinct
    colour symmetric c whole (independent false) (independent true) (3*m+1) simpleDegree multipleDegree
  change (cut.missing colour c).card+G.edgeCount≤
    (sides false).length*(sides true).length+simples.length+(3*m+1)*multiples.length+
      G.edgeCountIn (simples++multiples) at budget
  rw [G.edgeCountIn_perm partExt] at budget
  have outsideCount : simples.length+multiples.length=ext.length := by
    simpa only [List.length_append] using partExt.length_eq
  have fewMultiple : multiples.length≤1 := few
  have multiply := Nat.mul_le_mul_left (3*m) fewMultiple
  rw [Nat.add_mul,Nat.one_mul] at budget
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
    by rw [rightSize]; exact shoreCaps true,?_⟩,rfl⟩
  change (cut.missing colour c).card+G.edgeCount≤cap m a
  have outsideOrders := outsideCount.trans extSize
  unfold cap
  omega

#print axioms from_actual_saturation

end Erdos556External.OddSaturatedBudget188
