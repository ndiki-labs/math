module
import all OddExactEnd
import all OddNextCost
namespace Erdos556External.OddExactCeiling
open OddLower (long_same lit)
open OddSmallSelection
open Erdos556 RamseyC9 EdgeDeficitBudget OddFixedActualLayerStop188
open BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget
open OddCutBudgetArithmetic188 OddCutDefect188
open OddNext (first)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
variable {m : Nat} {c : (Col m)} {b : Fin 3}

private theorem crossing_cards {N : Nat} (left right : List (Fin N)) (distinct : (left ++ right).Nodup)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y, colour x y = colour y x) (c : Fin 3) :
    ((left.map ((RamseyC9.colourGraph colour symmetric c).degreeIn right)).sum) +
      ((fromLists left right distinct).missing colour c).card = left.length * right.length := by
  classical
  let pairs : List (Fin N × Fin N) := left ×ˢ right
  have nodup := List.nodup_append.mp distinct
  have pairsDistinct : pairs.Nodup := nodup.1.product nodup.2.1
  have product : pairs.toFinset = left.toFinset ×ˢ right.toFinset := by
    ext edge
    rcases edge with ⟨a, b⟩
    simp [pairs]
  let present := fun edge : Fin N × Fin N => colour edge.1 edge.2 = c
  have split := Finset.card_filter_add_card_filter_not (s := pairs.toFinset) present
  have actual : (pairs.toFinset.filter present).card =
      (left.map ((RamseyC9.colourGraph colour symmetric c).degreeIn right)).sum := by
    rw [pairsDistinct.card_eq_countP (P := present)]
    change (left.flatMap (fun a => right.map (fun b => (a, b)))).countP (fun p => decide (present p)) = _
    rw [List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro a inL
    rw [Function.comp_apply, List.countP_map, RamseyC9.Graph.degreeIn]
    apply List.countP_congr
    intro b inR
    have different := nodup.2.2 a inL b inR
    simp [present, RamseyC9.colourGraph, different]
  have card := List.toFinset_card_of_nodup pairsDistinct
  change pairs.toFinset.card = (left ×ˢ right).length at card
  rw [List.length_product] at card
  rw [actual, product] at split
  have missing : (fromLists left right distinct).missing colour c =
      (left.toFinset ×ˢ right.toFinset).filter (fun edge => ¬ present edge) := rfl
  rw [missing]
  rw [product] at card
  exact split.trans card


theorem lower_ceiling (eq : m=16) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b)
    (clean : (multipleDomain S.sides (exterior S.sides) c b).length=0) :
    (colourGraph c sym b).edgeCount≤2751 := by
  classical
  have enough : 12≤m := by omega
  have small : m≤19 := by omega
  have sideCap := shore enough c sym b free S
  let sides := S.sides
  let W := exterior sides
  let G := colourGraph c sym b
  let A := simpleDomain sides W c b
  let B := multipleDomain sides W c b
  have outside : ∀ x∈W,x∉pool sides :=
    fun x hx=>((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have ndW : W.Nodup := (List.nodup_finRange _).filter _
  have frame := S.distinct
  have split := List.nodup_append.mp frame
  have apart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    intro i x hx y hy
    cases i
    · exact split.2.2 x hx y hy
    exact (split.2.2 y hy x hx).symm
  have retained : S.lower≤2*m-4 := S.room
  obtain ⟨ndA,_,_,_,attachA⟩ := simple_domain_data (m:=m) (by omega) sides W ndW apart outside
    c sym b S.paths (by omega) (Nat.le_refl _) free
  have move := actual_partition sides W c b
  have countA : ∀ x∈A,G.degreeIn (pool sides) x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G (pool sides) frame x
    intro a ha d hd first last
    exact attachA x hx a ha d hd first.2 last.2
  have countB : ∀ x∈B,G.degreeIn (pool sides) x≤3*m := by
    intro x hx
    have inW := multiple_subset sides W c b hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true)
      (3*m) (sideCap false) (sideCap true) x
    intro a ha d hd xa xd
    exact BipartiteLayerCleaning.no_opposite_touches (m:=m) (by omega) sides apart c sym b
      S.paths (by omega) (Nat.le_refl _) free x (outside x inW) false a ha d hd xa.2 xd.2
  have rowsA := CutEdgeBudget.row_sum_le A (G.degreeIn (pool sides)) 1 countA
  have rowsB := CutEdgeBudget.row_sum_le B (G.degreeIn (pool sides)) (3*m) countB
  have double : B.length=0 := clean
  have vertexCount := (exterior_partition sides frame).length_eq
  change (sides false++sides true++W).length=(List.finRange (8*m+1)).length at vertexCount
  simp only [List.length_append,List.length_finRange] at vertexCount
  let lost := ((fromLists (sides false) (sides true) frame).missing c b).card
  have core : lost+G.edgeCountIn (pool sides)≤(sides false).length*(sides true).length := by
    have cross := crossing_cards (sides false) (sides true) frame c sym b
    have eq := G.edgeCountIn_append (sides false) (sides true)
    rw [CutEdgeBudget.independent_edges_zero G (sides false)
        (fun x hx y hy e=>S.independent false x hx y hy e.1 e.2),
      CutEdgeBudget.independent_edges_zero G (sides true)
        (fun x hx y hy e=>S.independent true x hx y hy e.1 e.2),
      Nat.zero_add] at eq
    change ((sides false).map (G.degreeIn (sides true))).sum + lost =
      (sides false).length*(sides true).length at cross
    change G.edgeCountIn (pool sides)=((sides false).map (G.degreeIn (sides true))).sum at eq
    omega
  have balance := BalancedCutProduct.product_cap (sides false).length (sides true).length
  have splitG := G.edgeCountIn_append (pool sides) (A++B)
  rw [G.edgeCountIn_perm move,CutEdgeBudget.cross_symmetric,List.map_append,List.sum_append] at splitG
  have totalEdges := G.edgeCountIn_perm ((move.append_left _).trans (exterior_partition sides frame))
  rw [G.edgeCountIn_finRange] at totalEdges
  rw [totalEdges] at splitG
  have wholeSize : A.length+B.length=W.length := by
    simpa only [A,B,List.length_append] using move.length_eq
  have outsideCount : G.edgeCountIn W+(missing G).edgeCountIn W=Nat.choose W.length 2 :=
    edges_partition G W ndW
  have paid : lost+G.edgeCount≤((sides false).length+(sides true).length)^2/4+
      (A.map (G.degreeIn (pool sides))).sum+B.length*(3*m)+G.edgeCountIn W := by
    rw [pow_two]
    omega
  have low : (sides false).length≤3*m := sideCap false
  have high : (sides true).length≤3*m := sideCap true
  have sizeA : A.toFinset.card=A.length := List.toFinset_card_of_nodup ndA
  have sizeS (j : Bool) : (sides j).toFinset.card=(sides j).length := by
    apply List.toFinset_card_of_nodup
    cases j
    · exact split.1
    exact split.2.1

  have extLarge : 2*m+1≤W.length := by omega
  have upper : 4*W.length≤9*m+3 := S.smallRest
  have exactW : W.toFinset.card=W.length := List.toFinset_card_of_nodup ndW

  by_contra! more
  change 2751<G.edgeCount at more
  rw [double,Nat.zero_mul] at paid
  have extBound : G.edgeCountIn W≤Nat.choose (2*m) 2+Nat.choose (W.length-2*m+1) 2 :=
    ExteriorStrictQuarter.source_exterior_bound (m:=m) (by omega) W ndW (by omega) (by omega) c sym b free
  rw [show Nat.choose (2*m) 2=496 by rw [eq];decide] at extBound
  have not35 : W.length≠35 := by
    intro n
    rw [show W.length-2*m+1=4 by omega,show Nat.choose 4 2=6 by decide] at extBound
    rw [show (sides false).length+(sides true).length=94 by omega,
      show 94^2/4=2209 by decide] at paid
    omega
  have not36 : W.length≠36 := by
    intro n
    rw [show W.length-2*m+1=5 by omega,show Nat.choose 5 2=10 by decide] at extBound
    rw [show (sides false).length+(sides true).length=93 by omega,
      show 93^2/4=2162 by decide] at paid
    omega
  have perm : W.toFinset.toList.Perm W := by
    apply (List.perm_ext_iff_of_nodup _ ndW).mpr
    · simp
    exact W.toFinset.nodup_toList
  let C := fun i=> (sides i).toFinset
  have L (i : Bool) : Layout c b (C i) (C (!i)) W.toFinset A.toFinset := layout enough sym free S i
  have R (i : Bool) : Layout c b (C (!i)) (C i) W.toFinset A.toFinset := by
    simpa only [Bool.not_not] using L (!i)

  have n33 : W.length≠33 := by
    intro n
    have deficit : 171≤(missing G).edgeCountIn W.toFinset.toList :=
      first eq sym (L false) (R false)
        (by unfold C;rw [sizeS];omega)
        (by unfold C;rw [sizeS];change 3*m≤(sides true).length;omega) (by omega) (by omega)
    rw [(missing G).edgeCountIn_perm perm] at deficit
    rw [n,show Nat.choose 33 2=528 by decide] at outsideCount
    rw [show (sides false).length+(sides true).length=96 by omega,
      show 96^2/4=2304 by decide] at paid
    omega
  have n : W.length=34 := by omega
  obtain ⟨i,h1,h2⟩ : ∃ i,(sides i).length=48 ∧ (sides (!i)).length=47 := by
    by_cases bigger : (sides true).length≤(sides false).length
    · exact ⟨false,by omega,by change (sides true).length=47;omega⟩
    exact ⟨true,by omega,by change (sides false).length=47;omega⟩
  rw [n,show Nat.choose 34 2=561 by decide] at outsideCount
  rw [show (sides false).length+(sides true).length=95 by omega,
      show 95^2/4=2256 by decide] at paid
  have cost : (missing G).edgeCountIn W.toFinset.toList≤99 := by
    rw [(missing G).edgeCountIn_perm perm]
    omega
  have wide : 48≤(C i).card := by unfold C;rw [sizeS];omega
  have large : 47≤(C (!i)).card := by unfold C;rw [sizeS];omega
  refine OddExactEnd.rule34 eq sym (L i) (R i) wide large (by omega) (by omega) cost

#print axioms lower_ceiling
end Erdos556External.OddExactCeiling
