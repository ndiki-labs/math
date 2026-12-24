module
public meta import Lean.PrivateName
import all Erdos556External.OddCutDefect188
import all Erdos556External.LowDeficitFirstColour
import all Odd28GoodRoutes
import all Odd28DominantDeficit
import all Erdos556External.ShortRemainderDense
import all Erdos556External.SelectedDegreeBudget

/-! Christian Hissibini, private. Count the exceptional vertices in
the actual remainder. The chosen subgraph loses a single vertex.
Its Hamilton orders may use all retained vertices. A two-edge route
between good ends uses a common neighbour in the original subgraph. -/
namespace Erdos556External.Odd57DominantCeiling

open RamseyC9 SimpleGraph EdgeDeficitBudget ShortRemainderDense LowDeficitRemainder
set_option autoImplicit false
set_option maxHeartbeats 0

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget OddFixedActualLayerStop188
open EdgeDeficitBudget LowDeficitRemainder OddCutBudgetArithmetic188 OddCutGeometry188 OddCutDefect188
set_option autoImplicit false

macro "c75DeficitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderFirstColour name.getId))

macro "c75LongRemainderFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderDensityTransfer name.getId))

macro "c57CrossingCards%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddCutDefect188
    `Erdos556External.OddCutDefect188.crossing_cards))

theorem near_bound {m : Nat} (fixed : m=28) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (size : (exterior S.sides).length=2*m+1) :
    ((fromLists (S.sides false) (S.sides true) S.distinct).missing colour c).card+
      (colourGraph colour sym c).edgeCount≤11*m^2+2*m+7 := by
  classical
  let sides := S.sides
  let W := exterior sides
  let G := colourGraph colour sym c
  let A := simpleDomain sides W colour c
  let B := multipleDomain sides W colour c
  let touched := fun x : Fin (8*m+1) => ∃ i a,a∈sides i ∧ colour x a=c
  have outside : ∀ x∈W,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  have ndW : W.Nodup := (List.nodup_finRange _).filter _
  have frame := S.distinct
  let cut := fromLists (sides false) (sides true) frame
  let lost := (cut.missing colour c).card
  have split := List.nodup_append.mp frame
  have apart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    intro i x hx y hy
    cases i
    · exact split.2.2 x hx y hy
    · exact (split.2.2 y hy x hx).symm
  have retained := S.room
  obtain ⟨ndA,subA,_,_,attachA⟩ := simple_domain_data (by omega : 2≤m) sides W ndW apart outside
    colour sym c S.paths (by omega) (Nat.le_refl _) absence
  have move := actual_partition sides W colour c
  have countA : ∀ x∈A,G.degreeIn (pool sides) x≤1 := by
    intro x hx
    apply CutEdgeBudget.simple_degree_le_one G (pool sides) frame x
    intro a ha b hb first last
    exact attachA x hx a ha b hb first.2 last.2
  have countZero : ∀ x∈A,¬touched x → G.degreeIn (pool sides) x=0 := by
    intro x hx no
    apply CutEdgeBudget.degree_zero G (pool sides) x
    intro y hy edge
    rcases List.mem_append.mp hy with left | right
    · exact no ⟨false,y,left,edge.2⟩
    · exact no ⟨true,y,right,edge.2⟩
  have countB : ∀ x∈B,G.degreeIn (pool sides) x≤3*m+1 := by
    intro x hx
    have inW := multiple_subset sides W colour c hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true)
      (3*m+1) (sideCap false) (sideCap true) x
    intro a ha b hb xa xb
    exact BipartiteLayerCleaning.no_opposite_touches (by omega : 2≤m) sides apart colour sym c S.paths
      (by omega) (Nat.le_refl _) absence x (outside x inW) false a ha b hb xa.2 xb.2
  have rowsA := CutEdgeBudget.row_sum_le A (G.degreeIn (pool sides)) 1 countA
  have rowsB := CutEdgeBudget.row_sum_le B (G.degreeIn (pool sides)) (3*m+1) countB
  have double := S.few
  change B.length≤1 at double
  have vertexCount := (exterior_partition sides frame).length_eq
  change (sides false++sides true++W).length=(List.finRange (8*m+1)).length at vertexCount
  simp only [List.length_append,List.length_finRange] at vertexCount
  change W.length=2*m+1 at size
  have t : (sides false).length+(sides true).length=6*m := by omega
  have p := BalancedCutProduct.product_cap (sides false).length (sides true).length
  rw [t,show (6*m)*(6*m)=4*(9*m^2) by ring,Nat.mul_div_cancel_left _ (by decide : 0<4)] at p
  have splitG := G.edgeCountIn_append (pool sides) (A++B)
  rw [G.edgeCountIn_perm move,CutEdgeBudget.cross_symmetric,List.map_append,List.sum_append] at splitG
  have totalEdges := G.edgeCountIn_perm ((move.append_left _).trans (exterior_partition sides frame))
  rw [G.edgeCountIn_finRange] at totalEdges
  rw [totalEdges] at splitG
  have coreCap : lost+G.edgeCountIn (pool sides)≤9*m^2 := by
    have cross := (c57CrossingCards%) (sides false) (sides true) frame colour sym c
    have exactEdges := G.edgeCountIn_append (sides false) (sides true)
    rw [CutEdgeBudget.independent_edges_zero G (sides false)
        (fun x hx y hy e=>S.independent false x hx y hy e.1 e.2),
      CutEdgeBudget.independent_edges_zero G (sides true)
        (fun x hx y hy e=>S.independent true x hx y hy e.1 e.2),
      Nat.zero_add] at exactEdges
    change ((sides false).map (G.degreeIn (sides true))).sum + lost =
      (sides false).length*(sides true).length at cross
    change G.edgeCountIn (pool sides)=((sides false).map (G.degreeIn (sides true))).sum at exactEdges
    omega
  have wholeSize : A.length+B.length=W.length := by
    simpa only [A,B,List.length_append] using move.length_eq
  have outsideCount : G.edgeCountIn W+(missing G).edgeCountIn W=Nat.choose W.length 2 :=
    edges_partition G W ndW
  let deficit := (missing G).edgeCountIn W
  have total := InitialHereditaryCore.choose_twice W.length
  rw [size,show 2*m+1-1=2*m by omega,show (2*m+1)*(2*m)=4*m^2+2*m by ring] at total
  have halfEdges : Nat.choose W.length 2=2*m^2+m := by rw [size];omega
  rw [halfEdges] at outsideCount
  by_cases fewer : deficit≤105
  · have avoid : ¬ExteriorBlockReduction.ContainsExact G (2*m+1) := by
      rintro ⟨vertices,distinct,edges⟩
      exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
    obtain ⟨z,zIn,minimum,fewBad,fewerBad,saved⟩ := Odd28DominantDeficit.remove_one G W ndW size fixed avoid fewer
    let H := W.erase z
    let good := H.filter (fun w=>decide (¬bad G m H w))
    let contacted := good.filter (fun w=>decide (touched w))
    change (H.filter (fun v=>decide (bad G m H v))).length≤2 at fewBad
    change (missing G).edgeCountIn W≤76 → (H.filter (fun v=>decide (bad G m H v))).length=0 ∧
      (missing G).edgeCountIn H+54≤(missing G).edgeCountIn W at fewerBad
    have debit : (missing G).edgeCountIn H+28≤deficit := saved
    have remaining : (missing G).edgeCountIn H≤77 := by omega
    have hSize : H.length=2*m := by
      dsimp only [H]
      rw [List.length_erase_of_mem zIn,size]
      omega
    have partition : H.length=good.length+(H.filter (fun w=>decide (bad G m H w))).length := by
      have split := List.length_eq_countP_add_countP (fun w=>decide (¬bad G m H w)) (l := H)
      simp only [List.countP_eq_length_filter] at split
      have opposite : (fun w=>decide (¬decide (¬bad G m H w)=true))=
          (fun w=>decide (bad G m H w)) := by
        funext w
        by_cases badVertex : bad G m H w <;> simp [badVertex]
      rwa [opposite] at split
    have data := Odd28GoodRoutes.physical_good colour sym c H (ndW.erase z) hSize
      fixed minimum remaining
    have independent : ∀ x∈contacted,∀ y∈contacted,¬G.Adj x y := by
      intro x hx y hy edge
      obtain ⟨xGood,xAttached⟩ := List.mem_filter.mp hx
      obtain ⟨yGood,yAttached⟩ := List.mem_filter.mp hy
      obtain ⟨xIn,xSmall⟩ := List.mem_filter.mp xGood
      obtain ⟨yIn,ySmall⟩ := List.mem_filter.mp yGood
      exact LowDeficitAttachments.independent_good_attached (by omega) colour sym c sides H
        (fun w member => outside w (List.erase_subset member)) S.paths (by omega) absence
        (fun w=>¬bad G m H w) data x xIn y yIn edge.1
        (of_decide_eq_true xSmall) (of_decide_eq_true ySmall)

        (show touched x from of_decide_eq_true xAttached)
        (show touched y from of_decide_eq_true yAttached) edge.2
    have commonSub : contacted.Sublist H := List.filter_sublist.trans List.filter_sublist
    have independentCap := edges_partition G contacted ((ndW.erase z).sublist commonSub)
    rw [CutEdgeBudget.independent_edges_zero G contacted independent,Nat.zero_add] at independentCap
    have budget := sublist_edges (missing G) commonSub
    rw [independentCap] at budget
    have kept : good.Nodup := (ndW.erase z).filter _
    have eachMultiple (w : Fin (8*m+1)) (member : w∈B) : touched w := by
      change w∈multipleDomain sides W colour c at member
      unfold multipleDomain at member
      obtain ⟨_,has⟩ := List.mem_filter.mp member
      rcases List.mem_append.mp (of_decide_eq_true has) with first|last
      · obtain ⟨a,ha,_,_,_,edge,_⟩ := ((mem_multiple sides W colour c false w).mp first).2
        exact ⟨false,a,ha,edge⟩
      obtain ⟨a,ha,_,_,_,edge,_⟩ := ((mem_multiple sides W colour c true w).mp last).2
      exact ⟨true,a,ha,edge⟩
    have keptMultiple : B.filter (fun w=>decide (touched w))=B :=
      List.filter_eq_self.mpr (fun w h=>decide_eq_true (eachMultiple w h))
    have wholeTouch := (move.filter (fun w=>decide (touched w))).length_eq
    rw [List.filter_append,keptMultiple,List.length_append] at wholeTouch
    change (A.filter (fun w=>decide (touched w))).length+B.length=
      (W.filter (fun w=>decide (touched w))).length at wholeTouch
    have rowsSimple := (c75DeficitFact% Erdos556External.ShortRemainderFirstColour.selected_row_bound)
      A (G.degreeIn (pool sides)) touched countA countZero
    rw [Nat.mul_comm B.length,Nat.add_mul,Nat.one_mul] at rowsB
    have extra := Nat.mul_le_mul_left (3*m) double
    have attachedBudget :
        (A.map (G.degreeIn (pool sides))).sum+(B.map (G.degreeIn (pool sides))).sum≤
          (W.filter (fun w=>decide (touched w))).length+3*m := by
      simp only [Nat.mul_one] at extra
      omega
    have fg := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) W ndW (by omega) (by omega)
      colour sym c absence
    rw [size,show 2*m+1-2*m+1=2 by omega,show Nat.choose 2 2=1 by decide] at fg
    have exteriorBound : G.edgeCountIn W≤Nat.choose (2*m) 2+1 := fg
    have twice := InitialHereditaryCore.choose_twice (2*m)
    have tr : (2*m)*(2*m-1)+2*m=4*m^2 := by
      have predecessor : 2*m-1+1=2*m := by omega
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor];ring
    have lowDeficit : 55≤deficit := by omega
    have touchedCap (k : Nat) (lengthBound : contacted.length≤k)
        (badBound : (H.filter (fun w=>decide (bad G m H w))).length≤2) :
        (W.filter (fun w=>decide (touched w))).length≤k+3 := by
      have loss : W.length≤good.length+3 := by omega
      have touches := TwoClassCounting.restriction_loss W good (fun w=>decide (touched w)) 3
        ndW kept (fun _ member=>List.erase_subset (List.mem_filter.mp member).1) loss
      exact touches.trans (Nat.add_le_add_right lengthBound _)
    have boundContact (k : Nat) (smaller : (missing G).edgeCountIn H<Nat.choose (k+1) 2) :
        contacted.length≤k := by
      by_contra! tooMany
      have mono := Nat.choose_le_choose 2 tooMany
      change Nat.choose (k+1) 2≤Nat.choose contacted.length 2 at mono
      omega
    have touchedNone (k : Nat) (lengthBound : contacted.length≤k)
        (noBad : (H.filter (fun w=>decide (bad G m H w))).length=0) :
        (W.filter (fun w=>decide (touched w))).length≤k+1 := by
      have loss : W.length≤good.length+1 := by omega
      have touches := TwoClassCounting.restriction_loss W good (fun w=>decide (touched w)) 1
        ndW kept (fun _ member=>List.erase_subset (List.mem_filter.mp member).1) loss
      exact touches.trans (Nat.add_le_add_right lengthBound _)
    by_cases low : deficit≤76
    · obtain ⟨noBad,lowDebit⟩ := fewerBad low
      change (missing G).edgeCountIn H+54≤deficit at lowDebit
      by_cases first : deficit≤56
      · have sizeBound : (missing G).edgeCountIn H<Nat.choose (2+1) 2 := by
          rw [show Nat.choose (2+1) 2=3 by decide]
          omega
        have touches := touchedNone 2 (boundContact 2 sizeBound) noBad
        change lost+G.edgeCount≤11*m^2+2*m+7
        omega
      have sizeBound : (missing G).edgeCountIn H<Nat.choose (7+1) 2 := by
        rw [show Nat.choose (7+1) 2=28 by decide]
        omega
      have touches := touchedNone 7 (boundContact 7 sizeBound) noBad
      change lost+G.edgeCount≤11*m^2+2*m+7
      omega
    by_cases mid : deficit≤96
    · have small : (missing G).edgeCountIn H<Nat.choose (12+1) 2 := by
        rw [show Nat.choose (12+1) 2=78 by decide]
        omega
      have touches := touchedCap 12 (boundContact 12 small) fewBad
      change lost+G.edgeCount≤11*m^2+2*m+7
      omega
    have small : (missing G).edgeCountIn H<Nat.choose (14+1) 2 := by
      rw [show Nat.choose (14+1) 2=105 by decide]
      omega
    have touches := touchedCap 14 (boundContact 14 small) fewBad
    change lost+G.edgeCount≤11*m^2+2*m+7
    omega
  have lengths := move.length_eq
  simp only [List.length_append,Nat.mul_one] at lengths rowsA
  have mult := Nat.mul_le_mul_left (3*m) double
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B.length (3*m)] at rowsB
  simp only [Nat.mul_one] at mult
  have more : 106≤(missing G).edgeCountIn W := by
    change ¬(missing G).edgeCountIn W≤105 at fewer
    omega
  change lost+G.edgeCount≤11*m^2+2*m+7
  omega

theorem first_ceiling {m : Nat} (fixed : m=28)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (outsideLower : 2*m+1≤(exterior S.sides).length)
    (whole : (colourGraph colour sym c).edgeCount≤cap m ((exterior S.sides).length-2*m)) :
    (colourGraph colour sym c).edgeCount≤11*m^2+2*m+7 := by
  let p := (exterior S.sides).length
  by_cases short : p=2*m+1
  · exact (Nat.le_add_left _ _).trans (near_bound fixed colour sym c absence S sideCap short)
  have outsideUpper : 4*p≤9*m+3 := S.smallRest
  have enough : 2≤p-2*m := by omega
  have fits : p-2*m≤m := by omega
  have bound := (c75LongRemainderFact% Erdos556External.ShortRemainderDensityTransfer.longer_cap)
    (by omega : 2≤m) enough fits
  exact (whole.trans bound).trans (by omega)

#print axioms first_ceiling

end Erdos556External.Odd57DominantCeiling
