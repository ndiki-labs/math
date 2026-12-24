module
public meta import Lean.PrivateName
import all Erdos556External.LowDeficitAttachments
import all Erdos556External.ShortRemainderDensityTransfer
import all Erdos556External.TwoClassCounting

/-! Christian Hissibini, private. The first colour gains the
short-remainder estimate through low-deficit attached vertices.
The counting is independent of the subsequent choice of ramp. -/
namespace Erdos556External.LowDeficitFirstColour

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget OddFixedActualLayerStop188
open EdgeDeficitBudget LowDeficitRemainder OddCutBudgetArithmetic188
set_option autoImplicit false

macro "lowDeficitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderFirstColour name.getId))

macro "longRemainderFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderDensityTransfer name.getId))

set_option maxHeartbeats 0 in
theorem near_bound {m : Nat} (large : 87≤m) (upper : m≤111) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (size : (exterior S.sides).length=2*m+1) :
    (colourGraph colour sym c).edgeCount≤11*m^2+2*m+39 := by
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
  have ledger : G.edgeCount=
      G.edgeCountIn (pool sides)+G.edgeCountIn W+
      (A.map (G.degreeIn (pool sides))).sum+(B.map (G.degreeIn (pool sides))).sum := by
    have aligned : G.edgeCountIn (pool sides++(A++B))=G.edgeCount := totalEdges
    rw [←aligned]
    omega
  have sizeAB : A.length+B.length=2*m+1 := by
    have lengths : A.length+B.length=W.length := by
      simpa only [A,B,List.length_append] using move.length_eq
    omega
  have rowsB' : (B.map (G.degreeIn (pool sides))).sum≤(3*m+1)*B.length := by
    simpa only [Nat.mul_comm B.length] using rowsB
  have capInside := CutEdgeBudget.cut_edges_le G (sides false) (sides true)
    (fun x hx y hy e => S.independent false x hx y hy e.1 e.2)
    (fun x hx y hy e => S.independent true x hx y hy e.1 e.2)
  change G.edgeCountIn (pool sides)≤_ at capInside
  have coreCap : G.edgeCountIn (pool sides)≤9*m^2 := capInside.trans p
  have outsideCount := edges_partition G W ndW
  let deficit := (missing G).edgeCountIn W
  have total := InitialHereditaryCore.choose_twice W.length
  rw [size,show 2*m+1-1=2*m by omega,show (2*m+1)*(2*m)=4*m^2+2*m by ring] at total
  have halfEdges : Nat.choose W.length 2=2*m^2+m := by rw [size];omega
  rw [halfEdges] at outsideCount
  by_cases fewer : deficit≤4*m-24
  · obtain ⟨z,zIn,minimum,fewBad⟩ := remove_one G W ndW size (by omega) fewer
    let H := W.erase z
    let good := H.filter (fun w=>decide (¬bad G m H w))
    let contacted := good.filter (fun w=>decide (touched w))
    have hSize : H.length=2*m := by
      dsimp only [H]
      rw [List.length_erase_of_mem zIn,size]
      omega
    have removed : H.length≤good.length+7 := by
      have split := List.length_eq_countP_add_countP (fun w=>decide (¬bad G m H w)) (l := H)
      simp only [List.countP_eq_length_filter] at split
      have opposite : (fun w=>decide (¬decide (¬bad G m H w)=true))=
          (fun w=>decide (bad G m H w)) := by
        funext w
        by_cases hasDefect : bad G m H w <;> simp [hasDefect]
      rw [opposite] at split
      change (H.filter (fun w=>decide (bad G m H w))).length≤7 at fewBad
      change H.length=good.length+_ at split
      omega
    have data := LowDeficitAttachments.physical_good colour sym c H (ndW.erase z) hSize
      (by omega) minimum fewBad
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
        (of_decide_eq_true xAttached) (of_decide_eq_true yAttached) edge.2
    have commonSub : contacted.Sublist H := List.filter_sublist.trans List.filter_sublist
    have keptSub : contacted.Sublist W := commonSub.trans List.erase_sublist
    have independentCap := edges_partition G contacted (ndW.sublist keptSub)
    rw [CutEdgeBudget.independent_edges_zero G contacted independent,Nat.zero_add] at independentCap
    have budget := sublist_edges (missing G) keptSub
    rw [independentCap] at budget
    have next : contacted.length≤29 := by
      by_contra! more
      have atLeast := Nat.mul_le_mul (show 30≤contacted.length by omega)
        (show 29≤contacted.length-1 by omega)
      have twice := InitialHereditaryCore.choose_twice contacted.length
      change (missing G).edgeCountIn W≤4*m-24 at fewer
      omega
    have loss : W.length≤good.length+8 := by omega
    have kept : good.Nodup := (ndW.erase z).filter _
    have touches := TwoClassCounting.restriction_loss W good (fun w=>decide (touched w)) 8
      ndW kept (fun _ member=>List.erase_subset (List.mem_filter.mp member).1) loss
    have subset : (A.filter (fun w=>decide (touched w))).length≤
        (W.filter (fun w=>decide (touched w))).length :=
      (List.Nodup.length_le_of_subset (ndA.filter _)) (fun w member=>
        List.mem_filter.mpr ⟨subA (List.mem_filter.mp member).1,(List.mem_filter.mp member).2⟩)
    change _≤contacted.length+8 at touches
    have countedA := (lowDeficitFact% Erdos556External.ShortRemainderFirstColour.selected_row_bound)
      A (G.degreeIn (pool sides)) touched countA countZero
    have paidB : (B.map (G.degreeIn (pool sides))).sum≤3*m+1 :=
      rowsB'.trans (by simpa using Nat.mul_le_mul_left (3*m+1) double)
    have exterior := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) W ndW (by omega) (by omega)
      colour sym c absence
    rw [size,show 2*m+1-2*m+1=2 by omega,show Nat.choose 2 2=1 by decide] at exterior
    have ext : G.edgeCountIn W≤Nat.choose (2*m) 2+1 := exterior
    have two := InitialHereditaryCore.choose_twice (2*m)
    have tr : (2*m)*(2*m-1)+2*m=4*m^2 := by
      have predecessor : 2*m-1+1=2*m := by omega
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor];ring
    change G.edgeCount≤11*m^2+2*m+39
    omega
  have paidB : (B.map (G.degreeIn (pool sides))).sum≤3*m+B.length := by
    have scaled := Nat.mul_le_mul_left (3*m) double
    rw [Nat.mul_one] at scaled
    rw [Nat.add_mul,Nat.one_mul] at rowsB'
    omega
  have paidA : (A.map (G.degreeIn (pool sides))).sum≤A.length := by simpa using rowsA
  have more : 4*m-23≤(missing G).edgeCountIn W := by
    change ¬(missing G).edgeCountIn W≤4*m-24 at fewer
    omega
  change G.edgeCount≤11*m^2+2*m+39
  omega

theorem first_ceiling {m : Nat} (large : 87≤m) (upper : m≤111)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (outsideLower : 2*m+1≤(exterior S.sides).length)
    (whole : (colourGraph colour sym c).edgeCount≤cap m ((exterior S.sides).length-2*m)) :
    (colourGraph colour sym c).edgeCount≤11*m^2+2*m+39 := by
  let p := (exterior S.sides).length
  by_cases short : p=2*m+1
  · exact near_bound large upper colour sym c absence S sideCap short
  have outsideUpper : 4*p≤9*m+3 := S.smallRest
  have enough : 2≤p-2*m := by omega
  have fits : p-2*m≤m := by omega
  have bound := (longRemainderFact% Erdos556External.ShortRemainderDensityTransfer.longer_cap)
    (by omega : 2≤m) enough fits
  exact (whole.trans bound).trans (by omega)

def secondFloor (m : Nat) : Nat := (21*m^2+2*m-38)/2

theorem from_largest_and_middle {m first middle last : Nat}
    (partition : first+middle+last=total m) (middleLarger : last≤middle)
    (ceiling : first≤11*m^2+2*m+39) : secondFloor m≤middle := by
  unfold total at partition
  unfold secondFloor
  omega

#print axioms near_bound
#print axioms first_ceiling
#print axioms from_largest_and_middle

end Erdos556External.LowDeficitFirstColour
