module
import all Erdos556External.ShortRemainderAttachments
import all Erdos556External.OddFixedActualLayerStop188
import all Erdos556External.BalancedCutProduct

/-! Christian Hissibini, private. The actual first-colour count at a
remainder of order 2m+1. The lower-defect regime uses the independent
attached vertices on the Ore remainder. -/
namespace Erdos556External.ShortRemainderFirstColour

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget OddFixedActualLayerStop188
open EdgeDeficitBudget
set_option autoImplicit false

private def attached {N : Nat} (colour : Erdos556.EdgeColouring N) (c : Fin 3)
    (sides : Bool → List (Fin N)) (x : Fin N) : Prop :=
  ∃ i a,a∈sides i ∧ colour x a=c

private theorem selected_row_bound {V : Type} (xs : List V) (f : V→Nat)
    (p : V → Prop) [DecidablePred p]
    (cap : ∀ x∈xs,f x≤1) (zero : ∀ x∈xs,¬p x → f x=0) :
    (xs.map f).sum≤(xs.filter (fun x => decide (p x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have last := ih (fun y hy => cap y (List.mem_cons_of_mem x hy))
      (fun y hy => zero y (List.mem_cons_of_mem x hy))
    by_cases picked : p x
    · have first := cap x List.mem_cons_self
      simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true picked,ite_true,List.length_cons]
      omega
    · have first := zero x List.mem_cons_self picked
      simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_false_iff_not.mpr picked,
        Bool.false_eq_true,ite_false,first,Nat.zero_add]
      exact last

private theorem k_bound {N m : Nat} (large : 6≤m) (G : Graph N)
    (whole keep : List (Fin N)) (distinct : whole.Nodup) (subset : keep.Sublist whole)
    (independent : ∀ x∈keep,∀ y∈keep,¬G.Adj x y)
    (few : (missing G).edgeCountIn whole≤3*m-8) : keep.length≤m := by
  have partition := edges_partition G keep (distinct.sublist subset)
  rw [CutEdgeBudget.independent_edges_zero G keep independent,Nat.zero_add] at partition
  have lower := sublist_edges (missing G) subset
  have twice := InitialHereditaryCore.choose_twice keep.length
  by_contra! largeK
  have big := Nat.mul_le_mul (show m+1≤keep.length by omega) (show m≤keep.length-1 by omega)
  have gap : 2*(3*m-8)<(m+1)*m := by
    apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 8≤3*m by omega)]
    have pos : (6 : Int)≤m := by omega
    nlinarith only [pos,mul_nonneg (show 0≤(m : Int) by omega) (show 0≤(m : Int)-6 by omega)]
  omega

theorem near_bound {m : Nat} (large : 6≤m) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (size : (exterior S.sides).length=2*m+1) :
    (colourGraph colour sym c).edgeCount≤11*m^2+3*m+8 := by
  classical
  let sides := S.sides
  let W := exterior sides
  let G := colourGraph colour sym c
  let A := simpleDomain sides W colour c
  let B := multipleDomain sides W colour c
  let touched := fun x => attached colour c sides x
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
  rw [totalEdges] at splitG
  have capInside := CutEdgeBudget.cut_edges_le G (sides false) (sides true)
    (fun x hx y hy e => S.independent false x hx y hy e.1 e.2)
    (fun x hx y hy e => S.independent true x hx y hy e.1 e.2)
  change G.edgeCountIn (pool sides)≤_ at capInside
  have coreCap : G.edgeCountIn (pool sides)≤9*m^2 := capInside.trans p
  have wholeSize : A.length+B.length=W.length := by
    simpa only [A,B,List.length_append] using move.length_eq
  have outsideCount : G.edgeCountIn W+(missing G).edgeCountIn W=Nat.choose W.length 2 :=
    edges_partition G W ndW
  let deficit := (missing G).edgeCountIn W
  have total := InitialHereditaryCore.choose_twice W.length
  rw [size,show 2*m+1-1=2*m by omega,show (2*m+1)*(2*m)=4*m^2+2*m by ring] at total
  have halfEdges : Nat.choose W.length 2=2*m^2+m := by rw [size];omega
  rw [halfEdges] at outsideCount
  by_cases fewer : deficit≤3*m-8
  · obtain ⟨z,zIn,dense⟩ := ShortRemainderDense.remove_maximum_deficit G W ndW size fewer large
    let H := W.erase z
    let contacted := H.filter (fun w => decide (touched w))
    have hSize : H.length=2*m := by
      dsimp only [H]
      rw [List.length_erase_of_mem zIn,size]
      omega
    have data := ShortRemainderAttachments.physical_ore colour sym c H (ndW.erase z) hSize (by omega) dense
    have independent : ∀ x∈contacted,∀ y∈contacted,¬G.Adj x y := by
      intro x hx y hy edge
      obtain ⟨xIn,xAttached⟩ := List.mem_filter.mp hx
      obtain ⟨yIn,yAttached⟩ := List.mem_filter.mp hy
      exact ShortRemainderAttachments.independent_attached large colour sym c sides H
        (fun w member => outside w (List.erase_subset member))
        S.paths (by omega) absence data x xIn y yIn edge.1
        (show touched x from of_decide_eq_true xAttached)
        (show touched y from of_decide_eq_true yAttached) edge.2
    have stock := k_bound large G W contacted ndW
      (List.filter_sublist.trans List.erase_sublist) independent fewer
    have mon : (A.filter (fun w=>decide (touched w))).length≤
        (W.filter (fun w=>decide (touched w))).length :=
      (List.Nodup.length_le_of_subset (ndA.filter _)) (fun w hw =>
        List.mem_filter.mpr ⟨subA (List.mem_filter.mp hw).1,(List.mem_filter.mp hw).2⟩)
    have deleted := (List.perm_cons_erase zIn).countP_eq (fun w=>decide (touched w))
    simp only [List.countP_cons,List.countP_eq_length_filter] at deleted
    have touchedBound : (A.filter (fun w=>decide (touched w))).length≤m+1 := by
      rw [List.filter_cons] at deleted
      split_ifs at deleted
      · change (W.filter (fun w=>decide (touched w))).length=contacted.length+1 at deleted
        omega
      · change (W.filter (fun w=>decide (touched w))).length=contacted.length at deleted
        omega
    have countedA := selected_row_bound A (G.degreeIn (pool sides)) touched countA countZero
    have hB := Nat.mul_le_mul_left (3*m+1) double
    rw [Nat.mul_comm B.length (3*m+1)] at rowsB
    have fg := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) W ndW (by omega) (by omega)
      colour sym c absence
    rw [size,show 2*m+1-2*m+1=2 by omega] at fg
    have two := InitialHereditaryCore.choose_twice (2*m)
    have tr : (2*m)*(2*m-1)+2*m=4*m^2 := by
      have predecessor : 2*m-1+1=2*m := by omega
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor];ring
    have one : Nat.choose 2 2=1 := by decide
    rw [one] at fg
    have exteriorBound : G.edgeCountIn W≤Nat.choose (2*m) 2+1 := fg
    change G.edgeCount≤11*m^2+3*m+8
    simp only [pow_two,Nat.mul_one,Nat.mul_assoc] at *
    omega
  have lengths := move.length_eq
  simp only [List.length_append,Nat.mul_one] at lengths rowsA
  have mult := Nat.mul_le_mul_left (3*m) double
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B.length (3*m)] at rowsB
  simp only [Nat.mul_one] at mult
  have more : 3*m-7≤(missing G).edgeCountIn W := by
    change ¬(missing G).edgeCountIn W≤3*m-8 at fewer
    omega
  change G.edgeCount≤11*m^2+3*m+8
  simp only [pow_two,Nat.mul_assoc] at *
  omega

#print axioms near_bound

end Erdos556External.ShortRemainderFirstColour
