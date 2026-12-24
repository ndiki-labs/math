module
public meta import Lean.PrivateName
import all Erdos556External.LowDeficitFirstColour
import all Erdos556External.ShortRemainderDense
import all Erdos556External.SelectedDegreeBudget

/-! Christian Hissibini, private. Count the exceptional vertices in
the actual remainder. The chosen subgraph loses a single vertex.
Its Hamilton orders may use all retained vertices. A two-edge route
between good ends uses a common neighbour in the original subgraph. -/
namespace Erdos556External.OddFlexibleFirstCeiling

open RamseyC9 SimpleGraph EdgeDeficitBudget ShortRemainderDense LowDeficitRemainder
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem selected_weight {V : Type} (xs : List V) (f : V→Nat) (k : Nat) :
    k*(xs.filter (fun v=>decide (k≤f v))).length≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases takes : k≤f x
    · simp only [List.filter_cons,decide_eq_true takes,ite_true,List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · simp only [List.filter_cons,decide_eq_false_iff_not.mpr takes,Bool.false_eq_true,ite_false,
        List.map_cons,List.sum_cons]
      omega

private theorem remove_one {N m : Nat} (G : Graph N) (xs : List (Fin N))
    (once : xs.Nodup) (length : xs.length=2*m+1) (large : 37≤m)
    (few : (missing G).edgeCountIn xs≤4*m-23) :
    ∃ z∈xs,let ys := xs.erase z
      (∀ x∈ys,11≤G.degreeIn ys x) ∧
      (ys.filter (fun v=>decide (bad G m ys v))).length≤7 ∧
      ((missing G).edgeCountIn xs≤2*m+11 → (ys.filter (fun v=>decide (bad G m ys v))).length≤3) := by
  classical
  let D := missing G
  let defects := xs.toFinset.image (D.degreeIn xs)
  obtain ⟨sample,inList⟩ := List.exists_mem_of_ne_nil xs (by
    intro empty
    simp [empty] at length)
  have hasDefect : defects.Nonempty :=
    ⟨D.degreeIn xs sample,Finset.mem_image.mpr ⟨sample,List.mem_toFinset.mpr inList,rfl⟩⟩
  obtain ⟨z,zIn,zAt⟩ := Finset.mem_image.mp (defects.max'_mem hasDefect)
  have member : z∈xs := List.mem_toFinset.mp zIn
  let ys := xs.erase z
  refine ⟨z,member,?_⟩
  change (∀ x∈ys,11≤G.degreeIn ys x) ∧ (ys.filter (fun v=>decide (bad G m ys v))).length≤7 ∧
    (D.edgeCountIn xs≤2*m+11 → (ys.filter (fun v=>decide (bad G m ys v))).length≤3)
  constructor
  · intro x hx
    have xData : x≠z ∧ x∈xs := (once.mem_erase_iff).mp hx
    have weakness : D.degreeIn xs x≤D.degreeIn xs z := by
      rw [zAt]
      exact defects.le_max' _ (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr xData.2,rfl⟩)
    have both := SelectedDegreeBudget.list_rows D xs [x,z] once (by simp [xData.1]) (by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact xData.2
      exact member)
    change D.degreeIn xs x+D.degreeIn xs z≤D.edgeCountIn xs+1 at both
    have total := degrees_partition G ys x
    have cardinal : ys.length=2*m := by
      dsimp only [ys]
      rw [List.length_erase_of_mem member,length]
      omega
    rw [DominantColourDensity.distinct_other_count ys (once.erase z) x hx,cardinal] at total
    have erased : D.degreeIn ys x≤D.degreeIn xs x :=
      (List.erase_sublist (a := z) (l := xs)).countP_le
    change D.edgeCountIn xs≤4*m-23 at few
    change G.degreeIn ys x+D.degreeIn ys x=2*m-1 at total
    have raw := (List.perm_cons_erase member).countP_eq (fun y=>decide (D.Adj x y))
    change D.degreeIn xs x=(z::ys).countP _ at raw
    by_cases defect : D.Adj x z
    · simp only [List.countP_cons,decide_eq_true defect,ite_true] at raw
      change D.degreeIn xs x=D.degreeIn ys x+1 at raw
      omega
    simp only [List.countP_cons,decide_eq_false_iff_not.mpr defect] at raw
    change D.degreeIn xs x=D.degreeIn ys x at raw
    have limit : D.degreeIn xs x+D.degreeIn xs z≤D.edgeCountIn xs := by
      have first := D.edgeCountIn_erase member
      have second := D.edgeCountIn_erase hx
      change D.edgeCountIn xs=D.edgeCountIn ys+D.degreeIn xs z at first
      omega
    omega
  have weighted := selected_weight ys (D.degreeIn ys) (m-1)
  have total := D.degree_sum ys
  have missingCap := sublist_edges D (List.erase_sublist (a := z) (l := xs))
  change D.edgeCountIn ys≤D.edgeCountIn xs at missingCap
  change D.edgeCountIn xs≤4*m-23 at few
  constructor
  · by_contra! tooMany
    change 7<(ys.filter (fun v=>decide (m-1≤D.degreeIn ys v))).length at tooMany
    have atLeast := Nat.mul_le_mul_left (m-1) (show 8≤_ from tooMany)
    omega
  intro low
  by_contra! tooMany
  let B := ys.filter (fun v=>decide (bad G m ys v))
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B (by intro empty;change 3<B.length at tooMany;simp only [empty,List.length_nil] at tooMany;omega)
  have hxData := List.mem_filter.mp hx
  have defect : m-1≤D.degreeIn ys x := of_decide_eq_true hxData.2
  have erased : D.degreeIn ys x≤D.degreeIn xs x :=
    (List.erase_sublist (a := z) (l := xs)).countP_le
  have maximal : D.degreeIn xs x≤D.degreeIn xs z := by
    rw [zAt]
    exact defects.le_max' _ (Finset.mem_image.mpr
      ⟨x,List.mem_toFinset.mpr (List.erase_subset hxData.1),rfl⟩)
  have loss := D.edgeCountIn_erase member
  change D.edgeCountIn xs=D.edgeCountIn ys+D.degreeIn xs z at loss
  change 3<B.length at tooMany
  change (m-1)*B.length≤_ at weighted
  have atLeast := Nat.mul_le_mul_left (m-1) (show 4≤B.length by omega)
  omega

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget OddFixedActualLayerStop188
open EdgeDeficitBudget LowDeficitRemainder OddCutBudgetArithmetic188
set_option autoImplicit false

macro "lowerHeadDeficitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderFirstColour name.getId))

macro "lowerHeadLongRemainderFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderDensityTransfer name.getId))

theorem near_bound {m : Nat} (large : 37≤m) (upper : m≤64) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (size : (exterior S.sides).length=2*m+1) :
    (colourGraph colour sym c).edgeCount≤11*m^2+2*m+23 := by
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
  by_cases fewer : deficit≤4*m-23
  · obtain ⟨z,zIn,minimum,fewBad,fewerBad⟩ := remove_one G W ndW size (by omega) fewer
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

        (show touched x from of_decide_eq_true xAttached)
        (show touched y from of_decide_eq_true yAttached) edge.2
    have commonSub : contacted.Sublist H := List.filter_sublist.trans List.filter_sublist
    have keptSub : contacted.Sublist W := commonSub.trans List.erase_sublist
    have independentCap := edges_partition G contacted (ndW.sublist keptSub)
    rw [CutEdgeBudget.independent_edges_zero G contacted independent,Nat.zero_add] at independentCap
    have budget := sublist_edges (missing G) keptSub
    rw [independentCap] at budget
    have kept : good.Nodup := (ndW.erase z).filter _
    have subset : (A.filter (fun w=>decide (touched w))).length≤
        (W.filter (fun w=>decide (touched w))).length :=
      (List.Nodup.length_le_of_subset (ndA.filter _)) (fun w member=>
        List.mem_filter.mpr ⟨subA (List.mem_filter.mp member).1,(List.mem_filter.mp member).2⟩)
    have countedA := (lowerHeadDeficitFact% Erdos556External.ShortRemainderFirstColour.selected_row_bound)
      A (G.degreeIn (pool sides)) touched countA countZero
    have hB := Nat.mul_le_mul_left (3*m+1) double
    rw [Nat.mul_comm B.length (3*m+1)] at rowsB
    have fg := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) W ndW (by omega) (by omega)
      colour sym c absence
    rw [size,show 2*m+1-2*m+1=2 by omega,show Nat.choose 2 2=1 by decide] at fg
    have exteriorBound : G.edgeCountIn W≤Nat.choose (2*m) 2+1 := fg
    have two := InitialHereditaryCore.choose_twice (2*m)
    have tr : (2*m)*(2*m-1)+2*m=4*m^2 := by
      have predecessor : 2*m-1+1=2*m := by omega
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor];ring
    by_cases low : deficit≤2*m+11
    · have bounded : contacted.length≤17 := by
        by_contra! more
        have atLeast := Nat.mul_le_mul (show 18≤contacted.length by omega)
          (show 17≤contacted.length-1 by omega)
        have twice := InitialHereditaryCore.choose_twice contacted.length
        change (missing G).edgeCountIn W≤2*m+11 at low
        omega
      have exceptional := fewerBad low
      change (H.filter (fun w=>decide (bad G m H w))).length≤3 at exceptional
      have partition : H.length=good.length+(H.filter (fun w=>decide (bad G m H w))).length := by
        have split := List.length_eq_countP_add_countP (fun w=>decide (¬bad G m H w)) (l := H)
        simp only [List.countP_eq_length_filter] at split
        have opposite : (fun w=>decide (¬decide (¬bad G m H w)=true))=
            (fun w=>decide (bad G m H w)) := by
          funext w;by_cases hasDefect : bad G m H w <;> simp [hasDefect]
        rwa [opposite] at split
      have loss : W.length≤good.length+4 := by omega
      have touches := TwoClassCounting.restriction_loss W good (fun w=>decide (touched w)) 4
        ndW kept (fun _ member=>List.erase_subset (List.mem_filter.mp member).1) loss
      change _≤contacted.length+4 at touches
      change G.edgeCount≤11*m^2+2*m+23
      simp only [pow_two,Nat.mul_one,Nat.mul_assoc] at *
      omega
    have bounded : contacted.length≤23 := by
      by_contra! more
      have atLeast := Nat.mul_le_mul (show 24≤contacted.length by omega)
        (show 23≤contacted.length-1 by omega)
      have twice := InitialHereditaryCore.choose_twice contacted.length
      change (missing G).edgeCountIn W≤4*m-23 at fewer
      omega
    have loss : W.length≤good.length+8 := by omega
    have touches := TwoClassCounting.restriction_loss W good (fun w=>decide (touched w)) 8
      ndW kept (fun _ member=>List.erase_subset (List.mem_filter.mp member).1) loss
    change _≤contacted.length+8 at touches
    change ¬(missing G).edgeCountIn W≤2*m+11 at low
    change G.edgeCount≤11*m^2+2*m+23
    simp only [pow_two,Nat.mul_one,Nat.mul_assoc] at *
    omega
  have lengths := move.length_eq
  simp only [List.length_append,Nat.mul_one] at lengths rowsA
  have mult := Nat.mul_le_mul_left (3*m) double
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B.length (3*m)] at rowsB
  simp only [Nat.mul_one] at mult
  have more : 4*m-22≤(missing G).edgeCountIn W := by
    change ¬(missing G).edgeCountIn W≤4*m-23 at fewer
    omega
  change G.edgeCount≤11*m^2+2*m+23
  simp only [pow_two,Nat.mul_assoc] at *
  omega

theorem first_ceiling {m : Nat} (large : 37≤m) (upper : m≤64)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (outsideLower : 2*m+1≤(exterior S.sides).length)
    (whole : (colourGraph colour sym c).edgeCount≤cap m ((exterior S.sides).length-2*m)) :
    (colourGraph colour sym c).edgeCount≤11*m^2+2*m+23 := by
  let p := (exterior S.sides).length
  by_cases short : p=2*m+1
  · exact near_bound large upper colour sym c absence S sideCap short
  have outsideUpper : 4*p≤9*m+3 := S.smallRest
  have enough : 2≤p-2*m := by omega
  have fits : p-2*m≤m := by omega
  have bound := (lowerHeadLongRemainderFact% Erdos556External.ShortRemainderDensityTransfer.longer_cap)
    (by omega : 2≤m) enough fits
  exact (whole.trans bound).trans (by omega)

#print axioms first_ceiling

end Erdos556External.OddFlexibleFirstCeiling
