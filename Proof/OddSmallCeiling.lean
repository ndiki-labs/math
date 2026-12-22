module
import all OddSmallLayout
import all OddSmallMissingRows
import all OddSmallShore
import all OddSmallNumerics

namespace Erdos556External.OddSmallSelection
open Erdos556 RamseyC9 EdgeDeficitBudget OddFixedActualLayerStop188
open BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget
open OddCutBudgetArithmetic188 OddCutDefect188
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
variable {m : Nat} {c : (Col m)} {b : Fin 3}

private theorem sumVisible (xs : List (V m)) (f : (V m)→Nat) (p : (V m)→Prop)
    (nd : xs.Nodup) (cap : ∀ w∈xs,f w≤1) (dark : ∀ w∈xs,¬p w→f w=0) :
    (xs.map f).sum≤(xs.toFinset.filter p).card := by
  classical
  rw [nd.card_eq_countP]
  induction xs with
  | nil => simp
  | cons w xs ih =>
    have le := ih nd.tail (fun v h=>cap v (List.mem_cons_of_mem w h))
      (fun v h=>dark v (List.mem_cons_of_mem w h))
    have one := cap w (by simp)
    by_cases lit : p w
    · simp only [List.map_cons,List.sum_cons,List.countP_cons,lit,decide_true,↓reduceIte]
      omega
    have zero := dark w (by simp) lit
    simp only [List.map_cons,List.sum_cons,List.countP_cons,lit,decide_false,Bool.false_eq_true,
      ↓reduceIte,zero]
    omega

private theorem fewRows (enough : 12≤m) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b) (i : Bool)
    (wide : 3*m≤(S.sides i).toFinset.card) (large : 3*m-1≤(S.sides (!i)).toFinset.card)
    (none : ∀ w∈(exterior S.sides).toFinset,¬hits c b (S.sides (!i)).toFinset w)
    (u : (V m)) (hu : u∈multipleDomain S.sides (exterior S.sides) c b)
    (f : (V m)→Nat)
    (nd : (simpleDomain S.sides (exterior S.sides) c b).Nodup)
    (cap : ∀ w∈simpleDomain S.sides (exterior S.sides) c b,f w≤1)
    (dark : ∀ w∈simpleDomain S.sides (exterior S.sides) c b,
      (¬∃ j a,a∈S.sides j ∧ c w a=b)→f w=0) :
    ((simpleDomain S.sides (exterior S.sides) c b).map f).sum≤m+5 := by
  let A := simpleDomain S.sides (exterior S.sides) c b
  let B := multipleDomain S.sides (exterior S.sides) c b
  let W := exterior S.sides
  have inW : u∈W.toFinset := List.mem_toFinset.mpr (multiple_subset _ _ _ _ hu)
  have no := none _ inW
  have rare : u∉A.toFinset := by
    have d : W.Nodup := (List.nodup_finRange _).filter _
    have both : (A++B).Nodup := (actual_partition S.sides W c b).nodup_iff.mpr d
    exact fun h=> (List.nodup_append.mp both).2.2 u (List.mem_toFinset.mp h) u hu rfl
  have R := layout enough sym free S (!i)
  rw [Bool.not_not] at R
  have small := two R large (by omega) u inW rare (multiple_hits _ _ _ hu i no)
  apply Nat.le_trans _ small
  refine sumVisible A f _ nd cap ?_
  intro w hw off
  have exteriorW := R.sub (List.mem_toFinset.mpr hw)
  apply dark w hw
  rintro ⟨j,a,ha,e⟩
  by_cases same : j=i
  · subst j;exact off ⟨a,List.mem_toFinset.mpr ha,e⟩
  have eq : j=(!i) := by cases i <;> cases j <;> first | rfl | exact (same rfl).elim
  rw [eq] at ha
  exact none w exteriorW ⟨a,List.mem_toFinset.mpr ha,e⟩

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

theorem precise (enough : 12≤m) (small : m≤19) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b)
    : ((fromLists (S.sides false) (S.sides true) S.distinct).missing c b).card+
      (colourGraph c sym b).edgeCount≤limit m ((exterior S.sides).length-2*m) := by
  classical
  have sideCap := shore enough c sym b free S
  obtain ⟨one,touch,noTouch,far⟩ := checks enough small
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
  have countZero : ∀ x∈A,(¬∃ i a,a∈sides i ∧ c x a=b)→G.degreeIn (pool sides) x=0 := by
    intro x _ no
    apply CutEdgeBudget.degree_zero G (pool sides) x
    intro y hy edge
    rcases List.mem_append.mp hy with left|right
    · exact no ⟨false,y,left,edge.2⟩
    exact no ⟨true,y,right,edge.2⟩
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
  have double : B.length≤1 := S.few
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
  have maxCross : (A.map (G.degreeIn (pool sides))).sum+B.length*(3*m)≤W.length+3*m-1 := by
    by_cases none : B.length=0
    · rw [none,Nat.zero_mul];omega
    rw [show B.length=1 by omega,Nat.one_mul]
    omega
  have exactW : W.toFinset.card=W.length := List.toFinset_card_of_nodup ndW
  change lost+G.edgeCount≤limit m (W.length-2*m)
  by_cases smallW : W.length=2*m+1
  · rw [limit,ite_eq_left (by omega : W.length-2*m≤2)]
    rw [show (sides false).length+(sides true).length=6*m by omega] at paid
    rw [smallW] at outsideCount
    have defect : W.toFinset.card-2+(Nat.choose (m-6) 2+Nat.choose (m-6) 2)≤
        (missing G).edgeCountIn W := by
      refine narrow (layout enough sym free S false) (layout enough sym free S true)
        ?_ ?_ ?_ W rfl sym
      · exact (show 3*m≤(sides false).toFinset.card by rw [sizeS];omega)
      · exact (show 3*m≤(sides true).toFinset.card by rw [sizeS];omega)
      exact (show 2*m≤A.toFinset.card by omega)
    omega
  have rest := ExteriorStrictQuarter.source_exterior_bound (m:=m) (by omega) W ndW
    (by omega) (by omega) c sym b free
  change G.edgeCountIn W≤Nat.choose (2*m) 2+Nat.choose (W.length-2*m+1) 2 at rest
  by_cases distant : 2*m+3≤W.length
  · let a := W.length-2*m
    have long : 3≤a := by unfold a;omega
    have short : a<6 := by unfold a;omega
    have capA := distant_rows enough small long (show a≤5 by omega)
    change lost+G.edgeCount≤limit m a
    rw [show (sides false).length+(sides true).length=6*m+1-a by unfold a;omega] at paid
    change G.edgeCountIn W≤Nat.choose (2*m) 2+Nat.choose (a+1) 2 at rest
    have eq : W.length=2*m+a := by unfold a;omega
    omega
  have size40 : W.length=2*m+2 := by omega
  rw [limit,ite_eq_left (by omega : W.length-2*m≤2)]
  rw [show (sides false).length+(sides true).length=6*m-1 by omega] at paid
  rw [size40] at outsideCount
  obtain ⟨i,h1,h2⟩ : ∃ i,3*m≤(sides i).toFinset.card ∧ 3*m-1≤(sides (!i)).toFinset.card := by
    by_cases big : (sides false).length=3*m
    · exact ⟨false,by rw [sizeS];omega,by rw [sizeS];change 3*m-1≤(sides true).length;omega⟩
    exact ⟨true,by rw [sizeS];omega,by rw [sizeS];change 3*m-1≤(sides false).length;omega⟩
  by_cases witness : ∃ v∈W.toFinset,hits c b (sides (!i)).toFinset v
  · obtain ⟨v,hv,hit⟩ := witness
    have deficit : W.toFinset.card-2+Nat.choose (m-5) 2≤(missing G).edgeCountIn W :=
      offset (layout enough sym free S i) h1 h2 (show 2*m+1≤A.toFinset.card by omega) W rfl sym v hv hit
    omega
  rw [show W.length-2*m+1=3 by omega] at rest
  by_cases empty : B.length=0
  · rw [empty,Nat.zero_mul] at paid
    omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil B (show B≠[] by intro h;simp [h] at empty)
  have cheap : (A.map (G.degreeIn (pool sides))).sum≤m+5 :=
    fewRows enough sym free S i h1 h2 (fun v hv hit=>witness ⟨v,hv,hit⟩)
      u hu _ ndA countA countZero
  rw [show B.length=1 by omega,Nat.one_mul] at paid
  omega

theorem ceiling (enough : 12≤m) (small : m≤19) (sym : ∀ x y,c x y=c y x)
    (free : ¬MonochromaticCycle (2*m+1) c) (S : Stop (m:=m) c b) :
    (colourGraph c sym b).edgeCount≤top m :=
  (Nat.le_add_left _ _).trans ((precise enough small sym free S).trans (max_limit _ _))

#print axioms ceiling
#print axioms precise
end Erdos556External.OddSmallSelection
