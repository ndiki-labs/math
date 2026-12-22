module
import all OddLowerRich
import all OddLowerSingle
namespace Erdos556External.OddLower
open OddSmallSelection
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


private theorem both (eq : m=18) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    {A B W Z : Finset (V m)} (L : Layout c b A B W Z) (R : Layout c b B A W Z)
    (lo : 38≤W.card) (hi : W.card≤39)
    (large : 661≤(lit c b A B Z).card+(colourGraph c sym b).edgeCountIn W.toList) : False := by
  let G := colourGraph c sym b
  let S := lit c b A B Z
  let M := missing G
  change 661≤S.card+G.edgeCountIn W.toList at large
  have maxS : S.card≤39 :=
    (Finset.card_le_card ((show S⊆Z from Finset.filter_subset _ _).trans L.sub)).trans hi
  have total := edges_partition G W.toList W.nodup_toList
  rw [Finset.length_toList] at total
  have totalCap : Nat.choose W.card 2≤741 := by
    rcases (show W.card=38 ∨ W.card=39 by omega) with e|e <;> rw [e] <;> decide
  have bound (xs : List (V m)) (nd : xs.Nodup) (n : 38≤xs.length) (t : xs.length≤40) :
      G.edgeCountIn xs≤Nat.choose (2*m) 2+Nat.choose (xs.length-2*m+1) 2 :=
    ExteriorStrictQuarter.source_exterior_bound (m:=m) (by omega) xs nd (by omega) (by omega) c sym b free
  have check : Nat.choose (2*m) 2=630 := by rw [eq];decide
  have n := bound W.toList W.nodup_toList (by rw [Finset.length_toList];omega)
    (by rw [Finset.length_toList];omega)
  rw [check,Finset.length_toList] at n
  have r : Nat.choose (W.card-2*m+1) 2≤6 := by
    rcases (show W.card-2*m+1=3 ∨ W.card-2*m+1=4 by omega) with e|e <;> rw [e] <;> decide
  refine bright sym L R lo (by change (missing G).edgeCountIn W.toList≤119;omega) ?_
    (by change 25≤S.card;omega)
  intro x hx
  have outside : x∉W := fun h=>L.outside _ h hx
  have nd : (x::W.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using outside,W.nodup_toList⟩
  have f := bound (x::W.toList) nd (by simp;omega) (by simp;omega)
  rw [check,List.length_cons,Finset.length_toList] at f
  have t : Nat.choose (W.card+1-2*m+1) 2≤10 := by
    rcases (show W.card+1-2*m+1=4 ∨ W.card+1-2*m+1=5 by omega) with e|e <;> rw [e] <;> decide
  simp only [Graph.edgeCountIn] at f
  change G.degreeIn W.toList x+21≤S.card
  omega

theorem lower_ceiling (eq : m=18) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b) : (colourGraph c sym b).edgeCount≤3523 := by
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

  by_contra! more
  change 3523<G.edgeCount at more
  by_cases distant : 40≤W.length
  · have get : G.edgeCount≤limit m (W.length-2*m) :=
      (Nat.le_add_left _ _).trans (precise enough small sym free S)
    have cap : limit m (W.length-2*m)≤3523 := by
      rcases (show W.length-2*m=4 ∨ W.length-2*m=5 by omega) with e|e <;> rw [e,eq] <;> decide
    omega
  by_cases smallW : W.length=37
  · rw [show (sides false).length+(sides true).length=108 by omega,
      show 108^2/4=2916 by decide] at paid
    rw [smallW,show Nat.choose 37 2=666 by decide] at outsideCount
    have defect : W.toFinset.card-2+(Nat.choose (m-6) 2+Nat.choose (m-6) 2)≤
        (missing G).edgeCountIn W := by
      refine narrow (layout enough sym free S false) (layout enough sym free S true)
        ?_ ?_ ?_ W rfl sym
      · exact (show 3*m≤(sides false).toFinset.card by rw [sizeS];omega)
      · exact (show 3*m≤(sides true).toFinset.card by rw [sizeS];omega)
      exact (show 2*m≤A.toFinset.card by omega)
    rw [show Nat.choose (m-6) 2=66 by rw [eq];decide] at defect
    omega
  have perm : W.toFinset.toList.Perm W := by
    apply (List.perm_ext_iff_of_nodup _ ndW).mpr
    · simp
    exact W.toFinset.nodup_toList
  let C := fun i=> (sides i).toFinset
  let H := fun i=>lit c b (C i) (C (!i)) A.toFinset
  have charge (i : Bool) : (A.map (G.degreeIn (pool sides))).sum≤(H i).card := by
    let test := fun w=>hits c b (C i) w ∨ hits c b (C (!i)) w
    have same : H i=@Finset.filter _ test (fun w=>Classical.propDecidable (test w)) A.toFinset := by ext; simp [H,lit,test]
    rw [same]
    refine sumVisible A _ test ndA countA ?_
    intro w hw off
    apply countZero w hw
    rintro ⟨j,a,ha,e⟩
    by_cases same : j=i
    · subst j;exact off (.inl ⟨a,List.mem_toFinset.mpr ha,e⟩)
    have jnot : j=(!i) := by cases i <;> cases j <;> first | rfl | exact (same rfl).elim
    rw [jnot] at ha
    exact off (.inr ⟨a,List.mem_toFinset.mpr ha,e⟩)
  have L (i : Bool) : Layout c b (C i) (C (!i)) W.toFinset A.toFinset := layout enough sym free S i
  have R (i : Bool) : Layout c b (C (!i)) (C i) W.toFinset A.toFinset := by
    simpa only [Bool.not_not] using L (!i)
  rw [show 3*m=54 by omega] at paid
  by_cases bigger : W.length=39
  · rw [show (sides false).length+(sides true).length=106 by omega,
      show 106^2/4=2809 by decide] at paid
    refine both eq sym free (L false) (R false) (by omega) (by omega) ?_
    change 661≤(H false).card+G.edgeCountIn W.toFinset.toList
    rw [G.edgeCountIn_perm perm]
    have f := charge false
    omega
  have len : W.length=38 := by omega
  rw [show (sides false).length+(sides true).length=107 by omega,
      show 107^2/4=2862 by decide] at paid
  rw [len,show Nat.choose 38 2=703 by decide] at outsideCount
  by_cases empty : B.length=0
  · refine both eq sym free (L false) (R false) (by omega) (by omega) ?_
    change 661≤(H false).card+G.edgeCountIn W.toFinset.toList
    rw [G.edgeCountIn_perm perm]
    have f := charge false
    omega
  obtain ⟨i,h1,h2⟩ : ∃ i,3*m≤(sides i).toFinset.card ∧ 3*m-1≤(sides (!i)).toFinset.card := by
    by_cases big : (sides false).length=3*m
    · exact ⟨false,by rw [sizeS];omega,by rw [sizeS];change 3*m-1≤(sides true).length;omega⟩
    exact ⟨true,by rw [sizeS];omega,by rw [sizeS];change 3*m-1≤(sides false).length;omega⟩
  have budget : (missing G).edgeCountIn W.toFinset.toList≤95+(H i).card := by
    have f := charge i
    rw [(missing G).edgeCountIn_perm perm]
    omega
  by_cases witness : ∃ v∈W.toFinset,hits c b (C (!i)) v
  · obtain ⟨v,hv,hit⟩ := witness
    exact rich eq sym (L i) h1 h2 (by omega) (by omega) _ hv hit budget
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil B (show B≠[] by intro h;simp [h] at empty)
  have inW : u∈W.toFinset := List.mem_toFinset.mpr (multiple_subset _ _ _ _ hu)
  have rare : u∉A.toFinset := by
    have unique : (A++B).Nodup := move.nodup_iff.mpr ndW
    exact fun h=>(List.nodup_append.mp unique).2.2 u (List.mem_toFinset.mp h) u hu rfl
  have none : ∀ v∈W.toFinset,¬hits c b (C (!i)) v := fun v h k=>witness ⟨v,h,k⟩
  refine alone eq sym (L i) (R i) h1 h2 (by omega) (by omega) none _ inW rare
    (multiple_hits _ _ _ hu i (none _ inW)) ?_ budget
  intro z hz w hw v hv uz uw uv zw zv wv t ht a ha ut va e f g
  have out (x : V m) (h : x∈W.toFinset) := outside x (List.mem_toFinset.mp h)
  exact long_same enough sides c sym b S.paths retained free i u z w v (out _ inW) (out _ hz)
    (out _ hw) (out _ hv) uz uw uv zw zv wv t (List.mem_toFinset.mp ht) a (List.mem_toFinset.mp ha)
    ut va e f g

#print axioms lower_ceiling
end Erdos556External.OddLower
