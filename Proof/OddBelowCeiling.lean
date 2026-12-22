module
import all OddBelowCases
namespace Erdos556External.OddBelow
open OddLower (long_same lit)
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


theorem lower_ceiling (eq : m=17) (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (S : Stop (m:=m) c b) : (colourGraph c sym b).edgeCount≤3121 := by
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
  change 3121<G.edgeCount at more
  by_cases distant : 38≤W.length
  · have get : G.edgeCount≤limit m (W.length-2*m) :=
      (Nat.le_add_left _ _).trans (precise enough small sym free S)
    have cap : limit m (W.length-2*m)≤3121 := by
      rcases (show W.length-2*m=4 ∨ W.length-2*m=5 by omega) with e|e <;> rw [e,eq] <;> decide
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

  have n35 : W.length≠35 := by
    intro n
    have deficit : 198≤(missing G).edgeCountIn W.toFinset.toList :=
      first eq sym (L false) (R false)
        (by unfold C;rw [sizeS];omega)
        (by unfold C;rw [sizeS];change 3*m≤(sides true).length;omega) (by omega) (by omega)
    rw [(missing G).edgeCountIn_perm perm] at deficit
    rw [n,show Nat.choose 35 2=595 by decide] at outsideCount
    rw [show (sides false).length+(sides true).length=102 by omega,
      show 102^2/4=2601 by decide] at paid
    omega
  have len : W.length=36 ∨ W.length=37 := by omega
  obtain ⟨i,h1,h2⟩ : ∃ i,(sides (!i)).length≤(sides i).length ∧
      (sides i).length+(sides (!i)).length+W.length=137 := by
    by_cases bigger : (sides true).length≤(sides false).length
    · exact ⟨false,bigger,vertexCount.trans (by omega)⟩
    exact ⟨true,by change (sides false).length≤(sides true).length;omega,by
      change (sides true).length+(sides false).length+W.length=137;omega⟩
  have rims (j : Bool) : Returns c b W.toFinset (C j) := by
    intro u hu z hz w hw v hv uz uw uv zw zv wv t ht a ha ut va e f g
    have out (x : V m) (h : x∈W.toFinset) := outside x (List.mem_toFinset.mp h)
    exact long_same enough sides c sym b S.paths retained free j u z w v (out _ hu) (out _ hz)
      (out _ hw) (out _ hv) uz uw uv zw zv wv t (List.mem_toFinset.mp ht) a (List.mem_toFinset.mp ha)
      ut va e f g

  have multi (short : A.toFinset.card<W.toFinset.card) :
      ∃ u∈W.toFinset,u∉A.toFinset ∧
        (Double c b (C i) u ∨ Double c b (C (!i)) u) := by
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil B (by
      intro z
      have : B.length=0 := by simp [z]
      omega)
    have inW : u∈W.toFinset := List.mem_toFinset.mpr (multiple_subset _ _ _ _ hu)
    have rare : u∉A.toFinset := by
      have unique : (A++B).Nodup := move.nodup_iff.mpr ndW
      exact fun h=>(List.nodup_append.mp unique).2.2 u (List.mem_toFinset.mp h) u hu rfl
    refine ⟨_,inW,rare,?_⟩
    by_cases seen : hits c b (C (!i)) u
    · right
      apply multiple_hits _ _ _ hu (!i)
      rw [Bool.not_not]
      exact (L i).only _ inW seen
    exact .inl (multiple_hits _ _ _ hu i seen)
  have cap37 : W.length=37→G.edgeCount≤2550+(H i).card+G.edgeCountIn W := by
    intro n
    have f := charge i
    have middle : G.edgeCountIn (pool sides)+(B.map (G.degreeIn (pool sides))).sum≤2550 := by
      rw [show 3*m=51 by omega] at rowsB
      by_cases left : (sides false).length=51
      · rw [left,show (sides true).length=49 by omega] at core
        omega
      by_cases right : (sides true).length=51
      · rw [right,show (sides false).length=49 by omega] at core
        omega
      have one : (sides false).length=50 := by omega
      have two : (sides true).length=50 := by omega
      rw [one,two] at core
      have count : ∀ x∈B,G.degreeIn (pool sides) x≤50 := by
        intro x hx
        have inW := multiple_subset sides W c b hx
        apply CutEdgeBudget.one_side_degree G (sides false) (sides true) 50 one.le two.le x
        intro a ha d hd xa xd
        exact BipartiteLayerCleaning.no_opposite_touches (m:=m) (by omega) sides apart c sym b
          S.paths (by omega) (Nat.le_refl _) free x (outside x inW) false a ha d hd xa.2 xd.2
      have reduced := CutEdgeBudget.row_sum_le B (G.degreeIn (pool sides)) 50 count
      omega
    omega
  have top := sideCap i
  change (sides i).length≤3*m at top
  refine run eq sym (L i) (R i) (rims i) (rims (!i)) (by omega) ?_ (by unfold C;rw [sizeS];omega) (by omega) multi ?_
  · unfold C
    rw [sizeS,sizeS]
    omega
  change ((W.toFinset.card=36→A.toFinset.card=36→(missing G).edgeCountIn W.toFinset.toList≤58+(H i).card) ∧
    (W.toFinset.card=36→A.toFinset.card=35→(missing G).edgeCountIn W.toFinset.toList≤109+(H i).card) ∧
    (W.toFinset.card=37→A.toFinset.card=37→(missing G).edgeCountIn W.toFinset.toList≤44+(H i).card) ∧
    (W.toFinset.card=37→A.toFinset.card=36→(missing G).edgeCountIn W.toFinset.toList≤94+(H i).card))
  rw [(missing G).edgeCountIn_perm perm,exactW,sizeA]
  have f := charge i
  rw [show 3*m=51 by omega] at paid
  rcases len with n|n
  · rw [n,show Nat.choose 36 2=630 by decide] at outsideCount
    rw [show (sides false).length+(sides true).length=101 by omega,
        show 101^2/4=2550 by decide] at paid
    omega
  have mid := cap37 n
  rw [n,show Nat.choose 37 2=666 by decide] at outsideCount
  rw [show (sides false).length+(sides true).length=100 by omega,
      show 100^2/4=2500 by decide] at paid
  omega

#print axioms lower_ceiling
end Erdos556External.OddBelow
