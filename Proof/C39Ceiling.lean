module
import all C39Layout
import all C39MissingRows
import all C39SaturatedBudget

namespace Erdos556External.C39Selection
open Erdos556 RamseyC9 EdgeDeficitBudget OddFixedActualLayerStop188
open BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget
open OddCutBudgetArithmetic188
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
variable {c : Col} {b : Fin 3}

private theorem sumVisible (xs : List V) (f : V→Nat) (p : V→Prop)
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

private theorem fewRows (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle 39 c)
    (S : Stop (m:=19) c b) (i : Bool)
    (wide : 57≤(S.sides i).toFinset.card) (large : 56≤(S.sides (!i)).toFinset.card)
    (none : ∀ w∈(exterior S.sides).toFinset,¬hits c b (S.sides (!i)).toFinset w)
    (u : V) (hu : u∈multipleDomain S.sides (exterior S.sides) c b)
    (f : V→Nat)
    (nd : (simpleDomain S.sides (exterior S.sides) c b).Nodup)
    (cap : ∀ w∈simpleDomain S.sides (exterior S.sides) c b,f w≤1)
    (dark : ∀ w∈simpleDomain S.sides (exterior S.sides) c b,
      (¬∃ j a,a∈S.sides j ∧ c w a=b)→f w=0) :
    ((simpleDomain S.sides (exterior S.sides) c b).map f).sum≤24 := by
  let A := simpleDomain S.sides (exterior S.sides) c b
  let B := multipleDomain S.sides (exterior S.sides) c b
  let W := exterior S.sides
  have inW : u∈W.toFinset := List.mem_toFinset.mpr (multiple_subset _ _ _ _ hu)
  have no := none _ inW
  have rare : u∉A.toFinset := by
    have d : W.Nodup := (List.nodup_finRange _).filter _
    have both : (A++B).Nodup := (actual_partition S.sides W c b).nodup_iff.mpr d
    exact fun h=> (List.nodup_append.mp both).2.2 u (List.mem_toFinset.mp h) u hu rfl
  have R := layout sym free S (!i)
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

theorem ceiling (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle 39 c)
    (S : Stop (m:=19) c b)
    (sideCap : ∀ i,(S.sides i).length≤57)
    (outsideLower : 39≤(exterior S.sides).length)
    (whole : (colourGraph c sym b).edgeCount≤cap 19 ((exterior S.sides).length-38)) :
    (colourGraph c sym b).edgeCount≤3979 := by
  classical
  let sides := S.sides
  let W := exterior sides
  let G := colourGraph c sym b
  let A := simpleDomain sides W c b
  let B := multipleDomain sides W c b
  by_cases far : ¬W.length≤40
  · have upper : 4*W.length≤174 := S.smallRest
    have cases : W.length-38=3 ∨ W.length-38=4 ∨ W.length-38=5 := by omega
    apply whole.trans
    change cap 19 (W.length-38)≤3979
    rcases cases with e|e|e <;> rw [e] <;> decide
  have near : W.length≤40 := not_not.mp far
  change 39≤W.length at outsideLower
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
  have retained : S.lower≤34 := S.room
  obtain ⟨ndA,_,_,_,attachA⟩ := simple_domain_data (m:=19) (by decide) sides W ndW apart outside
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
  have countB : ∀ x∈B,G.degreeIn (pool sides) x≤57 := by
    intro x hx
    have inW := multiple_subset sides W c b hx
    apply CutEdgeBudget.one_side_degree G (sides false) (sides true)
      57 (sideCap false) (sideCap true) x
    intro a ha d hd xa xd
    exact BipartiteLayerCleaning.no_opposite_touches (m:=19) (by decide) sides apart c sym b
      S.paths (by omega) (Nat.le_refl _) free x (outside x inW) false a ha d hd xa.2 xd.2
  have rowsA := CutEdgeBudget.row_sum_le A (G.degreeIn (pool sides)) 1 countA
  have rowsB := CutEdgeBudget.row_sum_le B (G.degreeIn (pool sides)) 57 countB
  have double : B.length≤1 := S.few
  have vertexCount := (exterior_partition sides frame).length_eq
  change (sides false++sides true++W).length=(List.finRange 153).length at vertexCount
  simp only [List.length_append,List.length_finRange] at vertexCount
  have core := CutEdgeBudget.cut_edges_le G (sides false) (sides true)
    (fun x hx y hy e=>S.independent false x hx y hy e.1 e.2)
    (fun x hx y hy e=>S.independent true x hx y hy e.1 e.2)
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
  have paid : G.edgeCount≤((sides false).length+(sides true).length)^2/4+
      (A.map (G.degreeIn (pool sides))).sum+B.length*57+G.edgeCountIn W := by
    change G.edgeCountIn (pool sides)≤_ at core
    rw [pow_two]
    omega
  have low : (sides false).length≤57 := sideCap false
  have high : (sides true).length≤57 := sideCap true
  have sizeA : A.toFinset.card=A.length := List.toFinset_card_of_nodup ndA
  have sizeS (j : Bool) : (sides j).toFinset.card=(sides j).length := by
    apply List.toFinset_card_of_nodup
    cases j
    · exact split.1
    exact split.2.1
  change G.edgeCount≤3979
  by_cases small : W.length=39
  · rw [show (sides false).length+(sides true).length=114 by omega,
      show 114^2/4=3249 by decide] at paid
    rw [small,show Nat.choose 39 2=741 by decide] at outsideCount
    have defect : 182≤(missing G).edgeCountIn W := by
      refine thirtyNine (layout sym free S false) (layout sym free S true)
        ?_ ?_ ?_ W rfl sym
      · exact (show 57≤(sides false).toFinset.card by rw [sizeS];omega)
      · exact (show 57≤(sides true).toFinset.card by rw [sizeS];omega)
      exact (show 38≤A.toFinset.card by omega)
    omega
  have size40 : W.length=40 := by omega
  rw [show (sides false).length+(sides true).length=113 by omega,
      show 113^2/4=3192 by decide] at paid
  rw [size40,show Nat.choose 40 2=780 by decide] at outsideCount
  obtain ⟨i,h1,h2⟩ : ∃ i,57≤(sides i).toFinset.card ∧ 56≤(sides (!i)).toFinset.card := by
    by_cases big : (sides false).length=57
    · exact ⟨false,by rw [sizeS];omega,by rw [sizeS];change 56≤(sides true).length;omega⟩
    exact ⟨true,by rw [sizeS];omega,by rw [sizeS];change 56≤(sides false).length;omega⟩
  by_cases witness : ∃ v∈W.toFinset,hits c b (sides (!i)).toFinset v
  · obtain ⟨v,hv,hit⟩ := witness
    have deficit : 105≤(missing G).edgeCountIn W :=
      forty (layout sym free S i) h1 h2 (show 39≤A.toFinset.card by omega) W rfl sym v hv hit
    omega
  have rest := ExteriorStrictQuarter.source_exterior_bound (m:=19) (by decide) W ndW
    (by omega) (by omega) c sym b free
  rw [size40,show Nat.choose (2*19) 2+Nat.choose (40-2*19+1) 2=706 by decide] at rest
  change G.edgeCountIn W≤706 at rest
  by_cases empty : B.length=0
  · omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil B (show B≠[] by intro h;simp [h] at empty)
  have cheap : (A.map (G.degreeIn (pool sides))).sum≤24 :=
    fewRows sym free S i h1 h2 (fun v hv hit=>witness ⟨v,hv,hit⟩)
      u hu _ ndA countA countZero
  omega

#print axioms ceiling
end Erdos556External.C39Selection
