module
import all Erdos556External.TailLowBandSeparated
import all Erdos556.SevenPivotRecruitment

/-! Private #556, Christian Hissibini. Full J-return development lot.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME.md: select73 actual high pivots,
cover the remaining real witnesses by<=64 strong paths, recruit the cyclic
order with a10-pivot block and<=137 actual pivot-incident transitions.
The low-family caps below are proved from the SAME cleaned graph and
large-clique exclusion, not supplied. Disjoint reserve recruitment,
opening/attachment consumers, FLPS and the master remain open.
-/

namespace Erdos556External.TailPivotOrder

open Erdos556 Erdos556Splices PivotInterleaving MinimalPathCover

theorem prepend_high_seams (high : V → Prop) (pivots : List V) (chunks : List (List V))
    (allHigh : ∀ p ∈ pivots, high p) (seams : Chain (Seam high) chunks) :
    Chain (Seam high) (pivots.map (fun p => [p])++chunks) := by
  induction pivots with
  | nil => exact seams
  | cons p ps ih =>
    have tail := ih (fun q hq => allHigh q (List.mem_cons_of_mem p hq))
    change Chain (Seam high) ([p]::(ps.map (fun p => [p])++chunks))
    cases shape : ps.map (fun p => [p])++chunks with
    | nil => exact .single [p]
    | cons q qs =>
      exact .cons (singleton_seam_left high p q (allHigh p (by simp))) (by simpa [shape] using tail)

def arrange (pivots : List V) (paths : List (List V)) : List (List V) :=
  (pivots.take 10).map (fun p => [p])++weave (pivots.drop 10) paths

theorem arrange_family (pivots : List V) (paths : List (List V)) :
    (arrange pivots paths).flatten.Perm (pivots++paths.flatten) := by
  have perm := (weave_family (pivots.drop 10) paths).append_left (pivots.take 10)
  change (((pivots.take 10).map (fun p => [p]))++weave (pivots.drop 10) paths).flatten.Perm _
  rw [List.flatten_append, flatten_singletons]
  simpa only [← List.append_assoc, List.take_append_drop] using perm

theorem arrange_length (pivots : List V) (paths : List (List V)) :
    (arrange pivots paths).length=pivots.length+paths.length := by
  simp [arrange, weave_length]
  omega

theorem arrange_chains {V : Type u} {good : V → V → Prop}
    (pivots : List V) (paths : List (List V)) (chains : ∀ p ∈ paths, Chain good p) :
    ∀ p ∈ arrange pivots paths, Chain good p := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
    exact .single x
  · exact weave_chains _ _ chains p right

theorem arrange_nonempty (pivots : List V) (paths : List (List V))
    (nonempty : ∀ p ∈ paths, p ≠ []) : ∀ p ∈ arrange pivots paths, p ≠ [] := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
    simp
  · exact weave_nonempty _ _ nonempty p right

theorem arrange_seams (high : V → Prop) (pivots : List V) (paths : List (List V))
    (size : pivots.length=73) (few : paths.length ≤ 64) (allHigh : ∀ p ∈ pivots, high p) :
    Chain (Seam high) (arrange pivots paths) := by
  apply prepend_high_seams high (pivots.take 10) _
  · intro p hp
    exact allHigh p (List.mem_of_mem_take hp)
  · apply weave_seams high (pivots.drop 10) paths
    · intro p hp
      exact allHigh p (List.mem_of_mem_drop hp)
    · simp [size]
      exact few

theorem arrange_block (high : V → Prop) (pivots : List V) (paths : List (List V))
    (size : pivots.length=73) (allHigh : ∀ p ∈ pivots, high p)
    (i : Nat) (hi : i < (arrange pivots paths).flatten.length) (inBlock : i < 10) :
    high ((arrange pivots paths).flatten[i]'hi) := by
  have prefixSize : (pivots.take 10).length=10 := by simp [size]
  have member : (pivots.take 10)[i]'(by omega) ∈ pivots :=
    List.mem_of_mem_take (List.getElem_mem (by omega))
  have equal : (arrange pivots paths).flatten=
      pivots.take 10++(weave (pivots.drop 10) paths).flatten := by
    unfold arrange
    rw [List.flatten_append, flatten_singletons]
  have opt := congrArg (fun xs : List V => xs[i]?) equal
  rw [List.getElem?_eq_getElem hi,
    List.getElem?_append_left (by omega : i < (pivots.take 10).length),
    List.getElem?_eq_getElem (by omega : i < (pivots.take 10).length)] at opt
  rw [Option.some.inj opt]
  exact allHigh _ member

theorem recruit_order {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (pivots remaining : List V) (g : Nat)
    (size : (pivots++remaining).length=g) (distinct : (pivots++remaining).Nodup)
    (pivotSize : pivots.length=73) (allHigh : ∀ p ∈ pivots, high p)
    (paths : List (List V)) (cover : Cover good remaining paths) (few : paths.length ≤ 64) :
    ∃ (W : Fin g → V) (t : Nat) (weak : Fin t → Fin g),
      Function.Injective W ∧ (List.ofFn W).Perm (pivots++remaining) ∧
      t ≤ 137 ∧ Function.Injective weak ∧
      (∀ j, high (W (weak j)) ∨ high (W (next (weak j)))) ∧
      (∀ i, ¬ good (W i) (W (next i)) → ∃ j, weak j=i) ∧
      (∀ i : Fin g, i.val < 10 → high (W i)) := by
  let chunks := arrange pivots paths
  have family : chunks.flatten.Perm (pivots++remaining) :=
    (arrange_family pivots paths).trans (cover.1.append_left pivots)
  have chunkSize : chunks.flatten.length=g := family.length_eq.trans size
  have positive : 0 < g := by simp only [List.length_append] at size; omega
  have chunkLength : chunks.length ≤ 137 := by
    dsimp [chunks]
    rw [arrange_length, pivotSize]
    omega
  have block := arrange_block high pivots paths pivotSize allHigh
  have firstHigh : ∀ x, chunks.flatten.head?=some x → high x := by
    intro x first
    have hi : 0 < chunks.flatten.length := by omega
    have equal : chunks.flatten[0]'hi=x := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at first
      exact Option.some.inj first
    have h : high (chunks.flatten[0]'hi) := block 0 hi (by decide)
    simpa only [equal] using h
  obtain ⟨W, t, weak, WDistinct, WFamily, budget, weakDistinct, incident, coverage⟩ :=
    CyclicChunkOrder.recruit_cyclic_order high chunks g chunkSize positive
      (family.symm.nodup distinct) (arrange_nonempty pivots paths (fun p hp => (cover.2 p hp).1))
      (arrange_chains pivots paths (fun p hp => (cover.2 p hp).2))
      (arrange_seams high pivots paths pivotSize few allHigh) firstHigh
  refine ⟨W, t, weak, WDistinct, WFamily ▸ family, by omega, weakDistinct, incident, coverage, ?_⟩
  intro i hi
  have actual : W i=chunks.flatten[i.val]'(by omega) := by
    have opt := congrArg (fun xs : List V => xs[i.val]?) WFamily
    have leftSome : (List.ofFn W)[i.val]?=some (W i) := by simp
    rw [leftSome, List.getElem?_eq_getElem (by omega : i.val < chunks.flatten.length)] at opt
    exact Option.some.inj opt
  rw [actual]
  exact block i.val (by change i.val < chunks.flatten.length; omega) hi

end Erdos556External.TailPivotOrder


namespace Erdos556External.TailJReturnRecruitment
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 BipartiteLayerTransport DominantBudgetRecruitment
open scoped Classical
set_option autoImplicit false

theorem high_count {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : TailLowCaps.LowFamilyCap vertices witnesses colour d m) (many : m+77 ≤ witnesses.length) :
    73 ≤ (witnesses.filter (fun u => decide
      (2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m))).length := by
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m)
  let low := witnesses.filter (fun u => !(high u))
  have lowSubset : low ⊆ witnesses := fun _ hx => (List.mem_filter.mp hx).1
  have lowBound : low.length ≤ m+4 := by
    apply cap low (witnessDistinct.filter _) lowSubset
    intro u hu
    have test := (List.mem_filter.mp hu).2
    have notHigh : ¬ (2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m) := by
      intro large
      simp [high, large] at test
    have partition := JWitnessRecruitment798.degree_partition vertices colour c d different u (bicolour u (lowSubset hu))
    omega
  have split : witnesses.length=(witnesses.filter high).length+low.length := by
    simpa [low, List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP high (l := witnesses)
  change 73 ≤ (witnesses.filter high).length
  omega

theorem choose_in_colour {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : TailLowCaps.LowFamilyCap vertices witnesses colour d m)
    (g : Nat) (pivotRoom : 73 ≤ g) (manyJ : m+77 ≤ witnesses.length)
    (majorityMany : g ≤ (witnesses.filter (fun u => decide
      (vertices.length ≤ 2*(neighbours vertices colour c u).length))).length) :
    ∃ pivots remaining : List (Fin N),
      pivots.length=73 ∧ (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour c u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m) := by
  let majority := fun u => decide (vertices.length ≤ 2*(neighbours vertices colour c u).length)
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m)
  let candidates := witnesses.filter majority
  have highImplies (u : Fin N) (hu : high u=true) : majority u=true := by
    have large : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+800*m :=
      of_decide_eq_true hu
    apply decide_eq_true
    omega
  have equality : candidates.filter high=witnesses.filter high := by
    dsimp [candidates]
    rw [List.filter_filter]
    apply List.filter_congr
    intro u _
    cases test : high u
    · simp
    · simp [highImplies u test]
  have highMany : 73 ≤ (candidates.filter high).length := by
    rw [equality]
    exact high_count m vertices witnesses witnessDistinct colour c d different bicolour cap manyJ
  obtain ⟨pivots, remaining, pivotSize, size, distinct, subset, highPivots⟩ :=
    WitnessSelection.select_with_high_pivots candidates (witnessDistinct.filter _) high g 73
      pivotRoom majorityMany highMany
  refine ⟨pivots, remaining, pivotSize, size, distinct, ?_, ?_, ?_⟩
  · intro u hu
    exact (List.mem_filter.mp (subset hu)).1
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp (subset hu)).2
  · intro u hu
    exact of_decide_eq_true (highPivots u hu)

theorem recruit_witnesses {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices witnesses : List (Fin N)) (witnessDistinct : witnesses.Nodup)
    (colour : EdgeColouring N) (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (capC : TailLowCaps.LowFamilyCap vertices witnesses colour c m)
    (capD : TailLowCaps.LowFamilyCap vertices witnesses colour d m)
    (many : 2*witnessOrder m-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (pivots remaining : List (Fin N)),
      (chosen=c ∨ chosen=d) ∧ pivots.length=73 ∧
      (pivots++remaining).length=witnessOrder m ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour chosen u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour chosen u).length > 1000*vertices.length+800*m) := by
  have pivotRoom : 73 ≤ witnessOrder m := by unfold witnessOrder; omega
  have manyJ : m+77 ≤ witnesses.length := by unfold witnessOrder at many; omega
  have cover : ∀ u ∈ witnesses,
      (decide (vertices.length ≤ 2*(neighbours vertices colour c u).length) ||
       decide (vertices.length ≤ 2*(neighbours vertices colour d u).length))=true := by
    intro u hu
    have partition := JWitnessRecruitment798.degree_partition vertices colour c d different u (bicolour u hu)
    have cases : vertices.length ≤ 2*(neighbours vertices colour c u).length ∨
        vertices.length ≤ 2*(neighbours vertices colour d u).length := by omega
    simpa using cases
  have majorityCases := WitnessSelection.two_large_filters witnesses _ _ (witnessOrder m)
    (by omega) many cover
  rcases majorityCases with left | right
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m vertices witnesses witnessDistinct colour c d
      different bicolour capD (witnessOrder m) pivotRoom manyJ left
    exact ⟨c, pivots, remaining, Or.inl rfl, rest⟩
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m vertices witnesses witnessDistinct colour d c
      different.symm (fun u hu x hx => (bicolour u hu x hx).symm) capC
      (witnessOrder m) pivotRoom manyJ right
    exact ⟨d, pivots, remaining, Or.inr rfl, rest⟩



theorem both_caps_from_actual_cleaned_J {N m : Nat} (tail : 1499≤m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (sizes : ∀ i,72*m<25*(frame.clean i).length+50)
    (upper : ∀ i,(frame.clean i).length≤3*m+1)
    (many : CoreBudgetTail.cutoff m+2≤frame.order)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    TailLowCaps.LowFamilyCap (pool frame.clean) (List.ofFn frame.labels) colour red m ∧
      TailLowCaps.LowFamilyCap (pool frame.clean) (List.ofFn frame.labels) colour green m := by
  classical
  let sideOf (i : Fin 2) : Bool := decide (i≠0)
  let ss : Fin 2 → List (Fin N) := fun i => frame.clean (sideOf i)
  have actualPool : ss 0++ss 1=pool frame.clean := rfl
  have member : ∀ i,∀ x∈frame.clean i,x∈pool frame.clean := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have ssMember : ∀ i,∀ x∈ss i,x∈pool frame.clean := fun i x hx => member (sideOf i) x hx
  have nd := List.nodup_append.mp frame.distinct
  have disjoint : Disjoint (ss 0) (ss 1) := nd.2.2
  have lower : ∀ i,TailJGeometry.sideLower m≤(ss i).length := by
    intro i
    have lower := sizes (sideOf i)
    change TailJGeometry.sideLower m≤(frame.clean (sideOf i)).length
    unfold TailJGeometry.sideLower
    omega
  have total : (ss 0++ss 1).length≤6*m+2 := by
    have a := upper false
    have b := upper true
    rw [actualPool]
    change (frame.clean false++frame.clean true).length≤6*m+2
    rw [List.length_append]
    omega
  have cliques := TailJGeometry.clique_bound_from_actual_cleaned_J tail sides exterior colour symmetric
    red green blue different frame sizes many cycleFree
  have caps := TailLowCaps.both_low_family_caps tail ss (List.ofFn frame.labels)
    (fun i => frame.eachDistinct (sideOf i)) disjoint lower total colour symmetric red green different
    (by
      intro i w hw x hx
      obtain ⟨j,equal⟩ := List.mem_ofFn.mp hw
      rw [← equal]
      exact (frame.outside x (ssMember i x hx) j).symm)
    (fun i => frame.internalPalette (sideOf i))
    (by
      intro i x hx w hw
      obtain ⟨j,equal⟩ := List.mem_ofFn.mp hw
      rw [← equal]
      exact frame.cutPalette (sideOf i) x hx j)
    (fun i => cliques (sideOf i)) cycleFree
  simpa only [actualPool] using caps

theorem high_common {N m : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N)
    (high : 1000*vertices.length+800*m<2000*(neighbours vertices colour c u).length)
    (majority : vertices.length≤2*(neighbours vertices colour c v).length) :
    2*m/5+1≤(common vertices colour c u v).length := by
  have intersection := degree_intersection vertices colour c u v
  omega

#print axioms Erdos556External.TailJReturnRecruitment.both_caps_from_actual_cleaned_J
#print axioms Erdos556External.TailJReturnRecruitment.recruit_witnesses
#print axioms Erdos556External.TailJReturnRecruitment.high_common


theorem recruit_order_from_actual_J {N m : Nat} (tail : 1499≤m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (sizes : ∀ i,72*m<25*(frame.clean i).length+50)
    (upper : ∀ i,(frame.clean i).length≤3*m+1)
    (many : CoreBudgetTail.cutoff m+2≤frame.order)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ (chosen : Fin 3) (W : Fin (witnessOrder m) → Fin N) (t : Nat)
      (weak : Fin t → Fin (witnessOrder m)),
      (chosen=red ∨ chosen=green) ∧ Function.Injective W ∧
      (∀ i,∃ j,W i=frame.labels j) ∧ t≤137 ∧ Function.Injective weak ∧
      (∀ i,(pool frame.clean).length≤2*(neighbours (pool frame.clean) colour chosen (W i)).length) ∧
      (∀ j,
        1000*(pool frame.clean).length+800*m<2000*(neighbours (pool frame.clean) colour chosen (W (weak j))).length ∨
        1000*(pool frame.clean).length+800*m<2000*(neighbours (pool frame.clean) colour chosen (W (next (weak j)))).length) ∧
      (∀ i,¬(W i≠W (next i) ∧ 2*m-witnessOrder m+1≤
        (common (pool frame.clean) colour chosen (W i) (W (next i))).length) → ∃ j,weak j=i) ∧
      (∀ i : Fin (witnessOrder m),i.val<10 →
        1000*(pool frame.clean).length+800*m<2000*(neighbours (pool frame.clean) colour chosen (W i)).length) ∧
      (∀ i j,
        1000*(pool frame.clean).length+800*m<2000*(neighbours (pool frame.clean) colour chosen (W i)).length →
        2*m/5+1≤(common (pool frame.clean) colour chosen (W i) (W j)).length) := by
  classical
  let vertices := pool frame.clean
  let J := List.ofFn frame.labels
  have distinctJ : J.Nodup := List.nodup_ofFn.mpr frame.injective
  have palette : ∀ u∈J,∀ x∈vertices,colour u x=red ∨ colour u x=green := by
    intro u hu x hx
    obtain ⟨j,equal⟩ := List.mem_ofFn.mp hu
    rw [← equal,symmetric]
    rcases List.mem_append.mp hx with left | right
    · exact frame.cutPalette false x left j
    · exact frame.cutPalette true x right j
  have caps := both_caps_from_actual_cleaned_J tail sides exterior colour symmetric red green blue
    different frame sizes upper many cycleFree
  have enough : 2*witnessOrder m-1≤J.length := by
    simp only [J,List.length_ofFn]
    unfold witnessOrder CoreBudgetTail.cutoff at *
    omega
  obtain ⟨chosen,pivots,remaining,choice,pivotSize,size,distinct,subset,majority,highPivots⟩ :=
    recruit_witnesses m tail vertices J distinctJ colour red green different palette caps.1 caps.2 enough
  have fullCut : 2*TailJGeometry.sideLower m≤vertices.length := by
    have lower : ∀ i,TailJGeometry.sideLower m≤(frame.clean i).length := by
      intro i
      have h := sizes i
      unfold TailJGeometry.sideLower
      omega
    have a := lower false
    have b := lower true
    change 2*TailJGeometry.sideLower m≤(frame.clean false++frame.clean true).length
    rw [List.length_append]
    omega
  have remainingDistinct : remaining.Nodup := (List.nodup_append.mp distinct).2.1
  have remainingMajority : ∀ u∈remaining,
      vertices.length≤2*(neighbours vertices colour chosen u).length :=
    fun u hu => majority u (List.mem_append_right _ hu)
  obtain ⟨paths,cover,few⟩ := TailJCodegrees.strong_path_cover tail vertices remaining colour chosen
    remainingDistinct remainingMajority fullCut
  let high := fun u => 1000*vertices.length+800*m<2000*(neighbours vertices colour chosen u).length
  obtain ⟨W,t,weak,wDistinct,family,budget,weakDistinct,incident,coverage,block⟩ :=
    TailPivotOrder.recruit_order high pivots remaining (witnessOrder m) size distinct
      pivotSize highPivots paths cover few
  have wIn : ∀ i,W i∈pivots++remaining := fun i => family.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨chosen,W,t,weak,choice,wDistinct,?_,budget,weakDistinct,?_,incident,coverage,block,?_⟩
  · intro i
    obtain ⟨j,equal⟩ := List.mem_ofFn.mp (subset (wIn i))
    exact ⟨j,equal.symm⟩
  · intro i
    exact majority _ (wIn i)
  · intro i j highI
    exact high_common vertices colour chosen (W i) (W j) highI (majority _ (wIn j))

#print axioms Erdos556External.TailJReturnRecruitment.recruit_order_from_actual_J
end Erdos556External.TailJReturnRecruitment
