module
import all Erdos556External.LowerCoupledProfiles701

/-! Private selected R66 graph-order supports, Christian Hissibini.
Construct the actual28-path cover,70-pivot cyclic order and at most98
weak anchors, and a general sparse alternating chain. All codegrees use
the full actual cut. These conditional constructors alone prove no
Ramsey branch. Existing generic interleaving/SDR machinery is reused.
-/
namespace Erdos556External.LowerCoupledOrder701
open Erdos556 Erdos556Splices IncidenceCodegrees IncidenceBands CommonNeighbourPools
open FiniteReserves BinomialCertificates
open ReserveWindow798 MinimalPathCover SevenPivotOrder SevenPivotRecruitment
open ActualTailReturnFactory LowBandStructure798 OptimalWitnessOrder WeakTails
set_option autoImplicit false
universe u v
variable {A : Type u} {V : Type v}

private theorem linear_29 (j : Nat) (small : j≤29) :
    14*j≤chooseCount j 2+105 := by
  have checked : ∀ i : Fin 30,14*i.val≤chooseCount i.val 2+105 := by decide
  exact checked ⟨j,by omega⟩

theorem strong_pair_29 (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (distinct : ws.Nodup) (size : ws.length=29) (bound : Nat)
    (majority : ∀ u∈ws,anchors.length≤2*degree anchors adj u)
    (margin : 406*bound<98*anchors.length) :
    ∃ u∈ws,∃ v∈ws,u≠v ∧ bound+1≤codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u∈ws,∀ v∈ws,u≠v → codegree anchors adj u v≤bound := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u,hu,v,hv,different,by omega⟩
  have upper := common_sum_upper anchors adj ws distinct bound small
  have count : chooseCount 29 2=406 := by decide
  rw [size,count] at upper
  have total := majority_sum anchors adj ws majority
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 14 105 (fun j hj => linear_29 j (by omega))
  rw [← row_sum_swap] at lower
  omega

theorem strong_path_cover28 (anchors : List A) (adj : V → A → Bool)
    (witnesses : List V) (distinct : witnesses.Nodup) (bound : Nat)
    (majority : ∀ u∈witnesses,anchors.length≤2*degree anchors adj u)
    (margin : 406*bound<98*anchors.length) :
    ∃ paths,Cover (StrongPathCover.Strong anchors adj bound) witnesses paths ∧ paths.length≤28 := by
  have symmetric : ∀ {u v},StrongPathCover.Strong anchors adj bound u v →
      StrongPathCover.Strong anchors adj bound v u := by
    intro u v h
    exact ⟨h.1.symm,by simpa [StrongPathCover.codegree_symm anchors adj v u] using h.2⟩
  apply cover_of_independence_bound symmetric witnesses distinct 28
  intro xs subset xsDistinct independent
  apply Nat.le_of_not_lt
  intro many
  let ys := xs.take 29
  have ysSize : ys.length=29 := by simp [ys];omega
  obtain ⟨u,hu,v,hv,different,large⟩ := strong_pair_29 anchors adj ys xsDistinct.take ysSize bound
    (fun u hu => majority u (subset (List.mem_of_mem_take hu))) margin
  exact independent u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) different ⟨different,large⟩

theorem recruit_order {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (pivots remaining : List V) (g : Nat)
    (size : (pivots++remaining).length=g) (distinct : (pivots++remaining).Nodup)
    (pivotSize : pivots.length=70) (allHigh : ∀ p ∈ pivots, high p)
    (paths : List (List V)) (cover : Cover good remaining paths) (few : paths.length ≤ 28) :
    ∃ (W : Fin g → V) (t : Nat) (weak : Fin t → Fin g),
      Function.Injective W ∧ (List.ofFn W).Perm (pivots++remaining) ∧
      t ≤ 98 ∧ Function.Injective weak ∧
      (∀ j, high (W (weak j)) ∨ high (W (next (weak j)))) ∧
      (∀ i, ¬ good (W i) (W (next i)) → ∃ j, weak j=i) ∧
      (∀ i : Fin g, i.val < 7 → high (W i)) := by
  let chunks := arrange pivots paths
  have family : chunks.flatten.Perm (pivots++remaining) :=
    (arrange_family pivots paths).trans (cover.1.append_left pivots)
  have chunkSize : chunks.flatten.length=g := family.length_eq.trans size
  have positive : 0 < g := by simp only [List.length_append] at size; omega
  have chunkLength : chunks.length ≤ 98 := by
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
      (arrange_seams high pivots paths pivotSize (by omega) allHigh) firstHigh
  refine ⟨W, t, weak, WDistinct, WFamily ▸ family, by omega, weakDistinct, incident, coverage, ?_⟩
  intro i hi
  have actual : W i=chunks.flatten[i.val]'(by omega) := by
    have opt := congrArg (fun xs : List V => xs[i.val]?) WFamily
    have leftSome : (List.ofFn W)[i.val]?=some (W i) := by simp
    rw [leftSome, List.getElem?_eq_getElem (by omega : i.val < chunks.flatten.length)] at opt
    exact Option.some.inj opt
  rw [actual]
  exact block i.val (by change i.val < chunks.flatten.length; omega) hi

theorem recruit_old_anchors {N g t : Nat} (m q : Nat) (lower : 701 ≤ m)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (W : Fin g → Fin N)
    (majority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (W i)).length)
    (high : Fin g → Prop)
    (highDegree : ∀ i, high i → 2000*(neighbours vertices colour c (W i)).length >
      1000*vertices.length+780*m)
    (weak : Fin t → Fin g) (weakDistinct : Function.Injective weak) (budget : t ≤ 98)
    (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (coverage : ∀ i, (common vertices colour c (W i) (W (next i))).length < q+(g-1) →
      ∃ j, weak j=i) :
    ∃ (banned : List (Fin N)) (base : Fin g → Option (Fin N)),
      banned.Nodup ∧ banned.length ≤ 98 ∧
      (∀ i j x, base i=some x → base j=some x → i=j) ∧
      (∀ i x, base i=some x → x ∈ banned) ∧
      (∀ i x, base i=some x → x ∈ common vertices colour c (W i) (W (next i))) ∧
      (∀ i, base i=none → q+(g-1) ≤ (common vertices colour c (W i) (W (next i))).length) := by
  let choices := fun j : Fin t => common vertices colour c (W (weak j)) (W (next (weak j)))
  have enough : ∀ j, t ≤ (choices j).length := by
    intro j
    have codegree : 390*m/1000+1 ≤ (choices j).length := by
      rcases incident j with left | right
      · have h := one_pivot_codegree vertices colour c (W (weak j)) (W (next (weak j)))
          390 m (by have h := highDegree _ left; omega) (majority _)
        simpa [choices] using h
      · have h := one_pivot_codegree vertices colour c (W (next (weak j))) (W (weak j))
          390 m (by have h := highDegree _ right; omega) (majority _)
        have same : common vertices colour c (W (next (weak j))) (W (weak j))=
            common vertices colour c (W (weak j)) (W (next (weak j))) := by
          apply List.filter_congr
          intro x _
          exact Bool.and_comm _ _
        rw [same] at h
        exact h
    omega
  obtain ⟨banned, base, bannedDistinct, size, baseDistinct, baseBanned, members, absent⟩ :=
    OldAnchorRecruitment.allocate_indexed weak weakDistinct choices
      (fun j => common_distinct vertices colour c _ _ distinct) enough
  refine ⟨banned, base, bannedDistinct, by omega, baseDistinct, baseBanned, ?_, ?_⟩
  · intro i x hi
    obtain ⟨j, equal, member⟩ := members i x hi
    simpa [choices, equal] using member
  · intro i hi
    have notWeak := (absent i).mp hi
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨j, equal⟩ := coverage i small
    exact notWeak j equal

def LowFamilyCap {N : Nat} (vertices witnesses : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (m : Nat) : Prop :=
  ∀ xs : List (Fin N), xs.Nodup → xs ⊆ witnesses →
    (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+780*m) →
    xs.length ≤ m+4

theorem high_count {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m) (many : m+74 ≤ witnesses.length) :
    70 ≤ (witnesses.filter (fun u => decide
      (2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m))).length := by
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m)
  let low := witnesses.filter (fun u => !(high u))
  have lowSubset : low ⊆ witnesses := fun _ hx => (List.mem_filter.mp hx).1
  have lowBound : low.length ≤ m+4 := by
    apply cap low (witnessDistinct.filter _) lowSubset
    intro u hu
    have test := (List.mem_filter.mp hu).2
    have notHigh : ¬ (2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m) := by
      intro large
      simp [high, large] at test
    have partition := JWitnessRecruitment798.degree_partition vertices colour c d different u (bicolour u (lowSubset hu))
    omega
  have split : witnesses.length=(witnesses.filter high).length+low.length := by
    simpa [low, List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP high (l := witnesses)
  change 70 ≤ (witnesses.filter high).length
  omega

theorem choose_in_colour {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m)
    (g : Nat) (pivotRoom : 70 ≤ g) (manyJ : m+74 ≤ witnesses.length)
    (majorityMany : g ≤ (witnesses.filter (fun u => decide
      (vertices.length ≤ 2*(neighbours vertices colour c u).length))).length) :
    ∃ pivots remaining : List (Fin N),
      pivots.length=70 ∧ (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour c u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m) := by
  let majority := fun u => decide (vertices.length ≤ 2*(neighbours vertices colour c u).length)
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m)
  let candidates := witnesses.filter majority
  have highImplies (u : Fin N) (hu : high u=true) : majority u=true := by
    have large : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+780*m :=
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
  have highMany : 70 ≤ (candidates.filter high).length := by
    rw [equality]
    exact high_count m vertices witnesses witnessDistinct colour c d different bicolour cap manyJ
  obtain ⟨pivots, remaining, pivotSize, size, distinct, subset, highPivots⟩ :=
    WitnessSelection.select_with_high_pivots candidates (witnessDistinct.filter _) high g 70
      pivotRoom majorityMany highMany
  refine ⟨pivots, remaining, pivotSize, size, distinct, ?_, ?_, ?_⟩
  · intro u hu
    exact (List.mem_filter.mp (subset hu)).1
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp (subset hu)).2
  · intro u hu
    exact of_decide_eq_true (highPivots u hu)

theorem recruit_witnesses {N : Nat} (m : Nat) (lower : 701 ≤ m)
    (vertices witnesses : List (Fin N)) (witnessDistinct : witnesses.Nodup)
    (colour : EdgeColouring N) (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (capC : LowFamilyCap vertices witnesses colour c m)
    (capD : LowFamilyCap vertices witnesses colour d m)
    (many : 2*witnessOrder m-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (pivots remaining : List (Fin N)),
      (chosen=c ∨ chosen=d) ∧ pivots.length=70 ∧
      (pivots++remaining).length=witnessOrder m ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour chosen u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour chosen u).length > 1000*vertices.length+780*m) := by
  have pivotRoom : 70 ≤ witnessOrder m := by unfold witnessOrder; omega
  have manyJ : m+74 ≤ witnesses.length := by unfold witnessOrder at many; omega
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

set_option maxHeartbeats 0 in
theorem allocate_chain {N : Nat} (m : Nat) (positive : 0 < m) (threshold limit : Nat) (slack : limit+2≤threshold)
    (vertices : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (order : List (Fin N)) (distinct : order.Nodup) (size : order.length=m)
    (chain : Chain (Strong vertices colour c threshold) order)
    (budget : weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ limit)
    (outside : ∀ u ∈ order,∀ x ∈ vertices,u ≠ x) (a b : Fin N) :
    ∃ allocated : OddReturn.ReservedChain (fun u v => colour u v=c) m,
      (∀ i,allocated.witness i=order[i.val]) ∧
      ∀ i,allocated.anchor i ∈ vertices ∧ allocated.anchor i ≠ a ∧ allocated.anchor i ≠ b := by
  classical
  subst m
  let p := IndexedPaths.ofList order ⟨distinct,chain⟩ rfl
  let weak := weakOf (Strong vertices colour c (order.length+1))
  obtain ⟨t,indices,count,indexDistinct,covered⟩ := WeakSlotCatalogue.catalogue weak order distinct
  let choices := fun i : Fin (order.length-1) => common vertices colour c
    (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)
  have choicesDistinct : ∀ i,(choices i).Nodup := fun i => common_distinct _ _ _ _ _ verticesDistinct
  have choicesLow : ∀ i,threshold ≤ (choices i).length := fun i => (p.step i).2
  have weakEnough : ∀ j,t+[a,b].length ≤ (choices (indices j)).length := by
    intro j
    have low := choicesLow (indices j)
    have bound : t ≤ limit := Nat.le_trans count budget
    simp only [List.length_cons,List.length_nil]
    omega
  have strongEnough : ∀ i,(∀ j,indices j ≠ i) →
      (order.length-1)+[a,b].length ≤ (choices i).length := by
    intro i absent
    have strong : Strong vertices colour c (order.length+1)
        (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩) := by
      apply Classical.byContradiction
      intro notStrong
      have isWeak : weak order[i.val] order[i.val+1]=true := by
        change weakOf (Strong vertices colour c (order.length+1))
          (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)=true
        simp [weakOf,notStrong]
      obtain ⟨j,equal⟩ := (covered i).mp isWeak
      exact absent j equal
    have degree : order.length+1 ≤ (choices i).length := strong.2
    change (order.length-1)+[a,b].length ≤ (choices i).length
    simp only [List.length_cons,List.length_nil]
    omega
  obtain ⟨anchors,anchorDistinct,selected⟩ := SparseWeakAllocation.select_sparse indices indexDistinct
    choices [a,b] choicesDistinct weakEnough strongEnough
  let allocated : OddReturn.ReservedChain (fun u v => colour u v=c) order.length := {
    witness := p.vertex
    anchor := anchors
    witnessesDistinct := p.injective
    anchorsDistinct := anchorDistinct
    disjoint := by
      intro i j
      have member := (mem_common vertices colour c _ _ _).mp (selected j).1
      exact outside _ (List.getElem_mem _) _ member.1
    enter := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).1
    leave := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).2 }
  refine ⟨allocated,fun _ => rfl,?_⟩
  intro i
  have member := (mem_common vertices colour c _ _ _).mp (selected i).1
  have fresh := (selected i).2
  change anchors i ∈ vertices ∧ anchors i ≠ a ∧ anchors i ≠ b
  exact ⟨member.1,fun equal => fresh (by simp [equal]),fun equal => fresh (by simp [equal])⟩

theorem failure_family {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3)
    (failure : ¬ LowFamilyCap vertices witnesses colour c m) :
    ∃ family : List (Fin N), family.Nodup ∧ family ⊆ witnesses ∧ family.length=m+5 ∧
      ∀ u ∈ family, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+780*m := by
  classical
  have found : ∃ xs : List (Fin N), xs.Nodup ∧ xs ⊆ witnesses ∧
      (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+780*m) ∧
      m+4 < xs.length := by
    apply Classical.byContradiction
    intro absent
    apply failure
    intro xs distinct subset band
    apply Nat.le_of_not_lt
    intro many
    exact absent ⟨xs, distinct, subset, band, many⟩
  obtain ⟨xs, distinct, subset, band, many⟩ := found
  refine ⟨xs.take (m+5), (List.take_sublist _ xs).nodup distinct,
    (fun _ hx => subset (List.mem_of_mem_take hx)), ?_, ?_⟩
  · simp
    omega
  · intro u hu
    exact band u (List.mem_of_mem_take hu)

theorem strong_threshold (m : Nat) (lower : 701 ≤ m) :
    gap m+1+(witnessOrder m-1)=2*m-witnessOrder m+1 := by
  unfold gap witnessOrder
  omega

#check strong_path_cover28
#print axioms strong_path_cover28
#check recruit_order
#print axioms recruit_order
#check recruit_old_anchors
#print axioms recruit_old_anchors
#check recruit_witnesses
#print axioms recruit_witnesses
#check allocate_chain
#print axioms allocate_chain
end Erdos556External.LowerCoupledOrder701
