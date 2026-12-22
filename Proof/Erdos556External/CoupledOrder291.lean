module
import all Erdos556External.CoupledLowCaps291

/-! Private R70 necessary actual witness/anchor recruitment, Christian Hissibini.
Source r85 uses a+6 fresh high pivots, at most a strong paths and at most
2a+6 weak anchors. Keep the same actual witness family and full real cut.
No witness order, pivot, cover or old anchor is supplied by the final root;
their pure numeric budgets remain explicit for subsequent certification.
Consumer CoupledReturnFactory291 -> CoupledOddBand291, still OPEN.
-/
namespace Erdos556External.CoupledOrder291
open Erdos556 Erdos556Splices CommonNeighbourPools
open ReserveWindow798 MinimalPathCover SevenPivotOrder SevenPivotRecruitment
open ActualTailReturnFactory LowBandStructure798 OptimalWitnessOrder WeakTails
open CoupledLowCaps291 (LowFamilyCap)
set_option autoImplicit false
universe u
variable {V : Type u}

private theorem arrange_seams (high : V → Prop) (pivots : List V) (paths : List (List V))
    (a : Nat) (positive : 1≤a) (size : pivots.length=a+6)
    (few : paths.length≤a) (allHigh : ∀ p∈pivots,high p) :
    Chain (PivotInterleaving.Seam high) (arrange pivots paths) := by
  apply prepend_high_seams high (pivots.take 7) _
  · intro p hp;exact allHigh p (List.mem_of_mem_take hp)
  · apply PivotInterleaving.weave_seams high (pivots.drop 7) paths
    · intro p hp;exact allHigh p (List.mem_of_mem_drop hp)
    · simp only [List.length_drop,size];omega

private theorem arrange_block (high : V → Prop) (pivots : List V) (paths : List (List V))
    (a : Nat) (positive : 1≤a) (size : pivots.length=a+6) (allHigh : ∀ p∈pivots,high p)
    (i : Nat) (hi : i<(arrange pivots paths).flatten.length) (inBlock : i<7) :
    high ((arrange pivots paths).flatten[i]'hi) := by
  have prefixSize : (pivots.take 7).length=7 := by simp only [List.length_take,size];omega
  have member : (pivots.take 7)[i]'(by omega)∈pivots := List.mem_of_mem_take (List.getElem_mem (by omega))
  have equal : (arrange pivots paths).flatten=pivots.take 7++(PivotInterleaving.weave (pivots.drop 7) paths).flatten := by
    unfold arrange
    rw [List.flatten_append,PivotInterleaving.flatten_singletons]
  have opt := congrArg (fun xs : List V => xs[i]?) equal
  rw [List.getElem?_eq_getElem hi,List.getElem?_append_left (by omega : i<(pivots.take 7).length),
    List.getElem?_eq_getElem (by omega : i<(pivots.take 7).length)] at opt
  rw [Option.some.inj opt]
  exact allHigh _ member

theorem recruit_order {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (pivots remaining : List V) (g a : Nat) (aPositive : 1≤a)
    (size : (pivots++remaining).length=g) (distinct : (pivots++remaining).Nodup)
    (pivotSize : pivots.length=a+6) (allHigh : ∀ p ∈ pivots, high p)
    (paths : List (List V)) (cover : Cover good remaining paths) (few : paths.length ≤ a) :
    ∃ (W : Fin g → V) (t : Nat) (weak : Fin t → Fin g),
      Function.Injective W ∧ (List.ofFn W).Perm (pivots++remaining) ∧
      t ≤ 2*a+6 ∧ Function.Injective weak ∧
      (∀ j, high (W (weak j)) ∨ high (W (next (weak j)))) ∧
      (∀ i, ¬ good (W i) (W (next i)) → ∃ j, weak j=i) ∧
      (∀ i : Fin g, i.val < 7 → high (W i)) := by
  let chunks := arrange pivots paths
  have family : chunks.flatten.Perm (pivots++remaining) :=
    (arrange_family pivots paths).trans (cover.1.append_left pivots)
  have chunkSize : chunks.flatten.length=g := family.length_eq.trans size
  have positive : 0 < g := by simp only [List.length_append] at size; omega
  have chunkLength : chunks.length ≤ 2*a+6 := by
    dsimp [chunks]
    rw [arrange_length, pivotSize]
    omega
  have block := arrange_block high pivots paths a aPositive pivotSize allHigh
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
      (arrange_seams high pivots paths a aPositive pivotSize few allHigh) firstHigh
  refine ⟨W, t, weak, WDistinct, WFamily ▸ family, by omega, weakDistinct, incident, coverage, ?_⟩
  intro i hi
  have actual : W i=chunks.flatten[i.val]'(by omega) := by
    have opt := congrArg (fun xs : List V => xs[i.val]?) WFamily
    have leftSome : (List.ofFn W)[i.val]?=some (W i) := by simp
    rw [leftSome, List.getElem?_eq_getElem (by omega : i.val < chunks.flatten.length)] at opt
    exact Option.some.inj opt
  rw [actual]
  exact block i.val (by change i.val < chunks.flatten.length; omega) hi

theorem recruit_old_anchors {N g t : Nat} (m rho q R0 : Nat) (reserveRoom : R0≤rho*m/1000+1)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (W : Fin g → Fin N)
    (majority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (W i)).length)
    (high : Fin g → Prop)
    (highDegree : ∀ i, high i → 2000*(neighbours vertices colour c (W i)).length >
      1000*vertices.length+2*rho*m)
    (weak : Fin t → Fin g) (weakDistinct : Function.Injective weak) (budget : t ≤ R0)
    (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (coverage : ∀ i, (common vertices colour c (W i) (W (next i))).length < q+(g-1) →
      ∃ j, weak j=i) :
    ∃ (banned : List (Fin N)) (base : Fin g → Option (Fin N)),
      banned.Nodup ∧ banned.length ≤ R0 ∧
      (∀ i j x, base i=some x → base j=some x → i=j) ∧
      (∀ i x, base i=some x → x ∈ banned) ∧
      (∀ i x, base i=some x → x ∈ common vertices colour c (W i) (W (next i))) ∧
      (∀ i, base i=none → q+(g-1) ≤ (common vertices colour c (W i) (W (next i))).length) := by
  let choices := fun j : Fin t => common vertices colour c (W (weak j)) (W (next (weak j)))
  have enough : ∀ j, t ≤ (choices j).length := by
    intro j
    have codegree : rho*m/1000+1 ≤ (choices j).length := by
      rcases incident j with left | right
      · have h := one_pivot_codegree vertices colour c (W (weak j)) (W (next (weak j)))
          rho m (by have h := highDegree _ left; simp only [Nat.mul_assoc] at h; omega) (majority _)
        simpa [choices] using h
      · have h := one_pivot_codegree vertices colour c (W (next (weak j))) (W (weak j))
          rho m (by have h := highDegree _ right; simp only [Nat.mul_assoc] at h; omega) (majority _)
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

theorem high_count {N : Nat} (m rho p : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m rho) (many : m+4+p ≤ witnesses.length) :
    p ≤ (witnesses.filter (fun u => decide
      (2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m))).length := by
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m)
  let low := witnesses.filter (fun u => !(high u))
  have lowSubset : low ⊆ witnesses := fun _ hx => (List.mem_filter.mp hx).1
  have lowBound : low.length ≤ m+4 := by
    apply cap low (witnessDistinct.filter _) lowSubset
    intro u hu
    have test := (List.mem_filter.mp hu).2
    have notHigh : ¬ (2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m) := by
      intro large
      simp [high, large] at test
    have partition := JWitnessRecruitment798.degree_partition vertices colour c d different u (bicolour u (lowSubset hu))
    omega
  have split : witnesses.length=(witnesses.filter high).length+low.length := by
    simpa [low, List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP high (l := witnesses)
  change p ≤ (witnesses.filter high).length
  omega

theorem choose_in_colour {N : Nat} (m rho p : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m rho)
    (g : Nat) (pivotRoom : p ≤ g) (manyJ : m+4+p ≤ witnesses.length)
    (majorityMany : g ≤ (witnesses.filter (fun u => decide
      (vertices.length ≤ 2*(neighbours vertices colour c u).length))).length) :
    ∃ pivots remaining : List (Fin N),
      pivots.length=p ∧ (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour c u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m) := by
  let majority := fun u => decide (vertices.length ≤ 2*(neighbours vertices colour c u).length)
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m)
  let candidates := witnesses.filter majority
  have highImplies (u : Fin N) (hu : high u=true) : majority u=true := by
    have large : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+2*rho*m :=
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
  have highMany : p ≤ (candidates.filter high).length := by
    rw [equality]
    exact high_count m rho p vertices witnesses witnessDistinct colour c d different bicolour cap manyJ
  obtain ⟨pivots, remaining, pivotSize, size, distinct, subset, highPivots⟩ :=
    WitnessSelection.select_with_high_pivots candidates (witnessDistinct.filter _) high g p
      pivotRoom majorityMany highMany
  refine ⟨pivots, remaining, pivotSize, size, distinct, ?_, ?_, ?_⟩
  · intro u hu
    exact (List.mem_filter.mp (subset hu)).1
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp (subset hu)).2
  · intro u hu
    exact of_decide_eq_true (highPivots u hu)

theorem recruit_witnesses {N : Nat} (m rho g a : Nat) (positive : 0<g) (pivotRoom : a+6≤g)
    (recruitRoom : m+4+(a+6)≤2*g-1)
    (vertices witnesses : List (Fin N)) (witnessDistinct : witnesses.Nodup)
    (colour : EdgeColouring N) (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (capC : LowFamilyCap vertices witnesses colour c m rho)
    (capD : LowFamilyCap vertices witnesses colour d m rho)
    (many : 2*g-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (pivots remaining : List (Fin N)),
      (chosen=c ∨ chosen=d) ∧ pivots.length=a+6 ∧
      (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour chosen u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour chosen u).length > 1000*vertices.length+2*rho*m) := by
  have manyJ : m+4+(a+6)≤witnesses.length := by omega
  have cover : ∀ u ∈ witnesses,
      (decide (vertices.length ≤ 2*(neighbours vertices colour c u).length) ||
       decide (vertices.length ≤ 2*(neighbours vertices colour d u).length))=true := by
    intro u hu
    have partition := JWitnessRecruitment798.degree_partition vertices colour c d different u (bicolour u hu)
    have cases : vertices.length ≤ 2*(neighbours vertices colour c u).length ∨
        vertices.length ≤ 2*(neighbours vertices colour d u).length := by omega
    simpa using cases
  have majorityCases := WitnessSelection.two_large_filters witnesses _ _ (g)
    positive many cover
  rcases majorityCases with left | right
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m rho (a+6) vertices witnesses witnessDistinct colour c d
      different bicolour capD (g) pivotRoom manyJ left
    exact ⟨c, pivots, remaining, Or.inl rfl, rest⟩
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m rho (a+6) vertices witnesses witnessDistinct colour d c
      different.symm (fun u hu x hx => (bicolour u hu x hx).symm) capC
      (g) pivotRoom manyJ right
    exact ⟨d, pivots, remaining, Or.inr rfl, rest⟩


#print axioms recruit_order
#print axioms recruit_old_anchors
#print axioms recruit_witnesses
end Erdos556External.CoupledOrder291
