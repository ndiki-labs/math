module
import all Erdos556External.LowerCleanedProfile701
import all Erdos556External.LowerCoupledOrder701

/-! Private necessary R66 full-real-cut incidence/recruitment spine.
Christian Hissibini. Fifteen low witnesses force a strong pair; three
force240 common neighbours. The actual SUM of both sides is retained.
Generic double counts, path interleaving and prescribed orders reused.
No low-family cap or unconditional Ramsey conclusion is assumed proved.
-/
namespace Erdos556External.LowerBand701
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open FiniteReserves BinomialCertificates
open IncidenceCodegrees IncidenceBands LowBandStructure798 LowBandDichotomy798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open WitnessHamilton798 (codegreeGraph)
open ExactWitnessOrder798 (chainMap)
open scoped Classical
set_option autoImplicit false
universe u v
variable {A : Type u} {V : Type v}

private theorem linear_15 (j : Nat) (small : j≤15) : 6*j≤chooseCount j 2+21 := by
  have checked : ∀ i : Fin 16,6*i.val≤chooseCount i.val 2+21 := by decide
  exact checked ⟨j,by omega⟩
private theorem triangle_bound_14 : triangleBound 14=119 := by decide

theorem band_sum (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+780*m) :
    1000*ws.length*anchors.length ≤ 2000*(ws.map (degree anchors adj)).sum+780*ws.length*m := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have head := band u (by simp)
    have tail := ih (fun v hv => band v (List.mem_cons_of_mem u hv))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.add_mul, Nat.mul_add]
    omega

theorem strong_pair_15 (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (distinct : ws.Nodup) (size : ws.length=15)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+780*m)
    (margin : 280200*m < 48000*anchors.length) :
    ∃ u ∈ ws, ∃ v ∈ ws, u ≠ v ∧ m+1 ≤ codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ m := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u, hu, v, hv, different, by omega⟩
  have upper := common_sum_upper anchors adj ws distinct m small
  have count : chooseCount 15 2=105 := by decide
  rw [size, count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 6 21 (fun j hj => linear_15 j (by omega))
  rw [← row_sum_swap] at lower
  omega

theorem pair_240_in_three (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (distinct : ws.Nodup) (size : ws.length=3)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+780*m)
    (margin : 2340*m+1434000 < 1000*anchors.length) :
    ∃ u ∈ ws, ∃ v ∈ ws, u ≠ v ∧ 240 ≤ codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ 239 := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u, hu, v, hv, different, by omega⟩
  have upper := common_sum_upper anchors adj ws distinct 239 small
  have count : chooseCount 3 2=3 := by decide
  rw [size, count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 1 1 (fun j hj => by
    have h := linear_3 j (by omega)
    simpa using h)
  rw [← row_sum_swap] at lower
  omega

theorem triple_codegree_bound {A : Type u} {V : Type v}
    (vertices : List A) (adj : V → A → Bool) (m : Nat)
    (u v w : V)
    (du : 1000*vertices.length ≤ 2000*degree vertices adj u+780*m)
    (dv : 1000*vertices.length ≤ 2000*degree vertices adj v+780*m)
    (dw : 1000*vertices.length ≤ 2000*degree vertices adj w+780*m) :
    1000*vertices.length ≤ 2000*(codegree vertices adj u v+
      codegree vertices adj u w+codegree vertices adj v w)+2340*m := by
  have band : ∀ x ∈ [u,v,w], 1000*vertices.length ≤ 2000*degree vertices adj x+780*m := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact du
    · exact dv
    · exact dw
  have total := band_sum vertices adj [u,v,w] m band
  have lower := aggregate_from_linear vertices adj [u,v,w] 1 1 (fun j hj => by
    have h := linear_3 j (by simpa using hj)
    simpa using h)
  rw [← row_sum_swap] at lower
  simp only [pairs, cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Nat.add_zero] at total lower
  omega

theorem strong_path_cover {N : Nat} (m : Nat) (lower : 701≤m) (upper : m≤797)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup)
    (majority : ∀ u∈witnesses,vertices.length≤2*(neighbours vertices colour c u).length)
    (cutOrder : LowerCoupledProfiles701.cutSum m≤vertices.length) :
    ∃ paths,MinimalPathCover.Cover (fun u v => u≠v ∧ 2*m-witnessOrder m+1≤
      (common vertices colour c u v).length) witnesses paths ∧ paths.length≤28 := by
  have profile := (LowerCoupledProfiles701.valid_profile lower upper).2.1
  have margin : 406*(2*m-witnessOrder m)<98*vertices.length := by
    have numerical := profile.2.2.2.1
    omega
  exact LowerCoupledOrder701.strong_path_cover28 vertices (fun u x => decide (colour u x=c))
    witnesses distinct (2*m-witnessOrder m) majority margin

theorem band_independence {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ witnesses, 1000*vertices.length ≤
      2000*(CommonNeighbourPools.neighbours vertices colour c u).length+780*m)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (m+1 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 14) ∧
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (240 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 2) := by
  have profile := (LowerCoupledProfiles701.valid_profile lower upper).2.1
  have margins : 280200*m<48000*vertices.length ∧ 2340*m+1434000<1000*vertices.length := by
    have first := profile.1
    have last := profile.2.1
    constructor <;> omega
  let adj := fun u x => decide (colour u x=c)
  constructor
  · apply independence_of_local_pairs (fun u v => m+1 ≤ codegree vertices adj u v) witnesses 14
    intro ys subset distinct size
    exact strong_pair_15 vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.1
  · apply independence_of_local_pairs (fun u v => 240 ≤ codegree vertices adj u v) witnesses 2
    intro ys subset distinct size
    exact pair_240_in_three vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.2

theorem internal_codegree {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (u v w : Fin N)
    (du : 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+780*m)
    (dv : 1000*vertices.length ≤ 2000*(neighbours vertices colour c v).length+780*m)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour c w).length+780*m)
    (uw : (common vertices colour c u w).length ≤ 239)
    (vw : (common vertices colour c v w).length ≤ 239)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    m+8 ≤ (common vertices colour c u v).length := by
  have profile := (LowerCoupledProfiles701.valid_profile lower upper).2.1
  have margin : 4340*m+970000<1000*vertices.length := by
    have numerical := profile.2.2.1
    omega
  have bound := triple_codegree_bound vertices (fun u x => decide (colour u x=c)) m u v w du dv dw
  change 1000*vertices.length ≤ 2000*((common vertices colour c u v).length+
    (common vertices colour c u w).length+(common vertices colour c v w).length)+2340*m at bound
  omega

theorem opposite_codegree {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutV : ∀ x ∈ vertices, colour v x=red ∨ colour v x=green)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour green w).length+780*m)
    (uw : (common vertices colour green u w).length ≤ 239)
    (vw : (common vertices colour green v w).length ≤ 239)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    m+8 ≤ (common vertices colour red u v).length := by
  have bound := SeparatedBand798.opposite_common_count vertices colour red green u v w cutU cutV
  have profile := (LowerCoupledProfiles701.valid_profile lower upper).2.1
  have margin : 4340*m+970000<1000*vertices.length := by
    have numerical := profile.2.2.1
    omega
  omega

theorem separated_both_colours {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices left right : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (a b : Fin N) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (band : ∀ u ∈ left++right, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+780*m)
    (cut : ∀ u ∈ left++right, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (smallCross : ∀ u ∈ left, ∀ v ∈ right, (common vertices colour green u v).length ≤ 239)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    (∀ u ∈ left, ∀ v ∈ left,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) ∧
    (∀ u ∈ right, ∀ v ∈ right,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) := by
  have build (u v w : Fin N)
      (hu : u ∈ left++right) (hv : v ∈ left++right) (hw : w ∈ left++right)
      (uw : (common vertices colour green u w).length ≤ 239)
      (vw : (common vertices colour green v w).length ≤ 239) :
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length := by
    exact ⟨internal_codegree m lower upper vertices colour green u v w
      (band u hu) (band v hv) (band w hw) uw vw cutOrder,
      opposite_codegree m lower upper vertices colour red green u v w
        (cut u hu) (cut v hv) (band w hw) uw vw cutOrder⟩
  constructor
  · intro u hu v hv
    exact build u v b (List.mem_append_left right hu) (List.mem_append_left right hv)
      (List.mem_append_right left rightNonempty) (smallCross u hu b rightNonempty)
      (smallCross v hv b rightNonempty)
  · intro u hu v hv
    apply build u v a (List.mem_append_right left hu) (List.mem_append_right left hv)
      (List.mem_append_left right leftNonempty)
    · simpa only [common_symm vertices colour green u a] using smallCross a leftNonempty u hu
    · simpa only [common_symm vertices colour green v a] using smallCross a leftNonempty v hv

theorem recruitment_split {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (distinct : family.Nodup) (size : family.length=m+5)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+780*m)
    (cut : ∀ u ∈ family, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    ThreeConnected (Strong vertices colour green 240) family ∨
      ∃ removed left right : List (Fin N),
        Separation (Strong vertices colour green 240) family removed left right ∧
        m+3 ≤ left.length+right.length ∧
        (∀ u ∈ left, ∀ v ∈ left,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) ∧
        (∀ u ∈ right, ∀ v ∈ right,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) := by
  classical
  by_cases connected : ThreeConnected (Strong vertices colour green 240) family
  · exact Or.inl connected
  · have cardinal : 4 ≤ family.length := by omega
    have found : ∃ removed left right, Separation (Strong vertices colour green 240) family removed left right := by
      apply Classical.byContradiction
      intro absent
      exact connected ⟨cardinal, absent⟩
    obtain ⟨removed, left, right, sep⟩ := found
    have allDistinct := sep.2.1.symm.nodup distinct
    have tailDistinct : (left++right).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have apart := (List.nodup_append.mp tailDistinct).2.2
    have inFamily : (left++right) ⊆ family := by
      intro u hu
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hu
    have smallCross : ∀ u ∈ left, ∀ v ∈ right,
        (common vertices colour green u v).length ≤ 239 := by
      intro u hu v hv
      apply Nat.le_of_not_lt
      intro many
      exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv, by omega⟩
    let a := left.head sep.2.2.1
    let b := right.head sep.2.2.2.1
    have internal := separated_both_colours m lower upper vertices left right colour
      red green a b (List.head_mem _) (List.head_mem _) (fun u hu => band u (inFamily hu))
      (fun u hu => cut u (inFamily hu)) smallCross cutOrder
    have count := sep.2.1.length_eq
    simp only [List.length_append] at count
    exact Or.inr ⟨removed, left, right, sep, by have removedFew := sep.1; omega, internal⟩

theorem independenceTwo {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+780*m)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    ∀ S : Set {v : Fin N // v ∈ family},
      ((codegreeGraph vertices colour c 240).induce {v | v ∈ family}).IsIndepSet S → S.ncard ≤ 2 := by
  classical
  intro S independent
  let xs := S.toFinite.toFinset.toList
  let ys := xs.map Subtype.val
  have xsDistinct : xs.Nodup := Finset.nodup_toList _
  have ysDistinct : ys.Nodup := xsDistinct.map Subtype.val_injective
  have subset : ys ⊆ family := by
    intro v hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  have noEdges : ∀ u ∈ ys, ∀ v ∈ ys, u ≠ v → ¬ (240 ≤ (common vertices colour c u v).length) := by
    intro u hu v hv different large
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    have uS : u' ∈ S := by simpa [xs] using hu'
    have vS : v' ∈ S := by simpa [xs] using hv'
    exact independent uS vS (fun h => different (congrArg Subtype.val h)) ⟨different,large⟩
  have bound := (band_independence m lower upper vertices family colour c band cutOrder).2
    ys subset ysDistinct noEdges
  have count : ys.length=S.ncard := by
    simp only [ys,List.length_map,xs,Finset.length_toList]
    exact (Set.ncard_eq_toFinset_card S).symm
  omega

theorem exists_exact_order {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+780*m)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 240) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Erdos556Splices.Chain (Strong vertices colour c 240) order ∧
      order.length=m ∧ order ⊆ family ∧ order.head?=some u ∧ order.getLast?=some v := by
  classical
  let G := WitnessHamilton798.codegreeGraph vertices colour c 240
  let H : SimpleGraph {v : Fin N // v ∈ family} := G.induce {v | v ∈ family}
  have deletion := FiniteCutBridge.connectedAfterTwo_onFamily G family distinct connected
  have independent := independenceTwo m lower upper vertices family colour c band cutOrder
  have count : Fintype.card {v : Fin N // v ∈ family}=family.length := by
    let equivalence : {v : Fin N // v ∈ family} ≃ {v : Fin N // v ∈ family.toFinset} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    have cardinal := Fintype.card_congr equivalence
    rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct] at cardinal
    exact cardinal
  have enoughCarrier : m ≤ Fintype.card {v : Fin N // v ∈ family} := count.symm ▸ enough
  obtain ⟨order,simple,chain,size,first,last⟩ := PrescribedSuborder.exists_prescribed_order
    (V := {v : Fin N // v ∈ family}) H independent deletion m (by omega) enoughCarrier
    ⟨u,hu⟩ ⟨v,hv⟩ (fun h => different (congrArg Subtype.val h))
  let real := order.map Subtype.val
  refine ⟨real,simple.map Subtype.val_injective,?_,?_,?_,?_,?_⟩
  · exact chainMap Subtype.val (fun _ _ h => h) chain
  · simpa only [real,List.length_map] using size
  · intro x hx
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
    exact x'.property
  · change (order.map Subtype.val).head?=some u
    rw [List.head?_map,first]
    rfl
  · change (order.map Subtype.val).getLast?=some v
    rw [List.getLast?_map,last]
    rfl

theorem band_caps {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+780*m)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length) :
    IndependenceBound (Strong vertices colour c 240) family 2 ∧
      IndependenceBound (Strong vertices colour c (m+1)) family 14 := by
  have bounds := band_independence m lower upper vertices family colour c band cutOrder
  constructor
  · intro xs subset distinct independent
    apply bounds.2 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩
  · intro xs subset distinct independent
    apply bounds.1 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩

theorem exists_order_budget238 {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+780*m)
    (cutOrder : LowerCoupledProfiles701.cutSum m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 240) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Chain (Strong vertices colour c 240) order ∧ order.length=m ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 238 := by
  obtain ⟨initial,initialDistinct,initialChain,size,subset,first,last⟩ :=
    exists_exact_order m lower upper vertices family colour c distinct enough
      band cutOrder connected u v hu hv different
  have symmetric (threshold : Nat) : ∀ {x y},
      Strong vertices colour c threshold x y → Strong vertices colour c threshold y x := by
    intro x y h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c x y]; exact h.2⟩
  have irrefl : ∀ x,¬ Strong vertices colour c (m+1) x x := fun _ h => h.1 rfl
  have allowed : ∀ {x y},Strong vertices colour c (m+1) x y → Strong vertices colour c 240 x y := by
    intro x y h
    exact ⟨h.1,Nat.le_trans (by omega) h.2⟩
  have caps := band_caps m lower upper vertices family colour c band cutOrder
  have lowCap : IndependenceBound (Strong vertices colour c 240) initial 2 := by
    intro xs inInitial distinct independent
    exact caps.1 xs (List.Subset.trans inInitial subset) distinct independent
  have highCap : IndependenceBound (Strong vertices colour c (m+1)) initial 14 := by
    intro xs inInitial distinct independent
    exact caps.2 xs (List.Subset.trans inInitial subset) distinct independent
  have initialGood : Good (Strong vertices colour c 240) initial u v initial :=
    ⟨List.Perm.refl _,⟨initialDistinct,initialChain⟩,first,last⟩
  obtain ⟨order,good,budget⟩ := WeakTailBound.exists_bounded_order
    (Strong vertices colour c 240) (Strong vertices colour c (m+1))
    (symmetric 240) (symmetric (m+1)) irrefl allowed initial u v ⟨initial,initialGood⟩ 14 lowCap highCap
  rw [triangle_bound_14] at budget
  refine ⟨order,good.2.1.1,good.2.1.2,good.1.length_eq.trans size,?_,good.2.2.1,good.2.2.2,by omega⟩
  intro x hx
  exact subset (good.1.mem_iff.mp hx)

#check strong_path_cover
#print axioms strong_path_cover
#check recruitment_split
#print axioms recruitment_split
#check exists_order_budget238
#print axioms exists_order_budget238
end Erdos556External.LowerBand701
