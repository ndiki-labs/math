module
import all Erdos556External.ExtendedCleanedProfile1498

/-! Private necessary R65 low-band spine, Christian Hissibini.
Only the bounded interfaces used by the checked backward slice are
extended. Generic doubles counts, connectivity definitions, prescribed
suborders and weak-tail constructors are reused without copies.
Every degree/codegree is on the same full actual cut. This support
alone does not close LowFamilyCap or a Ramsey branch.
-/
namespace Erdos556External.ExtendedBand1498
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open IncidenceCodegrees IncidenceBands LowBandStructure798 LowBandDichotomy798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open WitnessHamilton798 (codegreeGraph)
open ExactWitnessOrder798 (chainMap)
open scoped Classical
set_option autoImplicit false

theorem strong_path_cover {N : Nat} (m : Nat) (lower : 1323≤m) (upper : m≤1498)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup)
    (majority : ∀ u∈witnesses,vertices.length≤2*(neighbours vertices colour c u).length)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m≤vertices.length) :
    ∃ paths,MinimalPathCover.Cover (fun u v => u≠v ∧ 2*m-witnessOrder m+1≤
      (common vertices colour c u v).length) witnesses paths ∧ paths.length≤64 := by
  have profile := (ExtendedCoupledProfiles1498.valid_profile lower upper).2.1
  have margin : 2080*(2*m-witnessOrder m)<512*vertices.length := by
    have numerical := profile.2.2.2.1
    omega
  exact Erdos556.StrongPathCover.strong_path_cover vertices (fun u x => decide (colour u x=c))
    witnesses distinct (2*m-witnessOrder m) majority margin

theorem band_independence {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ witnesses, 1000*vertices.length ≤
      2000*(CommonNeighbourPools.neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (m+1 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 16) ∧
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (306 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 2) := by
  have profile := (ExtendedCoupledProfiles1498.valid_profile lower upper).2.1
  have margins : 360060*m<63000*vertices.length ∧ 2220*m+1830000<1000*vertices.length := by
    have first := profile.1
    have last := profile.2.1
    constructor <;> omega
  let adj := fun u x => decide (colour u x=c)
  constructor
  · apply independence_of_local_pairs (fun u v => m+1 ≤ codegree vertices adj u v) witnesses 16
    intro ys subset distinct size
    exact strong_pair_17 vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.1
  · apply independence_of_local_pairs (fun u v => 306 ≤ codegree vertices adj u v) witnesses 2
    intro ys subset distinct size
    exact pair_306_in_three vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.2

theorem internal_codegree {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (u v w : Fin N)
    (du : 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+740*m)
    (dv : 1000*vertices.length ≤ 2000*(neighbours vertices colour c v).length+740*m)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour c w).length+740*m)
    (uw : (common vertices colour c u w).length ≤ 305)
    (vw : (common vertices colour c v w).length ≤ 305)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    m+8 ≤ (common vertices colour c u v).length := by
  have profile := (ExtendedCoupledProfiles1498.valid_profile lower upper).2.1
  have margin : 4220*m+1234000<1000*vertices.length := by
    have numerical := profile.2.2.1
    omega
  have bound := triple_codegree_bound vertices (fun u x => decide (colour u x=c)) m u v w du dv dw
  change 1000*vertices.length ≤ 2000*((common vertices colour c u v).length+
    (common vertices colour c u w).length+(common vertices colour c v w).length)+2220*m at bound
  omega

theorem opposite_codegree {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutV : ∀ x ∈ vertices, colour v x=red ∨ colour v x=green)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour green w).length+740*m)
    (uw : (common vertices colour green u w).length ≤ 305)
    (vw : (common vertices colour green v w).length ≤ 305)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    m+8 ≤ (common vertices colour red u v).length := by
  have bound := SeparatedBand798.opposite_common_count vertices colour red green u v w cutU cutV
  have profile := (ExtendedCoupledProfiles1498.valid_profile lower upper).2.1
  have margin : 4220*m+1234000<1000*vertices.length := by
    have numerical := profile.2.2.1
    omega
  omega

theorem separated_both_colours {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices left right : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (a b : Fin N) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (band : ∀ u ∈ left++right, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+740*m)
    (cut : ∀ u ∈ left++right, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (smallCross : ∀ u ∈ left, ∀ v ∈ right, (common vertices colour green u v).length ≤ 305)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    (∀ u ∈ left, ∀ v ∈ left,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) ∧
    (∀ u ∈ right, ∀ v ∈ right,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) := by
  have build (u v w : Fin N)
      (hu : u ∈ left++right) (hv : v ∈ left++right) (hw : w ∈ left++right)
      (uw : (common vertices colour green u w).length ≤ 305)
      (vw : (common vertices colour green v w).length ≤ 305) :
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

theorem recruitment_split {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (distinct : family.Nodup) (size : family.length=m+5)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+740*m)
    (cut : ∀ u ∈ family, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    ThreeConnected (Strong vertices colour green 306) family ∨
      ∃ removed left right : List (Fin N),
        Separation (Strong vertices colour green 306) family removed left right ∧
        m+3 ≤ left.length+right.length ∧
        (∀ u ∈ left, ∀ v ∈ left,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) ∧
        (∀ u ∈ right, ∀ v ∈ right,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) := by
  classical
  by_cases connected : ThreeConnected (Strong vertices colour green 306) family
  · exact Or.inl connected
  · have cardinal : 4 ≤ family.length := by omega
    have found : ∃ removed left right, Separation (Strong vertices colour green 306) family removed left right := by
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
        (common vertices colour green u v).length ≤ 305 := by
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

theorem independenceTwo {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    ∀ S : Set {v : Fin N // v ∈ family},
      ((codegreeGraph vertices colour c 306).induce {v | v ∈ family}).IsIndepSet S → S.ncard ≤ 2 := by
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
  have noEdges : ∀ u ∈ ys, ∀ v ∈ ys, u ≠ v → ¬ (306 ≤ (common vertices colour c u v).length) := by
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

theorem exists_exact_order {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Erdos556Splices.Chain (Strong vertices colour c 306) order ∧
      order.length=m ∧ order ⊆ family ∧ order.head?=some u ∧ order.getLast?=some v := by
  classical
  let G := WitnessHamilton798.codegreeGraph vertices colour c 306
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

theorem band_caps {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length) :
    IndependenceBound (Strong vertices colour c 306) family 2 ∧
      IndependenceBound (Strong vertices colour c (m+1)) family 16 := by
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

theorem exists_order_budget304 {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*ExtendedCoupledProfiles1498.L m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Chain (Strong vertices colour c 306) order ∧ order.length=m ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 304 := by
  obtain ⟨initial,initialDistinct,initialChain,size,subset,first,last⟩ :=
    exists_exact_order m lower upper vertices family colour c distinct enough
      band cutOrder connected u v hu hv different
  have symmetric (threshold : Nat) : ∀ {x y},
      Strong vertices colour c threshold x y → Strong vertices colour c threshold y x := by
    intro x y h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c x y]; exact h.2⟩
  have irrefl : ∀ x,¬ Strong vertices colour c (m+1) x x := fun _ h => h.1 rfl
  have allowed : ∀ {x y},Strong vertices colour c (m+1) x y → Strong vertices colour c 306 x y := by
    intro x y h
    exact ⟨h.1,Nat.le_trans (by omega) h.2⟩
  have caps := band_caps m lower upper vertices family colour c band cutOrder
  have lowCap : IndependenceBound (Strong vertices colour c 306) initial 2 := by
    intro xs inInitial distinct independent
    exact caps.1 xs (List.Subset.trans inInitial subset) distinct independent
  have highCap : IndependenceBound (Strong vertices colour c (m+1)) initial 16 := by
    intro xs inInitial distinct independent
    exact caps.2 xs (List.Subset.trans inInitial subset) distinct independent
  have initialGood : Good (Strong vertices colour c 306) initial u v initial :=
    ⟨List.Perm.refl _,⟨initialDistinct,initialChain⟩,first,last⟩
  obtain ⟨order,good,budget⟩ := WeakTailBound.exists_bounded_order
    (Strong vertices colour c 306) (Strong vertices colour c (m+1))
    (symmetric 306) (symmetric (m+1)) irrefl allowed initial u v ⟨initial,initialGood⟩ 16 lowCap highCap
  rw [triangle_bound_16] at budget
  refine ⟨order,good.2.1.1,good.2.1.2,good.1.length_eq.trans size,?_,good.2.2.1,good.2.2.2,by omega⟩
  intro x hx
  exact subset (good.1.mem_iff.mp hx)

#check strong_path_cover
#print axioms strong_path_cover
#check recruitment_split
#print axioms recruitment_split
#check exists_order_budget304
#print axioms exists_order_budget304
end Erdos556External.ExtendedBand1498
