module
import all Erdos556External.CoupledIncidence291

/-! Private R70 necessary real low-band graph structure, Christian Hissibini.
Source r85 coupled recruitment: adaptive rho,b0,q from the SAME m,p,
with the full real cut order. Derive pair recruitment, separation,
independence, exact prescribed order and its weak-tail budget. All
numerical premises are explicit; their finite coverage is still OPEN.
Consumers CoupledLowCaps291 and CoupledOrder291 -> CoupledOddBand291.
-/
namespace Erdos556External.CoupledBand291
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

structure Valid (m rho b0 t q n : Nat) : Prop where
  large : 218≤m
  bBound : b0+1≤85
  tBound : t≤42
  room : t+1≤b0+1
  pairMargin : 1000*chooseCount (b0+1) 2*m+rho*t*(b0+1)*m<500*t*(b0+1-t-1)*n
  threeMargin : 6*rho*m+6000*q<1000*n
  internalMargin : 6*rho*m+4000*q+2000*(m+7)<1000*n
  qSmall : q≤m
  weakBudget : triangleBound b0≤q-1

theorem pair_in_three (anchors : List A) (adj : V → A → Bool) (ws : List V) (m rho q : Nat)
    (distinct : ws.Nodup) (size : ws.length=3)
    (band : ∀ w∈ws,1000*anchors.length≤2000*degree anchors adj w+2*rho*m)
    (margin : 6*rho*m+6000*q<1000*anchors.length) :
    ∃ x∈ws,∃ y∈ws,x≠y ∧ q+1≤codegree anchors adj x y := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ x∈ws,∀ y∈ws,x≠y → codegree anchors adj x y≤q := by
    intro x hx y hy different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨x,hx,y,hy,different,by omega⟩
  have upper := common_sum_upper anchors adj ws distinct q small
  have count : chooseCount 3 2=3 := by decide
  rw [size,count] at upper
  have total := CoupledIncidence291.band_sum anchors adj ws m rho band
  rw [size] at total
  rw [show 2*rho*3*m=6*rho*m by ring] at total
  have lower := aggregate_from_linear anchors adj ws 1 1 (fun j hj => by
    simpa only [Nat.one_mul] using linear_3 j (by omega))
  rw [← row_sum_swap] at lower
  omega

theorem band_independence {N : Nat} (m rho b0 t q : Nat)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ w∈witnesses,1000*vertices.length≤2000*(neighbours vertices colour c w).length+2*rho*m)
    (profile : Valid m rho b0 t q vertices.length) :
    (∀ xs : List (Fin N),xs⊆witnesses → xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → ¬(m+1≤(common vertices colour c x y).length)) → xs.length≤b0) ∧
    (∀ xs : List (Fin N),xs⊆witnesses → xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → ¬(q+1≤(common vertices colour c x y).length)) → xs.length≤2) := by
  let adj := fun w x => decide (colour w x=c)
  constructor
  · exact CoupledIncidence291.independence vertices adj witnesses m rho b0 t
      profile.bBound profile.tBound profile.room band profile.pairMargin
  · apply independence_of_local_pairs (fun x y => q+1≤codegree vertices adj x y) witnesses 2
    intro ys subset distinct size
    exact pair_in_three vertices adj ys m rho q distinct size (fun w hw => band w (subset hw)) profile.threeMargin

theorem triple_codegree_bound {A : Type u} {V : Type v}
    (vertices : List A) (adj : V → A → Bool) (m rho : Nat)
    (u v w : V)
    (du : 1000*vertices.length ≤ 2000*degree vertices adj u+2*rho*m)
    (dv : 1000*vertices.length ≤ 2000*degree vertices adj v+2*rho*m)
    (dw : 1000*vertices.length ≤ 2000*degree vertices adj w+2*rho*m) :
    1000*vertices.length ≤ 2000*(codegree vertices adj u v+
      codegree vertices adj u w+codegree vertices adj v w)+6*rho*m := by
  have band : ∀ x ∈ [u,v,w], 1000*vertices.length ≤ 2000*degree vertices adj x+2*rho*m := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact du
    · exact dv
    · exact dw
  have total := CoupledIncidence291.band_sum vertices adj [u,v,w] m rho band
  have lower := aggregate_from_linear vertices adj [u,v,w] 1 1 (fun j hj => by
    have h := linear_3 j (by simpa using hj)
    simpa using h)
  rw [← row_sum_swap] at lower
  simp only [pairs, cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Nat.add_zero] at total lower
  rw [show 2*rho*(0+1+1+1)*m=6*rho*m by ring] at total
  omega

theorem internal_codegree {N : Nat} (m rho b0 t q : Nat)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (u v w : Fin N)
    (du : 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+2*rho*m)
    (dv : 1000*vertices.length ≤ 2000*(neighbours vertices colour c v).length+2*rho*m)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour c w).length+2*rho*m)
    (uw : (common vertices colour c u w).length ≤ q)
    (vw : (common vertices colour c v w).length ≤ q)
    (profile : Valid m rho b0 t q vertices.length) :
    m+8 ≤ (common vertices colour c u v).length := by
  have margin := profile.internalMargin
  have bound := triple_codegree_bound vertices (fun u x => decide (colour u x=c)) m rho u v w du dv dw
  change 1000*vertices.length ≤ 2000*((common vertices colour c u v).length+
    (common vertices colour c u w).length+(common vertices colour c v w).length)+6*rho*m at bound
  omega

theorem opposite_codegree {N : Nat} (m rho b0 t q : Nat)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutV : ∀ x ∈ vertices, colour v x=red ∨ colour v x=green)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour green w).length+2*rho*m)
    (uw : (common vertices colour green u w).length ≤ q)
    (vw : (common vertices colour green v w).length ≤ q)
    (profile : Valid m rho b0 t q vertices.length) :
    m+8 ≤ (common vertices colour red u v).length := by
  have bound := SeparatedBand798.opposite_common_count vertices colour red green u v w cutU cutV
  have margin := profile.internalMargin
  have rhoSmall := Nat.mul_le_mul_right m (Nat.mul_le_mul_right rho (by decide : 2≤6))
  omega

theorem separated_both_colours {N : Nat} (m rho b0 t q : Nat)
    (vertices left right : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (a b : Fin N) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (band : ∀ u ∈ left++right, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+2*rho*m)
    (cut : ∀ u ∈ left++right, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (smallCross : ∀ u ∈ left, ∀ v ∈ right, (common vertices colour green u v).length ≤ q)
    (profile : Valid m rho b0 t q vertices.length) :
    (∀ u ∈ left, ∀ v ∈ left,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) ∧
    (∀ u ∈ right, ∀ v ∈ right,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) := by
  have build (u v w : Fin N)
      (hu : u ∈ left++right) (hv : v ∈ left++right) (hw : w ∈ left++right)
      (uw : (common vertices colour green u w).length ≤ q)
      (vw : (common vertices colour green v w).length ≤ q) :
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length := by
    exact ⟨internal_codegree m rho b0 t q vertices colour green u v w
      (band u hu) (band v hv) (band w hw) uw vw profile,
      opposite_codegree m rho b0 t q vertices colour red green u v w
        (cut u hu) (cut v hv) (band w hw) uw vw profile⟩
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

theorem recruitment_split {N : Nat} (m rho b0 t q : Nat)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (distinct : family.Nodup) (size : family.length=m+5)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+2*rho*m)
    (cut : ∀ u ∈ family, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (profile : Valid m rho b0 t q vertices.length) :
    ThreeConnected (Strong vertices colour green (q+1)) family ∨
      ∃ removed left right : List (Fin N),
        Separation (Strong vertices colour green (q+1)) family removed left right ∧
        m+3 ≤ left.length+right.length ∧
        (∀ u ∈ left, ∀ v ∈ left,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) ∧
        (∀ u ∈ right, ∀ v ∈ right,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) := by
  classical
  by_cases connected : ThreeConnected (Strong vertices colour green (q+1)) family
  · exact Or.inl connected
  · have cardinal : 4 ≤ family.length := by omega
    have found : ∃ removed left right, Separation (Strong vertices colour green (q+1)) family removed left right := by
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
        (common vertices colour green u v).length ≤ q := by
      intro u hu v hv
      apply Nat.le_of_not_lt
      intro many
      exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv, by omega⟩
    let a := left.head sep.2.2.1
    let b := right.head sep.2.2.2.1
    have internal := separated_both_colours m rho b0 t q vertices left right colour
      red green a b (List.head_mem _) (List.head_mem _) (fun u hu => band u (inFamily hu))
      (fun u hu => cut u (inFamily hu)) smallCross profile
    have count := sep.2.1.length_eq
    simp only [List.length_append] at count
    exact Or.inr ⟨removed, left, right, sep, by have removedFew := sep.1; omega, internal⟩

theorem independenceTwo {N : Nat} (m rho b0 t q : Nat)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+2*rho*m)
    (profile : Valid m rho b0 t q vertices.length) :
    ∀ S : Set {v : Fin N // v ∈ family},
      ((codegreeGraph vertices colour c (q+1)).induce {v | v ∈ family}).IsIndepSet S → S.ncard ≤ 2 := by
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
  have noEdges : ∀ u ∈ ys, ∀ v ∈ ys, u ≠ v → ¬ ((q+1) ≤ (common vertices colour c u v).length) := by
    intro u hu v hv different large
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    have uS : u' ∈ S := by simpa [xs] using hu'
    have vS : v' ∈ S := by simpa [xs] using hv'
    exact independent uS vS (fun h => different (congrArg Subtype.val h)) ⟨different,large⟩
  have bound := (band_independence m rho b0 t q vertices family colour c band profile).2
    ys subset ysDistinct noEdges
  have count : ys.length=S.ncard := by
    simp only [ys,List.length_map,xs,Finset.length_toList]
    exact (Set.ncard_eq_toFinset_card S).symm
  omega

theorem exists_exact_order {N : Nat} (m rho b0 t q : Nat)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+2*rho*m)
    (profile : Valid m rho b0 t q vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c (q+1)) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Erdos556Splices.Chain (Strong vertices colour c (q+1)) order ∧
      order.length=m ∧ order ⊆ family ∧ order.head?=some u ∧ order.getLast?=some v := by
  classical
  let G := WitnessHamilton798.codegreeGraph vertices colour c (q+1)
  let H : SimpleGraph {v : Fin N // v ∈ family} := G.induce {v | v ∈ family}
  have deletion := FiniteCutBridge.connectedAfterTwo_onFamily G family distinct connected
  have independent := independenceTwo m rho b0 t q vertices family colour c band profile
  have count : Fintype.card {v : Fin N // v ∈ family}=family.length := by
    let equivalence : {v : Fin N // v ∈ family} ≃ {v : Fin N // v ∈ family.toFinset} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    have cardinal := Fintype.card_congr equivalence
    rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct] at cardinal
    exact cardinal
  have enoughCarrier : m ≤ Fintype.card {v : Fin N // v ∈ family} := count.symm ▸ enough
  obtain ⟨order,simple,chain,size,first,last⟩ := PrescribedSuborder.exists_prescribed_order
    (V := {v : Fin N // v ∈ family}) H independent deletion m profile.large enoughCarrier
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

theorem band_caps {N : Nat} (m rho b0 t q : Nat)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+2*rho*m)
    (profile : Valid m rho b0 t q vertices.length) :
    IndependenceBound (Strong vertices colour c (q+1)) family 2 ∧
      IndependenceBound (Strong vertices colour c (m+1)) family b0 := by
  have bounds := band_independence m rho b0 t q vertices family colour c band profile
  constructor
  · intro xs subset distinct independent
    apply bounds.2 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩
  · intro xs subset distinct independent
    apply bounds.1 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩

theorem exists_order_budget {N : Nat} (m rho b0 t q : Nat)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+2*rho*m)
    (profile : Valid m rho b0 t q vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c (q+1)) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Chain (Strong vertices colour c (q+1)) order ∧ order.length=m ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ (q-1) := by
  obtain ⟨initial,initialDistinct,initialChain,size,subset,first,last⟩ :=
    exists_exact_order m rho b0 t q vertices family colour c distinct enough
      band profile connected u v hu hv different
  have symmetric (threshold : Nat) : ∀ {x y},
      Strong vertices colour c threshold x y → Strong vertices colour c threshold y x := by
    intro x y h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c x y]; exact h.2⟩
  have irrefl : ∀ x,¬ Strong vertices colour c (m+1) x x := fun _ h => h.1 rfl
  have allowed : ∀ {x y},Strong vertices colour c (m+1) x y → Strong vertices colour c (q+1) x y := by
    intro x y h
    exact ⟨h.1,Nat.le_trans (Nat.add_le_add_right profile.qSmall 1) h.2⟩
  have caps := band_caps m rho b0 t q vertices family colour c band profile
  have lowCap : IndependenceBound (Strong vertices colour c (q+1)) initial 2 := by
    intro xs inInitial distinct independent
    exact caps.1 xs (List.Subset.trans inInitial subset) distinct independent
  have highCap : IndependenceBound (Strong vertices colour c (m+1)) initial b0 := by
    intro xs inInitial distinct independent
    exact caps.2 xs (List.Subset.trans inInitial subset) distinct independent
  have initialGood : Good (Strong vertices colour c (q+1)) initial u v initial :=
    ⟨List.Perm.refl _,⟨initialDistinct,initialChain⟩,first,last⟩
  obtain ⟨order,good,budget⟩ := WeakTailBound.exists_bounded_order
    (Strong vertices colour c (q+1)) (Strong vertices colour c (m+1))
    (symmetric (q+1)) (symmetric (m+1)) irrefl allowed initial u v ⟨initial,initialGood⟩ b0 lowCap highCap
  refine ⟨order,good.2.1.1,good.2.1.2,good.1.length_eq.trans size,?_,good.2.2.1,good.2.2.2,le_trans budget profile.weakBudget⟩
  intro x hx
  exact subset (good.1.mem_iff.mp hx)


#print axioms recruitment_split
#print axioms exists_order_budget
end Erdos556External.CoupledBand291
