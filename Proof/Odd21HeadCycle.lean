module
import all Odd21HeadGeometry
import all Erdos556External.ActualFamilyEdgeCount

/-! List the actual components of the first cut, recover the left
missing-edge budget, and glue its prescribed paths to the two links. -/
namespace Erdos556External.Odd21HeadCycle

open Erdos556 RamseyC9 SimpleGraph Odd21Ramp Odd21HeadGeometry
open SeparatorGeometry (ComponentPath)
open ActualOddBase LayerRoutes
set_option autoImplicit false

structure Partition {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (colourGraph colour sym c)} (cut : FirstSeparator K) where
  left : List (Fin (8*m+1))
  removed : List (Fin (8*m+1))
  right : List (Fin (8*m+1))
  cover : (left++removed++right).Perm K.vertices
  left_size : left.length=Nat.card cut.A
  removed_size : removed.length=cut.removed.ncard
  right_size : right.length=Nat.card cut.B
  left_member : ∀ x,x∈left ↔ ∃ v : cut.A,v.val.val.val=x
  noCross : ∀ x∈left,∀ y∈right,¬(colourGraph colour sym c).Adj x y

theorem partition {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (colourGraph colour sym c)} (cut : FirstSeparator K) : Nonempty (Partition cut) := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let S := cut.removed
  let : Fintype cut.A := Fintype.ofFinite cut.A
  let : Fintype cut.B := Fintype.ofFinite cut.B
  let : Fintype S := Fintype.ofFinite S
  let a := Fintype.equivFin cut.A
  let b := Fintype.equivFin cut.B
  let s := Fintype.equivFin S
  let p (i : Fin (Fintype.card cut.A)) : Fin (8*m+1) := (a.symm i).val.val.val
  let q (i : Fin (Fintype.card cut.B)) : Fin (8*m+1) := (b.symm i).val.val.val
  let r (i : Fin (Fintype.card S)) : Fin (8*m+1) := (s.symm i).val.val
  let U := List.ofFn p
  let W := List.ofFn q
  let R := List.ofFn r
  have uND : U.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    a.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  have wND : W.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    b.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  have rND : R.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    s.symm.injective (Subtype.ext (Subtype.ext same)))
  have leftRight (x : Fin (8*m+1)) (u : x∈U) (y : Fin (8*m+1)) (w : y∈W) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp w
    intro same
    have sameVertex : (a.symm i).val=(b.symm j).val := Subtype.ext (Subtype.ext same)
    exact cut.distinct ((sameVertex ▸ (a.symm i).property).symm.trans (b.symm j).property)
  have leftRemoved {x y : Fin (8*m+1)} (u : x∈U) (rIn : y∈R) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp rIn
    intro same
    have sameVertex : (a.symm i).val.val=(s.symm j).val := Subtype.ext same
    exact (a.symm i).val.property (sameVertex.symm ▸ (s.symm j).property)
  have removedRight {x y : Fin (8*m+1)} (rIn : x∈R) (w : y∈W) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rIn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp w
    intro same
    have sameVertex : (s.symm i).val=(b.symm j).val.val := Subtype.ext same
    exact (b.symm j).val.property (sameVertex ▸ (s.symm i).property)
  have distinct : (U++R++W).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨uND,rND,fun _ u _ rIn=>leftRemoved u rIn⟩,
      wND,?_⟩
    intro x hx y hy
    exact (List.mem_append.mp hx).elim (fun u=>leftRight x u y hy) (fun rIn=>removedRight rIn hy)
  have cover : (U++R++W).Perm K.vertices := by
    apply (List.perm_ext_iff_of_nodup distinct K.distinct).mpr
    intro x
    constructor
    · intro inside
      rcases List.mem_append.mp inside with first | w
      · rcases List.mem_append.mp first with u | rIn
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
          exact (a.symm i).val.val.property
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rIn
          exact (s.symm i).val.property
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
        exact (b.symm i).val.val.property
    intro inside
    let v : V := ⟨x,inside⟩
    by_cases inS : v∈S
    · have rIn : x∈R := List.mem_ofFn.mpr ⟨s ⟨v,inS⟩,by simp [r,v]⟩
      exact List.mem_append_left _ (List.mem_append_right _ rIn)
    rcases cut.exhaustive ⟨v,inS⟩ with inA | inB
    · have u : x∈U := List.mem_ofFn.mpr ⟨a ⟨⟨v,inS⟩,inA⟩,by simp [p,v]⟩
      exact List.mem_append_left _ (List.mem_append_left _ u)
    · have w : x∈W := List.mem_ofFn.mpr ⟨b ⟨⟨v,inS⟩,inB⟩,by simp [q,v]⟩
      exact List.mem_append_right _ w
  refine ⟨⟨U,R,W,cover,?_,?_,?_,?_,?_⟩⟩
  · simp only [U,List.length_ofFn,Fintype.card_eq_nat_card]
  · simp only [R,List.length_ofFn,Set.fintypeCard_eq_ncard]
    rfl
  · simp only [W,List.length_ofFn,Fintype.card_eq_nat_card]
  · intro v
    constructor
    · intro inside
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inside
      exact ⟨a.symm i,rfl⟩
    · rintro ⟨x,rfl⟩
      exact List.mem_ofFn.mpr ⟨a x,by simp [p]⟩
  intro x hx y hy edge
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  have stored : ((coreGraph K).induce Sᶜ).Adj (a.symm i).val (b.symm j).val := edge
  exact cut.distinct ((a.symm i).property.symm.trans
    ((ConnectedComponent.connectedComponentMk_eq_of_adj stored).trans (b.symm j).property))

theorem budgets {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (colourGraph colour sym c)} (cut : FirstSeparator K) [Fintype cut.A]
    (later : 4*m+1≤K.vertices.length) (top : K.vertices.length≤4*m+2) :
    let s := K.vertices.length
    let t := cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    ¬(ceiling m (a+t)+ceiling m (z+t)≤
        ceiling m s+max (Odd21HeadNumbers.credit m t (a+t)) (Odd21HeadNumbers.credit m t (z+t))) ∧
    cut.A.toSimpleGraphᶜ.edgeSet.ncard+ceiling m s+1≤Odd21HeadCuts.smallSideBase m t a z := by
  dsimp only
  classical
  let G := colourGraph colour sym c
  let a := Nat.card cut.A
  let H := cut.A.toSimpleGraph
  obtain ⟨P⟩ := partition cut
  let L := P.left
  let R := P.removed++P.right
  let W := P.left++P.removed
  have lSize : L.length=a := P.left_size
  have rSize : R.length=Nat.card cut.B+cut.removed.ncard := by
    simp only [R,List.length_append,P.right_size,P.removed_size,Nat.add_comm]
  have wSize : W.length=a+cut.removed.ncard := by
    simp only [W,List.length_append,P.left_size,P.removed_size,a]
  have full := P.cover.nodup_iff.mpr K.distinct
  have reassoc : (L++R).Nodup := by simpa only [L,R,List.append_assoc] using full
  have lOnce : L.Nodup := (List.nodup_append.mp reassoc).1
  have absoluteLimit := Odd21HeadRows.headLimit_le m K.vertices.length
  let Q : Odd21HeadCuts.Cut G K.vertices := {
    removed := P.removed
    left := L
    right := P.right
    few := by
      rw [P.removed_size]
      exact cut.few.trans_le (absoluteLimit.trans (by decide))
    cover := P.cover
    first := by
      intro hempty
      have order := cut.aOrder
      have few := cut.few
      have stock := Odd21HeadCuts.degree_floor lo hi later top
      have card := P.left_size
      change P.left=[] at hempty
      rw [hempty,List.length_nil] at card
      omega
    last := by
      intro hempty
      have order := cut.bOrder
      have few := cut.few
      have stock := Odd21HeadCuts.degree_floor lo hi later top
      have card := P.right_size
      rw [hempty,List.length_nil] at card
      omega
    separated := P.noCross
  }
  have result := Odd21HeadCuts.edge_budgets colour sym c K Q
  obtain ⟨unpaid,missing⟩ := result
  change ¬(ceiling m W.length+ceiling m R.length≤_+max
    (Odd21HeadNumbers.credit m P.removed.length W.length) (Odd21HeadNumbers.credit m P.removed.length R.length)) at unpaid
  rw [wSize,rSize,P.removed_size] at unpaid
  let E : cut.A ≃ {x : Fin (8*m+1) // x∈L} := Equiv.ofBijective
    (fun x=>⟨x.val.val.val,(P.left_member _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ same=>Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun v : {x : Fin (8*m+1) // x∈L} => v.val) same))),
      fun x=>by
        obtain ⟨u,same⟩ := (P.left_member _).mp x.property
        exact ⟨u,Subtype.ext same⟩⟩
  let J := (InitialCoreConnectivity.actualGraph G).induce {x | x∈L}
  let iso : H ≃g J := ⟨E,by intro x y;rfl⟩
  have edges := Fintype.card_congr iso.mapEdgeSet
  rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at edges
  have lCount : H.edgeFinset.card=G.edgeCountIn L :=
    edges.trans (ActualFamilyEdgeCount.eq_edgeCountIn G L lOnce)
  have split := Finset.card_union_add_card_inter H.edgeFinset Hᶜ.edgeFinset
  rw [←SimpleGraph.edgeFinset_sup,←SimpleGraph.edgeFinset_inf] at split
  simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at split
  have capAll : (⊤ : SimpleGraph cut.A).edgeSet.ncard=Nat.choose (Fintype.card cut.A) 2 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have zero : (⊥ : SimpleGraph cut.A).edgeSet.ncard=0 := by simp
  rw [capAll,zero,Nat.add_zero] at split
  have countParts : Nat.choose a 2=H.edgeFinset.card+Hᶜ.edgeFinset.card := by
    rw [←Nat.card_eq_fintype_card] at split
    simpa only [a,←Set.ncard_coe_finset,coe_edgeFinset] using split
  rw [lCount] at countParts
  have missingEq : Hᶜ.edgeSet.ncard=Nat.choose a 2-G.edgeCountIn L := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset]
    omega
  change (Nat.choose L.length 2-G.edgeCountIn L)+ceiling m K.vertices.length+1≤
    Odd21HeadCuts.smallSideBase m P.removed.length L.length P.right.length at missing
  rw [lSize,←missingEq,P.removed_size,P.right_size] at missing
  exact ⟨unpaid,missing⟩

theorem closes_cycle {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m (colourGraph colour symmetric blue)) (cut : FirstSeparator K) (links : TwoShortLinks cut)
    {a b : Nat} (p : ComponentPath cut.A.toSimpleGraph a links.a₁ links.a₂)
    (q : ComponentPath cut.B.toSimpleGraph b links.b₂ links.b₁)
    (exactLength : a+b+4=2*m+1) : MonochromaticCycle (2*m+1) colour := by
  classical
  let W := {v : Fin (8*m+1) // v∈K.vertices}
  let G := coreGraph K
  let H := labelled G
  let e := Fintype.equivFin W
  let s : W := links.s.val
  let t : W := links.t.val
  have different : s≠t := fun h => links.cutDistinct (Subtype.ext h)
  let P := SeparatorGeometry.componentRoute p
  let Q := SeparatorGeometry.componentRoute q
  have sFreshP : s∉List.ofFn (fun i => (p.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness p h; miss links.s.property
  have tFreshP : t∉List.ofFn (fun i => (p.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness p h; miss links.t.property
  have sFreshQ : s∉List.ofFn (fun i => (q.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness q h; miss links.s.property
  have tFreshQ : t∉List.ofFn (fun i => (q.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness q h; miss links.t.property
  obtain ⟨forward⟩ := attach_two_ends P s t sFreshP tFreshP different
    links.firstA (show G.Adj _ _ from links.secondA).symm
  obtain ⟨backward⟩ := attach_two_ends Q t s tFreshQ sFreshQ (Ne.symm different)
    links.secondB (show G.Adj _ _ from links.firstB).symm
  let first : H.SimplePath (a+2) (e s) (e t) :=
    (BicycleCyclePair.labelledPath G forward.path).reframe
      (congrArg e forward.starts) (congrArg e forward.ends)
  let second : H.SimplePath (b+2) (e t) (e s) :=
    (BicycleCyclePair.labelledPath G backward.path).reframe
      (congrArg e backward.starts) (congrArg e backward.ends)
  have cycle : H.HasCycleLength ((a+2)+(b+2)) := by
    apply H.cycle_of_two_paths first second (by omega) (by omega)
    intro i j beforeI beforeJ collide
    have equal : forward.path.vertex i=backward.path.vertex j := e.injective collide
    have atLeft := forward.inside i
    have atRight := backward.inside j
    rw [←equal] at atRight
    by_cases isS : forward.path.vertex i=s
    · have endB : second.vertex j=e s := congrArg e (equal.symm.trans isS)
      have index := second.injective (endB.trans second.last.symm)
      have val := congrArg Fin.val index
      change j.val=b+2 at val
      omega
    by_cases isT : forward.path.vertex i=t
    · have endA : first.vertex i=e t := congrArg e isT
      have index := first.injective (endA.trans first.last.symm)
      have val := congrArg Fin.val index
      change i.val=a+2 at val
      omega
    have leftList : forward.path.vertex i∈List.ofFn (fun z => (p.path.vertex z).val.val) := by
      simpa only [List.mem_cons,isS,isT,false_or] using atLeft
    have rightList : forward.path.vertex i∈List.ofFn (fun z => (q.path.vertex z).val.val) := by
      simpa only [List.mem_cons,isS,isT,false_or] using atRight
    obtain ⟨_,belongsA⟩ := SeparatorGeometry.side_witness p leftList
    obtain ⟨_,belongsB⟩ := SeparatorGeometry.side_witness q rightList
    exact cut.distinct (belongsA.symm.trans belongsB)
  rw [show (a+2)+(b+2)=2*m+1 by omega] at cycle
  obtain ⟨v,once,rim⟩ := cycle
  refine ⟨fun i => (e.symm (v i)).val,?_,blue,?_⟩
  · intro i j same
    exact once (e.symm.injective (Subtype.ext same))
  · intro i
    exact (rim i).2


#print axioms partition
#print axioms budgets
#print axioms closes_cycle
end Erdos556External.Odd21HeadCycle
