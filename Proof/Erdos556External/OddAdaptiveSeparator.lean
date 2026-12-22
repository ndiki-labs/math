module
import all Erdos556External.OddAdaptiveTripleCut
import all Erdos556External.OddAdaptiveSmallCuts
import all Erdos556External.SeparatorGeometry
import all Erdos556External.BicycleCyclePair

/-! Christian Hissibini, private. The least adaptive-ramp separator has
two actual components. The same two distinct cut vertices yield one
length-two route each, with distinct endpoints on both sides. -/
namespace Erdos556External.OddAdaptiveSeparator

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open SeparatorGeometry (ComponentPath)
open SeparatorGeometry (Contact)
open LayerRoutes Erdos556.OddWindows ActualOddBase
set_option autoImplicit false

def ExcludesThree {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3} (K : Core m C colour symmetric blue) : Prop :=
  ∀ (D : Set {v : Fin (8*m+1) // v∈K.vertices}),D.ncard≤30 →
    ∀ a b c : ((coreGraph K).induce Dᶜ).ConnectedComponent,a≠b → a≠c → b≠c → False

/-- Every supplied true component of order exceeding one remains connected
after removing at most one of its vertices, in the presence of a second side. -/
theorem side_connected {m C : Nat}
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m C colour symmetric blue) (exclusion : ExcludesThree K)
    (D : Set {v : Fin (8*m+1) // v∈K.vertices}) (small : D.ncard≤29)
    (C E : ((coreGraph K).induce Dᶜ).ConnectedComponent) (different : C≠E)
    (nontrivial : 2≤Nat.card C) (Q : Set C) (few : Q.ncard≤1) :
    (C.toSimpleGraph.induce Qᶜ).Connected := by
  apply SeparatorGeometry.component_of_side (coreGraph K) D C E different Q (by omega)
  intro S size a b c ab ac bc
  exact exclusion S (by omega) a b c ab ac bc

/-- The minimum deletion set and the two actual connected components.
The order fields use true component vertex types. -/
structure FirstSeparator {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m C colour symmetric blue) where
  removed : Set {v : Fin (8*m+1) // v∈K.vertices}
  few : removed.ncard≤29
  atLeastTwo : 2≤removed.ncard
  minimal : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},
    D.ncard<removed.ncard → ((coreGraph K).induce Dᶜ).Connected
  A : ((coreGraph K).induce removedᶜ).ConnectedComponent
  B : ((coreGraph K).induce removedᶜ).ConnectedComponent
  distinct : A≠B
  ordered : Nat.card A≤Nat.card B
  exhaustive : ∀ v : ↥(removedᶜ), v∈A.supp ∨ v∈B.supp
  mass : Nat.card A+Nat.card B+removed.ncard=K.vertices.length
  aDegree : ∀ v : A,(K.vertices.length+3)/4+(C+1)≤
    ((@TwoPathExtension.degree A (Fintype.ofFinite A) A.toSimpleGraph.Adj v))+removed.ncard
  bDegree : ∀ v : B,(K.vertices.length+3)/4+(C+1)≤
    ((@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj v))+removed.ncard
  aOrder : (K.vertices.length+3)/4+(C+1)+1≤Nat.card A+removed.ncard
  bOrder : (K.vertices.length+3)/4+(C+1)+1≤Nat.card B+removed.ncard
  bConnected : ∀ Q : Set B,Q.ncard≤1 → (B.toSimpleGraph.induce Qᶜ).Connected



/-- Recruit the first true cut from r75. Both sides are actual components,
and the larger one remains connected after deleting any one of its vertices. -/
theorem minimum_cut_excluding_three {m C : Nat} (large : 87≤m) (offset : 10≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m C colour symmetric blue) (exclusion : ExcludesThree K)
    (small : ∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected) : Nonempty (FirstSeparator K) := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G := coreGraph K
  have witness : ∃ t : Nat,∃ D : Set V,D.ncard=t ∧ t≤29 ∧ ¬(G.induce Dᶜ).Connected := by
    obtain ⟨D,few,cut⟩ := small
    exact ⟨D.ncard,D,rfl,by omega,cut⟩
  obtain ⟨S,count,few,cut⟩ := Nat.find_spec witness
  have cardFew : S.ncard≤29 := by omega
  have minimum : ∀ D : Set V,D.ncard<S.ncard → (G.induce Dᶜ).Connected := by
    intro D short
    by_contra disconnect
    exact Nat.find_min witness (by omega) ⟨D,rfl,by omega,disconnect⟩
  have atLeastTwo : 2≤S.ncard := by
    by_contra! one
    exact cut (OddAdaptiveSmallCuts.connected_after_one large offset room absence K S (by omega))
  let J := G.induce Sᶜ
  have order : Fintype.card V=K.vertices.length :=
    ActualCoreComponents.family_order K.vertices K.distinct
  have left := ActualCoreComponents.complement_order S
  have enough : 0<Fintype.card ↥(Sᶜ) := by have lo := K.lower;omega
  have nonempty : Nonempty ↥(Sᶜ) := Fintype.card_pos_iff.1 enough
  have separated : ∃ x y : ↥(Sᶜ),¬J.Reachable x y := by
    by_contra notSeparated
    apply cut
    refine { preconnected := ?_, nonempty := nonempty }
    intro x y
    by_contra disconnected
    exact notSeparated ⟨x,y,disconnected⟩
  obtain ⟨x,y,separated⟩ := separated
  let leftComponent := J.connectedComponentMk x
  let E := J.connectedComponentMk y
  have different : leftComponent≠E := fun equal => separated (ConnectedComponent.exact equal)
  have arrange : ∃ A B : J.ConnectedComponent,A≠B ∧ Nat.card A≤Nat.card B := by
    by_cases order : Nat.card leftComponent≤Nat.card E
    · exact ⟨leftComponent,E,different,order⟩
    · exact ⟨E,leftComponent,Ne.symm different,by omega⟩
  obtain ⟨A,B,distinct,ordered⟩ := arrange
  have exhaustive (v : ↥(Sᶜ)) : v∈A.supp ∨ v∈B.supp := by
    by_contra! absent
    exact exclusion S (by omega)
      A B (J.connectedComponentMk v) distinct (Ne.symm absent.1) (Ne.symm absent.2)
  let partition : (A⊕B) ≃ ↥(Sᶜ) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v => if placed : v∈A.supp then .inl ⟨v,placed⟩
        else .inr ⟨v,(exhaustive v).resolve_left placed⟩
      left_inv := by
        rintro (a|b)
        · dsimp only [Sum.elim_inl]
          split_ifs with placed
          · rfl
          · exact (placed a.property).elim
        · have outside : b.val∉A.supp := fun yes => distinct (yes.symm.trans b.property)
          dsimp only [Sum.elim_inr]
          split_ifs <;> rfl
      right_inv := by
        intro v
        dsimp only
        split_ifs <;> rfl }
  have partitionCount := Nat.card_congr partition
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := ↥(Sᶜ))] at partitionCount
  have mass : Nat.card A+Nat.card B+S.ncard=K.vertices.length := by omega
  have coreDegree (v : V) : (K.vertices.length+3)/4+(C+1)≤TwoPathExtension.degree G.Adj v := by
    have same : TwoPathExtension.degree G.Adj v=TwoPathExtension.degree
        ((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric blue)).induce
          {x | x∈K.vertices}).Adj v := Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_degree _ K.vertices K.distinct v]
    exact K.minimum v.val v.property
  have degreeBound (D : J.ConnectedComponent) (v : D) :
      (K.vertices.length+3)/4+(C+1)≤
        @TwoPathExtension.degree D (Fintype.ofFinite D) D.toSimpleGraph.Adj v+S.ncard :=
    (coreDegree v.val.val).trans (SeparatorGeometry.component_degree_bound G S D v)
  have orderBound (D : J.ConnectedComponent) :
      (K.vertices.length+3)/4+(C+1)+1≤Nat.card D+S.ncard := by
    obtain ⟨v⟩ := D.connected_toSimpleGraph.nonempty
    have degrees := degreeBound D v
    have top := SeparatorGeometry.degree_below_order D.toSimpleGraph v
    omega
  have bOrder := orderBound B
  have bigSide : 2≤Nat.card B := by have lo := K.lower;omega
  exact ⟨⟨S,cardFew,atLeastTwo,minimum,A,B,distinct,ordered,exhaustive,mass,degreeBound A,degreeBound B,
    orderBound A,bOrder,side_connected K exclusion S cardFew B A (Ne.symm distinct) bigSide⟩⟩


theorem minimum_cut {m C : Nat} (large : 128≤m) (offset : 15≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m C colour symmetric blue)
    (small : ∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected) : Nonempty (FirstSeparator K) :=
  minimum_cut_excluding_three (by omega) (by omega) room absence K
    (fun D few a b c ab ac bc=>OddAdaptiveTripleCut.no_three_components
      large offset room absence K D few a b c ab ac bc) small

structure TwoShortLinks {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    {K : Core m C colour symmetric blue} (cut : FirstSeparator K) where
  s : cut.removed
  t : cut.removed
  a₁ : cut.A
  a₂ : cut.A
  b₁ : cut.B
  b₂ : cut.B
  cutDistinct : s≠t
  aDistinct : a₁≠a₂
  bDistinct : b₁≠b₂
  firstA : Contact cut.A s a₁
  secondA : Contact cut.A t a₂
  firstB : Contact cut.B s b₁
  secondB : Contact cut.B t b₂

theorem from_minimum_cut {m C : Nat} (large : 87≤m) (offset : 10≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m C colour symmetric blue)
    (cut : FirstSeparator K) : Nonempty (TwoShortLinks cut) := by
  classical
  have aOrder := cut.aOrder
  have bOrder := cut.bOrder
  have few := cut.few
  have h := K.lower
  have aStock : 2≤Nat.card cut.A := by omega
  have bStock : 2≤Nat.card cut.B := by omega
  have cardinal : 1<Nat.card cut.removed := by rw [Nat.card_coe_set_eq];exact cut.atLeastTwo

  have existsDistinct : ∃ s t : cut.removed,s≠t := by
    by_contra! allEqual
    have count := Fintype.card_le_of_injective (fun _ : cut.removed => ()) (fun s t _ => allEqual s t)
    have atMostOne : Fintype.card cut.removed≤1 := by simpa using count
    rw [←Nat.card_eq_fintype_card] at atMostOne
    omega
  have anyLeft := SeparatorGeometry.meets_minimum_cut (coreGraph K) cut.removed
    cut.A cut.B cut.distinct cut.minimal
  have anyRight := SeparatorGeometry.meets_minimum_cut (coreGraph K) cut.removed
    cut.B cut.A (Ne.symm cut.distinct) cut.minimal
  have robust := OddAdaptiveSmallCuts.connected_after_one large offset room absence K
  have avoidLeft := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.A cut.B cut.distinct aStock robust
  have avoidRight := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.B cut.A (Ne.symm cut.distinct) bStock robust
  obtain ⟨s,t,unequal,⟨a₁,a₂,firstA,secondA,aDifferent⟩,⟨b₁,b₂,firstB,secondB,bDifferent⟩⟩ :=
    SeparatorGeometry.pair_on_both_sides (Contact cut.A) (Contact cut.B) existsDistinct
      anyLeft anyRight avoidLeft avoidRight
  exact ⟨⟨s,t,a₁,a₂,b₁,b₂,unequal,aDifferent,bDifferent,firstA,secondA,firstB,secondB⟩⟩


theorem closes_cycle {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m C colour symmetric blue) (cut : FirstSeparator K) (links : TwoShortLinks cut)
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
    links.firstA (SimpleGraph.Adj.symm links.secondA)
  obtain ⟨backward⟩ := attach_two_ends Q t s tFreshQ sFreshQ (Ne.symm different)
    links.secondB (SimpleGraph.Adj.symm links.firstB)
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


#print axioms minimum_cut
#print axioms from_minimum_cut
#print axioms closes_cycle

end Erdos556External.OddAdaptiveSeparator
