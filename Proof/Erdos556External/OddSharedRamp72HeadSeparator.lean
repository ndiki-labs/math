module
import all Erdos556External.OddAdaptiveSeparator

/-! Christian Hissibini, private. Select the actual minimum cut and
its two disjoint links from the physical connectivity contracts. -/
namespace Erdos556External.OddSharedRamp72HeadSeparator

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open SeparatorGeometry (ComponentPath)
open SeparatorGeometry (Contact)
open LayerRoutes Erdos556.OddWindows ActualOddBase
set_option autoImplicit false

open OddAdaptiveSeparator

theorem minimum_cut {m C : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m C colour symmetric blue) (exclusion : ExcludesThree K)
    (robust : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤1 → ((coreGraph K).induce Dᶜ).Connected)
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
    exact cut (robust S (by omega))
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


theorem two_links {m C : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m C colour symmetric blue)
    (robust : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤1 →
      ((coreGraph K).induce Dᶜ).Connected)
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
  have avoidLeft := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.A cut.B cut.distinct aStock robust
  have avoidRight := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.B cut.A (Ne.symm cut.distinct) bStock robust
  obtain ⟨s,t,unequal,⟨a₁,a₂,firstA,secondA,aDifferent⟩,⟨b₁,b₂,firstB,secondB,bDifferent⟩⟩ :=
    SeparatorGeometry.pair_on_both_sides (Contact cut.A) (Contact cut.B) existsDistinct
      anyLeft anyRight avoidLeft avoidRight
  exact ⟨⟨s,t,a₁,a₂,b₁,b₂,unequal,aDifferent,bDifferent,firstA,secondA,firstB,secondB⟩⟩


#print axioms minimum_cut
#print axioms two_links

end Erdos556External.OddSharedRamp72HeadSeparator
