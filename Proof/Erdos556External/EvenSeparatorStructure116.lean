module
import all Erdos556External.EvenThreeComponentCut116
import all Erdos556External.EvenCutAtMostOne116
import all Erdos556External.EvenRelaxedReduction116
import all Erdos556External.SeparatorGeometry

/-! Christian Hissibini. Keep the separator and both sides in the
actual coloured core. When one more vertex is removed from either
side, a walk in the larger graph would restrict to the same side. -/
namespace Erdos556External.EvenSeparatorStructure116

open SimpleGraph
set_option autoImplicit false
universe u

open Erdos556 RamseyC9 EvenRelaxedCore116

/-- Every supplied true component of order exceeding one remains connected
after removing at most one of its vertices, in the presence of a second side. -/
theorem side_connected {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*k) colour) (K : Core k colour symmetric blue)
    (D : Set {v : Fin (8*k-3) // v∈K.vertices}) (small : D.ncard≤25)
    (C E : ((coreGraph K).induce Dᶜ).ConnectedComponent) (different : C≠E)
    (nontrivial : 2≤Nat.card C) (Q : Set C) (few : Q.ncard≤1) :
    (C.toSimpleGraph.induce Qᶜ).Connected := by
  apply SeparatorGeometry.component_of_side (coreGraph K) D C E different Q (by omega)
  intro S size a b c ab ac bc
  exact EvenThreeComponentCut116.no_three_components large absence K S (by omega) a b c ab ac bc

/-- The minimum deletion set and the two actual connected components.
The order fields use true component vertex types. -/
structure FirstSeparator {k : Nat} {colour : Erdos556.EdgeColouring (8*k-3)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) where
  removed : Set {v : Fin (8*k-3) // v∈K.vertices}
  few : removed.ncard≤25
  atLeastTwo : 2≤removed.ncard
  minimal : ∀ D : Set {v : Fin (8*k-3) // v∈K.vertices},
    D.ncard<removed.ncard → ((coreGraph K).induce Dᶜ).Connected
  A : ((coreGraph K).induce removedᶜ).ConnectedComponent
  B : ((coreGraph K).induce removedᶜ).ConnectedComponent
  distinct : A≠B
  ordered : Nat.card A≤Nat.card B
  exhaustive : ∀ v : ↥(removedᶜ), v∈A.supp ∨ v∈B.supp
  mass : Nat.card A+Nat.card B+removed.ncard=K.vertices.length
  aDegree : ∀ v : A,(K.vertices.length+1)/4+(offset k+1)≤
    ((@TwoPathExtension.degree A (Fintype.ofFinite A) A.toSimpleGraph.Adj v))+removed.ncard
  bDegree : ∀ v : B,(K.vertices.length+1)/4+(offset k+1)≤
    ((@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj v))+removed.ncard
  aOrder : (K.vertices.length+1)/4+(offset k+1)+1≤Nat.card A+removed.ncard
  bOrder : (K.vertices.length+1)/4+(offset k+1)+1≤Nat.card B+removed.ncard
  bConnected : ∀ Q : Set B,Q.ncard≤1 → (B.toSimpleGraph.induce Qᶜ).Connected

/-- Recruit the first true cut from r75. Both sides are actual components,
and the larger one remains connected after deleting any one of its vertices. -/
theorem minimum_cut {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*k) colour) (K : Core k colour symmetric blue)
    (small : EvenRelaxedReduction116.SmallCut K) : Nonempty (FirstSeparator K) := by
  classical
  let V := {v : Fin (8*k-3) // v∈K.vertices}
  let G := coreGraph K
  have witness : ∃ t : Nat,∃ D : Set V,D.ncard=t ∧ t≤25 ∧ ¬(G.induce Dᶜ).Connected := by
    obtain ⟨D,few,cut⟩ := small
    exact ⟨D.ncard,D,rfl,by omega,cut⟩
  let size := Nat.find witness
  obtain ⟨S,count,few,cut⟩ : ∃ D : Set V,D.ncard=size ∧ size≤25 ∧ ¬(G.induce Dᶜ).Connected :=
    Nat.find_spec witness
  have cardFew : S.ncard≤25 := by omega
  have minimum : ∀ D : Set V,D.ncard<S.ncard → (G.induce Dᶜ).Connected := by
    intro D short
    by_contra disconnect
    exact Nat.find_min witness (by change D.ncard<size;omega) ⟨D,rfl,by omega,disconnect⟩
  have atLeastTwo : 2≤S.ncard := by
    by_contra! one
    exact cut (EvenCutAtMostOne116.connected_after_small_removal large absence K S (by omega))
  let J := G.induce Sᶜ
  have order : Fintype.card V=K.vertices.length :=
    ActualCoreComponents.family_order K.vertices K.distinct
  have left : Fintype.card ↥(Sᶜ)+S.ncard=Fintype.card V := by
    have standard : Nat.card ↥(Sᶜ)+S.ncard=Nat.card V := by
      simpa only [←Nat.card_eq_fintype_card] using ActualCoreComponents.complement_order S
    simpa only [Nat.card_eq_fintype_card] using standard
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
  let C := J.connectedComponentMk x
  let E := J.connectedComponentMk y
  have different : C≠E := fun equal => separated (ConnectedComponent.exact equal)
  have arrange : ∃ A B : J.ConnectedComponent,A≠B ∧ Nat.card A≤Nat.card B := by
    by_cases order : Nat.card C≤Nat.card E
    · exact ⟨C,E,different,order⟩
    · exact ⟨E,C,Ne.symm different,by omega⟩
  obtain ⟨A,B,distinct,ordered⟩ := arrange
  have exhaustive (v : ↥(Sᶜ)) : v∈A.supp ∨ v∈B.supp := by
    by_contra! absent
    exact EvenThreeComponentCut116.no_three_components large absence K S (by omega : S.ncard≤26)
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
  have degreeBound (C : J.ConnectedComponent) (v : C) :
      (K.vertices.length+1)/4+(offset k+1)≤
        @TwoPathExtension.degree C (Fintype.ofFinite C) C.toSimpleGraph.Adj v+S.ncard :=
    (core_degree K v.val.val).trans (SeparatorGeometry.component_degree_bound G S C v)
  have orderBound (C : J.ConnectedComponent) :
      (K.vertices.length+1)/4+(offset k+1)+1≤Nat.card C+S.ncard := by
    obtain ⟨v⟩ := C.connected_toSimpleGraph.nonempty
    have degrees := degreeBound C v
    have top := SeparatorGeometry.degree_below_order C.toSimpleGraph v
    omega
  have bOrder := orderBound B
  have bigSide : 2≤Nat.card B := by have lo := K.lower;omega
  exact ⟨⟨S,cardFew,atLeastTwo,minimum,A,B,distinct,ordered,exhaustive,mass,degreeBound A,degreeBound B,
    orderBound A,bOrder,side_connected large absence K S cardFew B A (Ne.symm distinct) bigSide⟩⟩

#check side_connected
#print axioms side_connected
#check minimum_cut
#print axioms minimum_cut

end Erdos556External.EvenSeparatorStructure116
