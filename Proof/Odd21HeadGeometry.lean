module
import all Odd21HeadCuts
import all Erdos556External.SeparatorGeometry

/-! The true head obstruction splits into exactly two actual components.
The same cut budget, checked through 28 deletions, guarantees the
larger component stays connected after deleting two of its vertices. -/
namespace Erdos556External.Odd21HeadGeometry

open Erdos556 RamseyC9 SimpleGraph Odd21Ramp Odd21HeadCuts
open Odd21HeadRows (shoreFloor headLimit headLimit_le)
open ActualCoreComponents
open SeparatorGeometry (ComponentPath Contact)
set_option autoImplicit false

abbrev coreGraph {N m : Nat} {G : Graph N} (K : Core m G) : SimpleGraph {v : Fin N // v∈K.vertices} :=
  (InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}

private def swapMiddleLast {N : Nat} {G : Graph N} {host : List (Fin N)}
    (Q : EvenThreeGroups.Groups G host) : EvenThreeGroups.Groups G host where
  first := Q.first
  middle := Q.last
  last := Q.middle
  removed := Q.removed
  complete := (List.perm_append_comm : (Q.last++Q.middle).Perm (Q.middle++Q.last)).append_left
    (Q.first++Q.removed) |>.trans Q.complete
  first_nonempty := Q.first_nonempty
  middle_nonempty := Q.last_nonempty
  last_nonempty := Q.middle_nonempty
  first_middle := Q.first_last
  first_last := Q.first_middle
  middle_last := fun x hx y hy e => Q.middle_last y hy x hx (G.symmetric e)

private theorem large_first_middle {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2)
    (P : EvenThreeGroups.Groups (colourGraph colour sym c) K.vertices) (few : P.removed.length<18) :
    shoreFloor m K.vertices.length P.removed.length≤(P.first++P.removed).length ∧ shoreFloor m K.vertices.length P.removed.length≤(P.middle++P.removed).length := by
  let G := colourGraph colour sym c
  let A : Cut G K.vertices :=
    ⟨P.removed,P.first,P.middle++P.last,few,P.complete,P.first_nonempty,
      fun h=>P.middle_nonempty (List.append_eq_nil_iff.mp h).1,
      fun u hu v hv=> (List.mem_append.mp hv).elim (P.first_middle u hu v) (P.first_last u hu v)⟩
  let B : Cut G K.vertices :=
    ⟨P.removed,P.middle,P.first++P.last,few,P.middle_cover,P.middle_nonempty,
      fun h=>P.first_nonempty (List.append_eq_nil_iff.mp h).1,
      fun u hu v hv=> (List.mem_append.mp hv).elim
        (fun hit edge=>P.first_middle v hit u hu (G.symmetric edge)) (P.middle_last u hu v)⟩
  exact ⟨(surviving_sides lo hi colour sym c K later top A).1,
    (surviving_sides lo hi colour sym c K later top B).1⟩

theorem no_three_components {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2)
    (removed : Set {v : Fin (8*m+1) // v∈K.vertices}) (few : removed.ncard<18)
    (a b d : ((coreGraph K).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) : False := by
  classical
  let X := K.vertices.attach
  have once : X.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    simpa [X] using K.distinct
  obtain ⟨cut,size⟩ := SeparatorGeometry.recruit (coreGraph K) X once
    (fun v => List.mem_attach _ v) removed a b d ab ad bd
  have cover := cut.cover.map Subtype.val
  simp only [List.map_append,X,List.attach_map_subtype_val] at cover
  let actual : EvenThreeGroups.Groups (colourGraph colour sym c) K.vertices := {
    first := cut.first.map Subtype.val
    middle := cut.middle.map Subtype.val
    last := cut.last.map Subtype.val
    removed := cut.removed.map Subtype.val
    complete := cover
    first_nonempty := fun empty => cut.first_some (List.map_eq_nil_iff.mp empty)
    middle_nonempty := fun empty => cut.middle_some (List.map_eq_nil_iff.mp empty)
    last_nonempty := fun empty => cut.last_some (List.map_eq_nil_iff.mp empty)
    first_middle := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.mp xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.mp yIn
      exact cut.first_middle v vIn w wIn edge
    first_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.mp xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.mp yIn
      exact cut.first_last v vIn w wIn edge
    middle_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.mp xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.mp yIn
      exact cut.middle_last v vIn w wIn edge }
  have small : actual.removed.length<18 := by
    change (cut.removed.map Subtype.val).length<18
    simpa only [List.length_map] using size.trans_lt few
  obtain ⟨A,B⟩ := large_first_middle lo hi absence K later top actual small
  have last : shoreFloor m K.vertices.length actual.removed.length≤(actual.last++actual.removed).length :=
    (large_first_middle lo hi absence K later top (swapMiddleLast actual) small).2
  have allSizes := actual.complete.length_eq
  simp only [List.length_append] at A B last allSizes
  unfold shoreFloor at A B last
  split at A <;> split at B <;> split at last <;> omega

structure FirstSeparator {N m : Nat} {G : Graph N} (K : Core m G) where
  removed : Set {v : Fin N // v∈K.vertices}
  few : removed.ncard<headLimit m K.vertices.length
  atLeastTwo : 2≤removed.ncard
  minimal : ∀ D : Set {v : Fin N // v∈K.vertices},
    D.ncard<removed.ncard → ((coreGraph K).induce Dᶜ).Connected
  A : ((coreGraph K).induce removedᶜ).ConnectedComponent
  B : ((coreGraph K).induce removedᶜ).ConnectedComponent
  distinct : A≠B
  ordered : Nat.card A≤Nat.card B
  exhaustive : ∀ v : ↥(removedᶜ), v∈A.supp ∨ v∈B.supp
  mass : Nat.card A+Nat.card B+removed.ncard=K.vertices.length
  aDegree : ∀ v : A,minimumDegree m K.vertices.length≤
    ((@TwoPathExtension.degree A (Fintype.ofFinite A) A.toSimpleGraph.Adj v))+removed.ncard
  bDegree : ∀ v : B,minimumDegree m K.vertices.length≤
    ((@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj v))+removed.ncard
  aOrder : minimumDegree m K.vertices.length+1≤Nat.card A+removed.ncard
  bOrder : minimumDegree m K.vertices.length+1≤Nat.card B+removed.ncard
  bConnected : ∀ Q : Set B,Q.ncard≤2 → (B.toSimpleGraph.induce Qᶜ).Connected

theorem minimum_cut {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (small : ∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<headLimit m K.vertices.length ∧
      ¬((coreGraph K).induce Dᶜ).Connected) : Nonempty (FirstSeparator K) := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G := coreGraph K
  have witness : ∃ t : Nat,∃ D : Set V,D.ncard=t ∧ t<headLimit m K.vertices.length ∧ ¬(G.induce Dᶜ).Connected := by
    obtain ⟨D,few,cut⟩ := small
    exact ⟨D.ncard,D,rfl,few,cut⟩
  obtain ⟨S,count,few,cut⟩ := Nat.find_spec witness
  have cardFew : S.ncard<headLimit m K.vertices.length := by omega
  have absoluteLimit := headLimit_le m K.vertices.length
  have shortCut : S.ncard<16 := cardFew.trans_le absoluteLimit
  have minimum : ∀ D : Set V,D.ncard<S.ncard → (G.induce Dᶜ).Connected := by
    intro D short
    by_contra disconnect
    exact Nat.find_min witness (by omega) ⟨D,rfl,by omega,disconnect⟩
  have atLeastTwo : 2≤S.ncard := by
    by_contra! one
    exact cut (connected_after_small_cut lo hi colour sym c K later top S (by omega))
  let J := G.induce Sᶜ
  have order : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have left := complement_order S
  have enough : 0<Fintype.card ↥(Sᶜ) := by omega
  have nonempty : Nonempty ↥(Sᶜ) := Fintype.card_pos_iff.mp enough
  have separated : ∃ x y : ↥(Sᶜ),¬J.Reachable x y := by
    by_contra! notSeparated
    apply cut
    exact { preconnected := notSeparated, nonempty := nonempty }
  obtain ⟨x,y,separated⟩ := separated
  let L := J.connectedComponentMk x
  let R := J.connectedComponentMk y
  have different : L≠R := fun equal => separated (ConnectedComponent.exact equal)
  have arrange : ∃ A B : J.ConnectedComponent,A≠B ∧ Nat.card A≤Nat.card B := by
    by_cases order : Nat.card L≤Nat.card R
    · exact ⟨L,R,different,order⟩
    · exact ⟨R,L,Ne.symm different,by omega⟩
  obtain ⟨A,B,distinct,ordered⟩ := arrange
  have exhaustive (v : ↥(Sᶜ)) : v∈A.supp ∨ v∈B.supp := by
    by_contra! absent
    exact no_three_components lo hi absence K later top S (by omega)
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
  let δ := minimumDegree m K.vertices.length
  have coreDegree (v : V) : δ≤TwoPathExtension.degree G.Adj v := by
    have same : TwoPathExtension.degree G.Adj v=TwoPathExtension.degree
        ((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {x | x∈K.vertices}).Adj v := Fintype.card_congr (Equiv.refl _)
    rw [same,family_degree _ K.vertices K.distinct v]
    exact K.minimum later v.val v.property
  have degreeBound (D : J.ConnectedComponent) (v : D) :
      δ≤@TwoPathExtension.degree D (Fintype.ofFinite D) D.toSimpleGraph.Adj v+S.ncard :=
    (coreDegree v.val.val).trans (SeparatorGeometry.component_degree_bound G S D v)
  have orderBound (D : J.ConnectedComponent) : δ+1≤Nat.card D+S.ncard := by
    obtain ⟨v⟩ := D.connected_toSimpleGraph.nonempty
    have degrees := degreeBound D v
    have top := SeparatorGeometry.degree_below_order D.toSimpleGraph v
    omega
  have bOrder := orderBound B
  have positive := degree_floor lo hi later top
  have bigSide : 2<Nat.card B := by dsimp only [δ] at bOrder;omega
  have bConnected (Q : Set B) (few : Q.ncard≤2) : (B.toSimpleGraph.induce Qᶜ).Connected := by
    apply SeparatorGeometry.component_of_side G S B A (Ne.symm distinct) Q (by omega)
    intro removed bound a b c ab ac bc
    exact no_three_components lo hi absence K later top removed (by omega) a b c ab ac bc
  exact ⟨⟨S,cardFew,atLeastTwo,minimum,A,B,distinct,ordered,exhaustive,mass,degreeBound A,degreeBound B,
    orderBound A,bOrder,bConnected⟩⟩

structure TwoShortLinks {N m : Nat} {G : Graph N} {K : Core m G} (cut : FirstSeparator K) where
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

theorem two_links {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (cut : FirstSeparator K) : Nonempty (TwoShortLinks cut) := by
  classical
  have positive := degree_floor lo hi later top
  have aOrder := cut.aOrder
  have bOrder := cut.bOrder
  have few := cut.few
  have shortCut : cut.removed.ncard<16 := few.trans_le (headLimit_le m K.vertices.length)
  have aStock : 2≤Nat.card cut.A := by omega
  have bStock : 2≤Nat.card cut.B := by omega
  have cardinal : 1<Nat.card cut.removed := by rw [Nat.card_coe_set_eq];exact cut.atLeastTwo
  have existsDistinct : ∃ s t : cut.removed,s≠t := by
    by_contra! allEqual
    have count := Fintype.card_le_of_injective (fun _ : cut.removed => ()) (fun s t _ => allEqual s t)
    have atMostOne : Fintype.card cut.removed≤1 := by simpa using count
    rw [←Nat.card_eq_fintype_card] at atMostOne
    omega
  have robust (D : Set {v : Fin (8*m+1) // v∈K.vertices}) (tiny : D.ncard≤1) :
      ((coreGraph K).induce Dᶜ).Connected := by
    exact connected_after_small_cut lo hi colour sym c K later top D (by omega)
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

#print axioms no_three_components
#print axioms minimum_cut
#print axioms two_links
end Erdos556External.Odd21HeadGeometry
