module
import all Erdos556External.SeparatorGeometry
import Mathlib.Data.Nat.Find

/-! Christian Hissibini. An induced terminal region of a connected
graph avoids the prescribed far root and has only one possible gate.
Minimality of its true interior forces single-deletion connectivity. -/
namespace Erdos556External.RootedEndRegion

open SimpleGraph
set_option autoImplicit false
universe u

structure Region {V : Type u} (G : SimpleGraph V) (far : V) where
  interior : Set V
  gate : V
  nonempty : interior.Nonempty
  gateOut : gate∉interior
  farOut : far∉interior
  boundary : ∀ x∈interior,∀ y,G.Adj x y → y∈interior ∨ y=gate

abbrev Region.territory {V : Type u} {G : SimpleGraph V} {far : V}
    (R : Region G far) : Set V := insert R.gate R.interior

theorem Region.territory_size {V : Type u} [Finite V] {G : SimpleGraph V} {far : V}
    (R : Region G far) : 2≤Nat.card R.territory := by
  obtain ⟨x,there⟩ := R.nonempty
  have neq : R.gate≠x := fun h => R.gateOut (h.symm ▸ there)
  have subset : ({R.gate,x} : Set V)⊆R.territory := by
    intro v hv
    rcases Set.mem_insert_iff.1 hv with rfl|atX
    · exact Set.mem_insert _ _
    have equal := Set.mem_singleton_iff.1 atX
    exact Set.mem_insert_of_mem _ (equal.symm ▸ there)
  simpa only [Set.ncard_pair neq,Nat.card_coe_set_eq] using Set.ncard_le_ncard subset

structure EndRegion {V : Type u} (G : SimpleGraph V) (far : V) extends Region G far where
  robust : ∀ D : Set toRegion.territory,D.ncard≤1 →
    ((G.induce toRegion.territory).induce Dᶜ).Connected

private theorem minimal_robust {V : Type u} [Finite V] {G : SimpleGraph V} {far : V}
    (connected : G.Connected) (R : Region G far)
    (minimal : ∀ T : Region G far,R.interior.ncard≤T.interior.ncard) :
    ∀ D : Set R.territory,D.ncard≤1 → ((G.induce R.territory).induce Dᶜ).Connected := by
  classical
  intro D few
  let H := G.induce R.territory
  let J := H.induce Dᶜ
  let gate : R.territory := ⟨R.gate,Set.mem_insert _ _⟩
  have room : D.ncard<(Set.univ : Set R.territory).ncard := by
    rw [Set.ncard_univ]
    have stock := R.territory_size
    omega
  obtain ⟨someVertex,_,remaining⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard room
  have nonempty : Nonempty ↥(Dᶜ) := ⟨⟨someVertex,remaining⟩⟩
  by_contra disconnected
  have pair : ∃ a b : ↥(Dᶜ),J.connectedComponentMk a≠J.connectedComponentMk b := by
    by_contra none
    apply disconnected
    refine { preconnected := ?_, nonempty := nonempty }
    intro a b
    apply ConnectedComponent.exact
    by_contra different
    exact none ⟨a,b,different⟩
  obtain ⟨u,v,neq⟩ := pair
  have select : ∃ a b : ↥(Dᶜ),J.connectedComponentMk a≠J.connectedComponentMk b ∧
      (∀ z : ↥(Dᶜ),J.connectedComponentMk z=J.connectedComponentMk a → z.val.val≠R.gate) := by
    by_cases lost : gate∈D
    · refine ⟨u,v,neq,?_⟩
      intro z _ equal
      have same : z.val=gate := Subtype.ext equal
      exact z.property (same.symm ▸ lost)
    let anchor : ↥(Dᶜ) := ⟨gate,lost⟩
    have avoid (a : ↥(Dᶜ)) (off : J.connectedComponentMk a≠J.connectedComponentMk anchor) :
        ∀ z : ↥(Dᶜ),J.connectedComponentMk z=J.connectedComponentMk a → z.val.val≠R.gate := by
      intro z atA equal
      have same : z=anchor := Subtype.ext (Subtype.ext equal)
      exact off (atA.symm.trans (congrArg J.connectedComponentMk same))
    by_cases uAway : J.connectedComponentMk u≠J.connectedComponentMk anchor
    · exact ⟨u,v,neq,avoid u uAway⟩
    have vAway : J.connectedComponentMk v≠J.connectedComponentMk anchor := by
      intro h
      exact neq ((not_ne_iff.1 uAway).trans h.symm)
    exact ⟨v,u,Ne.symm neq,avoid v vAway⟩
  obtain ⟨a,b,distinct,avoids⟩ := select
  let C := J.connectedComponentMk a
  let A : Set V := {x | ∃ h : x∈R.territory,∃ live : (⟨x,h⟩ : R.territory)∉D,
    J.connectedComponentMk ⟨⟨x,h⟩,live⟩=C}
  have some : A.Nonempty := ⟨a.val.val,a.val.property,a.property,rfl⟩
  have subset : A⊆R.interior := by
    intro x then_
    obtain ⟨h,live,comp⟩ := then_
    exact (Set.mem_insert_iff.1 h).resolve_left (avoids ⟨⟨x,h⟩,live⟩ comp)
  have moves (x : V) (inA : x∈A) (y : V) (edge : G.Adj x y) :
      y∈A ∨ ∃ h : y∈R.territory,(⟨y,h⟩ : R.territory)∈D := by
    have xInside := subset inA
    obtain ⟨host,safe,location⟩ := inA
    have yHost : y∈R.territory := by
      rcases R.boundary x xInside y edge with inside|atGate
      · exact Set.mem_insert_of_mem _ inside
      · exact Set.mem_insert_iff.2 (Or.inl atGate)
    by_cases removed : (⟨y,yHost⟩ : R.territory)∈D
    · exact Or.inr ⟨yHost,removed⟩
    have link : J.Adj ⟨⟨x,host⟩,safe⟩ ⟨⟨y,yHost⟩,removed⟩ := edge
    exact Or.inl ⟨yHost,removed,(ConnectedComponent.connectedComponentMk_eq_of_adj link).symm.trans location⟩
  rcases ((Set.ncard_le_one_iff_eq (Set.toFinite D)).1 few) with empty|⟨s,single⟩
  · have stable {x y : V} (inside : x∈A) (edge : G.Adj x y) : y∈A := by
      rcases moves x inside y edge with live|⟨_,gone⟩
      · exact live
      · simp [empty] at gone
    exact R.gateOut (subset (SeparatorGeometry.closed_side
      connected A (show a.val.val∈A from ⟨a.val.property,a.property,rfl⟩) stable R.gate))
  have cut : s.val∉A := by
    rintro ⟨h,live,_⟩
    apply live
    have equal : (⟨s.val,h⟩ : R.territory)=s := Subtype.ext rfl
    simp [equal,single]
  let shorter : Region G far :=
    ⟨A,s.val,some,cut,fun h => R.farOut (subset h),by
      intro x here y edge
      rcases moves x here y edge with remains|⟨h,deleted⟩
      · exact Or.inl remains
      · have equal : (⟨y,h⟩ : R.territory)=s := by simpa only [single,Set.mem_singleton_iff] using deleted
        exact Or.inr (congrArg Subtype.val equal)⟩
  have strict : A⊂R.interior := by
    apply Set.ssubset_iff_subset_ne.2 ⟨subset,?_⟩
    intro equal
    by_cases atGate : s.val=R.gate
    · have bIn : b.val.val∈R.interior := by
        apply (Set.mem_insert_iff.1 b.val.property).resolve_left
        intro h
        have same : b.val=s := Subtype.ext (h.trans atGate.symm)
        exact b.property (by simp [single,same])
      obtain ⟨bh,blive,comp⟩ : b.val.val∈A := equal.symm ▸ bIn
      exact distinct (by exact comp.symm)
    · exact cut (equal.symm ▸ (Set.mem_insert_iff.1 s.property).resolve_left atGate)
  exact (not_lt_of_ge (minimal shorter)) (Set.ncard_lt_ncard strict)

/-- Select a smallest actual terminal side away from the target. -/
theorem recruit {V : Type u} [Finite V] (G : SimpleGraph V) (far : V)
    (connected : G.Connected) (other : ∃ x : V,x≠far) : Nonempty (EndRegion G far) := by
  classical
  obtain ⟨x,distinct⟩ := other
  let allButFar : Region G far :=
    ⟨{far}ᶜ,far,⟨x,distinct⟩,by simp,by simp,by
      intro v hv w edge
      by_cases same : w=far
      · exact Or.inr same
      · exact Or.inl same⟩
  let permits (n : Nat) : Prop := ∃ R : Region G far,R.interior.ncard=n
  have existsRegion : ∃ n,permits n := ⟨allButFar.interior.ncard,allButFar,rfl⟩
  obtain ⟨R,size⟩ := Nat.find_spec existsRegion
  have first (T : Region G far) : R.interior.ncard≤T.interior.ncard := by
    rw [size]
    exact Nat.find_min' existsRegion ⟨T,rfl⟩
  exact ⟨⟨R,minimal_robust connected R first⟩⟩

#check recruit
#print axioms recruit

end Erdos556External.RootedEndRegion
