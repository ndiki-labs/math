module
public meta import Lean.PrivateName
import all C13Order49UsableNeighbors
import all C13Order48ShortSplice
import all C13Order48TwoConnectedRims

/-! At a good endpoint with a contact, every other endpoint with
a usable neighbour must use that same anchor. -/
namespace Erdos556External.C13Order49UsableCharges

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13BipartiteDefects C13Order49UsableNeighbors
open C12ShortCircumference (relation)
open C13Order47AttachmentSums
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

macro "charge49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47AttachmentSums name.getId))

abbrev Returns {m : Nat} (J : RamseyC9.Graph m) (x y : Fin m) :=
  C13Order48ShortSplice.SameSix J x y

private theorem anchor {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F))
    (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (avoid : ¬G.ContainsCycle 13) (bridge : 0<count P Q)
    {x y : Fin m} (routes : Returns (relation (G.induced F F.injective)) x y)
    {a : Fin 5} (xa : (relation G).Adj (P.vertices a) (F x)) :
    touches P (F y)⊆{a} ∧ charge Q F y=0 := by
  classical
  have eight := routes 8 (by decide) (by decide) (by decide)
  have ten := routes 10 (by decide) (by decide) (by decide)
  refine ⟨?_,?_⟩
  · intro b yb
    exact Finset.mem_singleton.mpr ((C13TerminalPentagonAnchors.coincide G P F pc avoid
      (Or.inl ⟨eight,ten⟩) xa ((touches_iff P _ _).mp yb)).symm)
  by_contra other
  obtain ⟨b,yb⟩ := (charge49% Erdos556External.C13Order47AttachmentSums.active)
    Q F (Nat.pos_of_ne_zero other)
  obtain ⟨u,v,edge⟩ := C13Order48TwoConnectedRims.aBridge G P Q bridge
  exact avoid (C13Order48ShortSplice.bridge G P Q F apart pc qc xa yb edge (.inl routes))

theorem bound {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F))
    (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (bridge : 0<count P Q) (W U B : Finset (Fin m)) (insideU : U⊆W) (insideB : B⊆U)
    (paths : ∀ x∈B,∀ y∈U,x≠y→Returns (relation (G.induced F F.injective)) x y) :
    (∑ x∈W,(charge P F x+charge Q F x)) ≤
      max (4*(W.card-B.card)) (4*(W.card-U.card)+max U.card 4) := by
  classical
  let f (x : Fin m) := charge P F x+charge Q F x
  have fCap (x : Fin m) : f x≤4 :=
    Nat.add_le_add (cap G P F short pc x) (cap G Q F short qc x)
  by_cases zero : ∀ x∈B,f x=0
  · have bill := complement W B (insideB.trans insideU) f (fun x _=>fCap x)
    rw [Finset.sum_eq_zero zero,Nat.zero_add] at bill
    exact bill.trans (le_max_left _ _)
  push Not at zero
  obtain ⟨x,hx,paid⟩ := zero
  have atU : x∈U := insideB hx
  have sameAnchor (R S : Rim G 5)
      (apartRS : Disjoint (Set.range R.vertices) (Set.range S.vertices))
      (rc : Disjoint (Set.range R.vertices) (Set.range F))
      (sc : Disjoint (Set.range S.vertices) (Set.range F))
      (rs : 0<count R S) (pos : 0<charge R F x) :
      (∑ y∈U,(charge R F y+charge S F y))≤max U.card 4 := by
    obtain ⟨a,xa⟩ := (charge49% Erdos556External.C13Order47AttachmentSums.active) R F pos
    let g (y : Fin m) := charge R F y+charge S F y
    have each (y : Fin m) (hy : y∈U) (distinct : x≠y) :
        touches R (F y)⊆{a} ∧ charge S F y=0 :=
      anchor G R S F apartRS rc sc avoid rs (paths x hx y hy distinct) xa
    by_cases single : g x≤1
    · have all (y : Fin m) (hy : y∈U) : g y≤1 := by
        by_cases eq : x=y
        · simpa only [←eq] using single
        obtain ⟨sub,none⟩ := each y hy eq
        have size := Finset.card_le_card sub
        change charge R F y≤({a} : Finset (Fin 5)).card at size
        rw [Finset.card_singleton] at size
        change charge R F y+charge S F y≤1
        omega
      have h := (charge49% Erdos556External.C13Order47AttachmentSums.sum_limit) U g 1 all
      rw [Nat.one_mul] at h
      exact h.trans (le_max_left _ _)
    have none (y : Fin m) (hy : y∈U) (yx : y≠x) : g y=0 := by
      by_contra active
      obtain ⟨limit,noS⟩ := each y hy yx.symm
      have yes : 0<charge R F y := by
        change charge R F y+charge S F y≠0 at active
        omega
      obtain ⟨b,yb⟩ := (charge49% Erdos556External.C13Order47AttachmentSums.active) R F yes
      have reverse : Returns (relation (G.induced F F.injective)) y x := by
        intro l lo hi parity
        obtain ⟨path⟩ := paths x hx y hy yx.symm l lo hi parity
        exact ⟨path.reverse⟩
      obtain ⟨sub,empty⟩ := anchor G R S F apartRS rc sc avoid rs reverse yb
      have size := Finset.card_le_card sub
      change charge R F x≤({b} : Finset (Fin 5)).card at size
      rw [Finset.card_singleton] at size
      change ¬(charge R F x+charge S F x≤1) at single
      omega
    rw [(charge49% Erdos556External.C13Order47AttachmentSums.one_vertex) U g atU none]
    have first := cap G R F short rc x
    have second := cap G S F short sc x
    change charge R F x+charge S F x≤_
    omega
  have boundU : (∑ y∈U,f y)≤max U.card 4 := by
    by_cases pos : 0<charge P F x
    · exact sameAnchor P Q apart pc qc bridge pos
    have other : 0<charge Q F x := by
      change charge P F x+charge Q F x≠0 at paid
      omega
    rw [←C13RimCutContacts.symmetric Q P] at bridge
    simpa only [f,Nat.add_comm] using sameAnchor Q P apart.symm qc pc bridge other
  have bill := complement W U insideU f (fun x _=>fCap x)
  change (∑ x∈W,f x)≤_
  have capBill : (∑ x∈W,f x)≤4*(W.card-U.card)+max U.card 4 := by omega
  exact capBill.trans (le_max_right _ _)

#print axioms bound
end Erdos556External.C13Order49UsableCharges
