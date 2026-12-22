module
public meta import Lean.PrivateName
import all ShortOutsidePacking

namespace Erdos556External.C24WindowPacking
open SimpleGraph Erdos556External.TwoPathExtension
open scoped BigOperators
set_option autoImplicit false
universe u v

macro "c24PackingFact%" name:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ShortOutsidePacking name.getId))

theorem weighted {V : Type u} {A : Type v} [Fintype V] [Fintype A] (G : SimpleGraph V)
    (center : A→V) (d : A→Nat)
    (minimum : ∀ a,d a ≤ degree G.Adj (center a))
    (far : ∀ a b,a≠b → 3 ≤ G.dist (center a) (center b)) :
    (∑ a,(d a+1)) ≤ Fintype.card V := by
  classical
  let B (a : A) := (c24PackingFact% Erdos556External.ShortOutsidePacking.Ball) G (center a)
  let send (x : Σ a,B a) : V := x.2.val
  have inj : Function.Injective send := by
    rintro ⟨a,u⟩ ⟨b,v⟩ same
    by_cases eq : a=b
    · subst b
      exact congrArg (Sigma.mk a) (Subtype.ext same)
    exact ((c24PackingFact% Erdos556External.ShortOutsidePacking.ball_apart) (far a b eq) u v same).elim
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_sigma] at bound
  have pointwise (a : A) : d a+1 ≤ Fintype.card (B a) := by
    have count := (c24PackingFact% Erdos556External.ShortOutsidePacking.ball_size)
      (center a) (minimum a)
    rwa [Nat.card_eq_fintype_card] at count
  have chose := Finset.sum_le_sum (s:=Finset.univ) (fun a _=>pointwise a)
  exact chose.trans bound

private def gapPairs (p i radius : Nat) : Finset (Fin 8) :=
  Finset.univ.filter (fun k=>∃ j : Fin 16, j.val ≤ p ∧ j.val/2=k.val ∧
    (j.val+radius < i ∨ i+2+radius < j.val))

private theorem small_pairs :
    ∀ i : Fin 16, 1 ≤ i.val →
      (i.val+3 ≤ 14 → (gapPairs 14 i.val 5).card ≤ 4 ∧ (gapPairs 14 i.val 8).card ≤ 2) ∧
      (i.val+3 ≤ 15 → (gapPairs 15 i.val 4).card ≤ 4 ∧ (gapPairs 15 i.val 7).card ≤ 3) := by decide +kernel

theorem outside_band {p i radius : Nat} (short : p=14 ∨ p=15) (lo : 1 ≤ i) (hi : i+3 ≤ p)
    (rBound : (p=14 ∧ (radius=5 ∨ radius=8)) ∨ (p=15 ∧ (radius=4 ∨ radius=7)))
    (A : Fin (p+1)→Prop)
    (separate : ∀ x y,x.val+1=y.val → A x → ¬A y)
    (outside : ∀ j, A j → j.val+radius < i ∨ i+2+radius < j.val) :
    Nat.card {j // A j}≤(if radius=5 ∨ radius=4 then 4 else if p=14 then 2 else 3) := by
  classical
  have top : p ≤ 15 := by rcases short with rfl|rfl <;> decide
  let send (j : {j // A j}) : ↥(gapPairs p i radius) :=
    ⟨⟨j.val.val/2,by have h := j.val.isLt;omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨j.val.val,by have h:=j.val.isLt;omega⟩,
        by change j.val.val≤p; have h:=j.val.isLt;omega,rfl,outside j.val j.property⟩⟩⟩
  have one : Function.Injective send := by
    intro a b eq
    have h := congrArg (fun k : ↥(gapPairs p i radius)=>k.val.val) eq
    change a.val.val/2=b.val.val/2 at h
    by_cases same : a.val.val=b.val.val
    · exact Subtype.ext (Fin.ext same)
    exfalso
    by_cases order : a.val.val < b.val.val
    · exact separate a.val b.val (by omega) a.property b.property
    exact separate b.val a.val (by omega) b.property a.property
  have bound := Fintype.card_le_of_injective send one
  rw [Fintype.card_coe,←Nat.card_eq_fintype_card] at bound
  have checks := small_pairs ⟨i,by omega⟩ lo
  rcases rBound with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · exact bound.trans ((checks.1 hi).1)
  · exact bound.trans ((checks.1 hi).2)
  · exact bound.trans ((checks.2 hi).1)
  exact bound.trans ((checks.2 hi).2)

#print axioms weighted
#print axioms outside_band
end Erdos556External.C24WindowPacking
