module
import all Erdos556External.TwoPathExtension
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Erdos556External.C33Universal
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

/-- In a group of four consecutive positions, either at most one of the
three rows is active, or all hits occur in the same column. At saturation
each group contains a hit of each row. -/
theorem saturated {p : Nat} (limit : p≤30) (hit : Fin 3 → Fin (p+1) → Prop)
    (heavy : ∀ i, 8 ≤ (Finset.univ.filter (hit i)).card)
    (sparse : ∀ i a b, hit i a → hit i b → a.val+1≠b.val)
    (same : ∀ i j, i≠j → ∀ a b, hit i a → hit j b → a.val/4=b.val/4 → a=b) :
    ∀ i (b : Fin 8), ∃ a,hit i a ∧ a.val/4=b.val := by
  classical
  let slot (a : Fin (p+1)) : Fin 8 := ⟨a.val/4,by omega⟩
  let row (i : Fin 3) (b : Fin 8) :=
    Finset.univ.filter (fun a : Fin (p+1) => hit i a ∧ slot a=b)
  have entry (i b a) : a∈row i b ↔ hit i a ∧ slot a=b := by simp [row]
  have cap (i b) : (row i b).card≤2 := by
    let half (a : Fin (p+1)) : Fin 2 := ⟨a.val%4/2,by omega⟩
    have inj : Set.InjOn half ↑(row i b) := by
      intro a ha c hc eq
      obtain ⟨x,u⟩:=(entry i b a).mp ha
      obtain ⟨y,v⟩:=(entry i b c).mp hc
      have r : a.val/4=c.val/4 := congrArg Fin.val (u.trans v.symm)
      have t : a.val%4/2=c.val%4/2 := congrArg Fin.val eq
      have := sparse i a c x y
      have := sparse i c a y x
      exact Fin.ext (by omega)
    have count := (Finset.card_image_of_injOn inj).symm.trans_le
      (Finset.card_le_univ (row i b |>.image half))
    simpa using count
  have pair (i j : Fin 3) (diff : i≠j) (b : Fin 8) (nonzero : 0<(row j b).card) :
      (row i b).card≤1 := by
    obtain ⟨c,hc⟩ := Finset.card_pos.mp nonzero
    obtain ⟨y,v⟩ := (entry j b c).mp hc
    have sub : row i b⊆{c} := by
      intro a ha
      obtain ⟨x,u⟩ := (entry i b a).mp ha
      exact Finset.mem_singleton.mpr (same i j diff a c x y (congrArg Fin.val (u.trans v.symm)))
    simpa using Finset.card_le_card sub
  let total (b : Fin 8) := ∑ i, (row i b).card
  have byBlock (b) : total b≤3 ∧ (total b=3 → ∀ i,0<(row i b).card) := by
    have a:=cap 0 b
    have c:=cap 1 b
    have e:=cap 2 b
    have :=pair 0 1 (by decide) b
    have :=pair 0 2 (by decide) b
    have :=pair 1 0 (by decide) b
    have :=pair 1 2 (by decide) b
    have :=pair 2 0 (by decide) b
    have :=pair 2 1 (by decide) b
    unfold total
    have three : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide
    rw [three,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    constructor
    · omega
    intro eq i
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> omega
  have byRow (i) : 8 ≤ ∑ b, (row i b).card := by
    have all : (Finset.univ.filter (hit i)) ⊆ Finset.univ.biUnion (row i) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨slot x,Finset.mem_univ _,(entry i _ _).mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩⟩
    exact (heavy i).trans ((Finset.card_le_card all).trans Finset.card_biUnion_le)
  have all : 24 ≤ ∑ b,total b := by
    unfold total
    rw [Finset.sum_comm]
    have mass:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>byRow i)
    simpa using mass
  intro i b
  have eq : total b=3 := by
    by_contra ne
    have strict := Finset.sum_lt_sum (s:=Finset.univ) (f:=total) (g:=fun _=>3)
      (fun j _=>(byBlock j).1) ⟨b,Finset.mem_univ _,lt_of_le_of_ne (byBlock b).1 ne⟩
    simp at strict
    omega
  obtain ⟨a,h⟩:=Finset.card_pos.mp ((byBlock b).2 eq i)
  obtain ⟨h,r⟩:=(entry i b a).mp h
  exact ⟨a,h,congrArg Fin.val r⟩
#print axioms saturated
end Erdos556External.C33Universal
