module
import all C7ScarceColourThirteen
import Mathlib.Data.Fin.VecNotation
namespace Erdos556External.C7TenLayout
open Erdos556
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
abbrev Label := Fin 4 ⊕ Fin 3
def Safe (d : Fin 3 → Fin 5) (i j : Fin 3) : Label → Label → Prop
 | .inl a, .inl b => a≠b
 | .inl a, .inr b => a.val≠(d b).val
 | .inr b, .inl a => a.val≠(d b).val
 | .inr a, .inr b => (a=i ∧ b=j) ∨ (a=j ∧ b=i)

instance (d : Fin 3 → Fin 5) (i j : Fin 3) (x y : Label) : Decidable (Safe d i j x y) := by
  cases x <;> cases y <;> unfold Safe <;> infer_instance

private def paths : Fin 25 → Fin 7 → Label := ![![.inl 0, .inr 1, .inl 3, .inr 0, .inl 2, .inl 1, .inr 2], ![.inl 0, .inl 3, .inr 2, .inl 2, .inr 1, .inl 1, .inr 0], ![.inl 0, .inr 0, .inl 3, .inl 2, .inr 1, .inl 1, .inr 2], ![.inl 0, .inr 0, .inl 1, .inl 2, .inr 2, .inl 3, .inr 1], ![.inl 0, .inl 1, .inr 1, .inl 2, .inr 0, .inl 3, .inr 2], ![.inl 0, .inl 3, .inr 1, .inl 2, .inr 0, .inl 1, .inr 2], ![.inl 0, .inl 3, .inr 0, .inl 2, .inr 2, .inl 1, .inr 1], ![.inl 0, .inr 1, .inl 3, .inr 0, .inl 1, .inl 2, .inr 2], ![.inl 0, .inr 1, .inl 3, .inl 2, .inr 0, .inl 1, .inr 2], ![.inl 0, .inr 0, .inl 3, .inr 2, .inl 1, .inl 2, .inr 1], ![.inl 0, .inl 3, .inr 2, .inl 1, .inr 1, .inl 2, .inr 0], ![.inl 0, .inr 1, .inr 0, .inl 3, .inl 2, .inl 1, .inr 2], ![.inl 0, .inr 1, .inr 0, .inl 3, .inl 1, .inl 2, .inr 2], ![.inl 0, .inr 1, .inr 0, .inl 2, .inl 3, .inl 1, .inr 2], ![.inl 0, .inr 1, .inl 3, .inl 2, .inl 1, .inr 0, .inr 2], ![.inl 0, .inr 1, .inl 3, .inl 1, .inl 2, .inr 0, .inr 2], ![.inl 0, .inr 1, .inl 2, .inl 3, .inl 1, .inr 0, .inr 2], ![.inl 0, .inr 1, .inl 1, .inl 3, .inr 0, .inl 2, .inr 2], ![.inl 0, .inr 0, .inl 3, .inl 2, .inl 1, .inr 2, .inr 1], ![.inl 0, .inr 0, .inl 3, .inl 1, .inl 2, .inr 2, .inr 1], ![.inl 0, .inr 0, .inl 2, .inl 3, .inl 1, .inr 2, .inr 1], ![.inl 0, .inl 3, .inr 2, .inl 1, .inr 0, .inl 2, .inr 1], ![.inl 0, .inl 2, .inr 2, .inr 1, .inl 1, .inr 0, .inl 3], ![.inl 0, .inl 2, .inr 2, .inr 0, .inl 1, .inr 1, .inl 3], ![.inl 0, .inl 2, .inr 2, .inl 1, .inr 1, .inr 0, .inl 3]]

private def Covers (a b c : Fin 5) (i j : Fin 3) (s : Fin 25) : Prop :=
  Function.Injective (paths s) ∧ ∀ k,Safe ![a,b,c] i j (paths s k) (paths s (Erdos556.next k))

private instance (a b c : Fin 5) (i j : Fin 3) (s : Fin 25) : Decidable (Covers a b c i j s) := by
  unfold Covers Function.Injective
  infer_instance

private theorem routine : ∀ a b c : Fin 5, ¬ (a=b ∧ b=c ∧ a.val<4) →
    ∃ s, Covers a b c 0 0 s := by decide +kernel
private theorem aligned : ∀ a : Fin 5,a.val<4 → ∀ i j : Fin 3,i≠j →
    ∃ s, Covers a a a i j s := by decide +kernel

theorem arrange (d : Fin 3 → Fin 5) (i j : Fin 3)
    (pair : (∀ x,d x=d 0) → (d 0).val<4 → i≠j) :
    ∃ p : Fin 7 ↪ Label,∀ k,Safe d i j (p k) (p (Erdos556.next k)) := by
  have same : (![d 0,d 1,d 2] : Fin 3 → Fin 5)=d := by
    funext i
    have cases3 : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2) i
    rcases cases3 with rfl|rfl|rfl <;> rfl
  have finish (s : Fin 25) (proof : Covers (d 0) (d 1) (d 2) i j s) :
      ∃ p : Fin 7 ↪ Label,∀ k,Safe d i j (p k) (p (Erdos556.next k)) := by
    refine ⟨⟨paths s,proof.1⟩,?_⟩
    have e := proof.2
    rw [same] at e
    exact e
  by_cases forced : d 0=d 1 ∧ d 1=d 2 ∧ (d 0).val<4
  · have h : ∀ x,d x=d 0 := by
      intro x
      have options : x=0 ∨ x=1 ∨ x=2 := by omega
      rcases options with rfl|rfl|rfl
      · rfl
      · exact forced.1.symm
      · exact (forced.1.trans forced.2.1).symm
    obtain ⟨s,hs⟩ := aligned (d 0) forced.2.2 i j (pair h forced.2.2)
    exact finish s (by rw [h 1,h 2];exact hs)
  obtain ⟨s,hs⟩ := routine (d 0) (d 1) (d 2) forced
  apply finish s
  refine ⟨hs.1,?_⟩
  intro k
  have ne : paths s k≠paths s (Erdos556.next k) :=
    fun eq=>(by decide +kernel : ∀ k : Fin 7,k≠Erdos556.next k) k (hs.1 eq)
  have edge := hs.2 k
  generalize paths s k=x, paths s (Erdos556.next k)=y at ne edge ⊢
  cases x <;> cases y
  · exact edge
  · exact edge
  · exact edge
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (ne rfl).elim

#print axioms arrange
end Erdos556External.C7TenLayout
