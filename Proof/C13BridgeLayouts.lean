module
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. Explicit circular orders for
joining two cliques with common neighbours. The certificates check
only the displayed positions of the thirteen vertices. -/
namespace Erdos556External.C13BridgeLayouts

open Erdos556
set_option autoImplicit false

abbrev Position (a b w : Nat) := Fin a ⊕ (Fin b ⊕ Fin w)

def first {a b w : Nat} (i : Fin a) : Position a b w := .inl i
def second {a b w : Nat} (i : Fin b) : Position a b w := .inr (.inl i)
def bridge {a b w : Nat} (i : Fin w) : Position a b w := .inr (.inr i)

def good {a b w : Nat} : Position a b w→Position a b w→Bool
  | .inl _,.inl _ | .inr (.inl _),.inr (.inl _) => true
  | .inr (.inr _),.inr (.inr _) => false
  | .inl _,.inr (.inl _) | .inr (.inl _),.inl _ => false
  | _,_ => true

structure Layout (a b w : Nat) where
  order : Fin 13 ↪ Position a b w
  links : ∀ i,good (order i) (order (next i))

def witnessCount (a b : Nat) : Nat := max 1 (12-a-b)+1

theorem layout (a b : Nat) (aMin : 4≤a) (aMax : a≤7) (bMin : 4≤b) (bMax : b≤7) :
    Nonempty (Layout a b (witnessCount a b)) := by
  have left : a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  have right : b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases left with rfl|rfl|rfl|rfl <;> rcases right with rfl|rfl|rfl|rfl
  · change Nonempty (Layout 4 4 5)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, bridge 0, second 0, bridge 1, second 1, bridge 2, second 2, bridge 3, second 3, bridge 4],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 4 5 4)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, bridge 0, second 0, bridge 1, second 1, bridge 2, second 2, second 3, second 4, bridge 3],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 4 6 3)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, bridge 0, second 0, bridge 1, second 1, second 2, second 3, second 4, second 5, bridge 2],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 4 7 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, bridge 0, second 0, second 1, second 2, second 3, second 4, second 5, second 6, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 5 4 4)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, bridge 0, second 0, bridge 1, second 1, bridge 2, second 2, second 3, bridge 3],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 5 5 3)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, bridge 0, second 0, bridge 1, second 1, second 2, second 3, second 4, bridge 2],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 5 6 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, bridge 0, second 0, second 1, second 2, second 3, second 4, second 5, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 5 7 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, bridge 0, second 0, second 1, second 2, second 3, second 4, second 5, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 6 4 3)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, bridge 0, second 0, bridge 1, second 1, second 2, second 3, bridge 2],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 6 5 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, bridge 0, second 0, second 1, second 2, second 3, second 4, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 6 6 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, bridge 0, second 0, second 1, second 2, second 3, second 4, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 6 7 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, bridge 0, second 0, second 1, second 2, second 3, second 4, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 7 4 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, first 6, bridge 0, second 0, second 1, second 2, second 3, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 7 5 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, first 6, bridge 0, second 0, second 1, second 2, second 3, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 7 6 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, first 6, bridge 0, second 0, second 1, second 2, second 3, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩
  · change Nonempty (Layout 7 7 2)
    exact ⟨⟨⟨![first 0, first 1, first 2, first 3, first 4, first 5, first 6, bridge 0, second 0, second 1, second 2, second 3, bridge 1],by decide +kernel⟩,by decide +kernel⟩⟩

def label {a b w : Nat} (A : Fin a↪Fin 49) (B : Fin b↪Fin 49) (W : Fin w↪Fin 49) :
    Position a b w → Fin 49 :=
  Sum.elim A (Sum.elim B W)

theorem distinct {a b w : Nat} (A : Fin a↪Fin 49) (B : Fin b↪Fin 49) (W : Fin w↪Fin 49)
    (ab : ∀ i j,A i≠B j) (aw : ∀ i j,A i≠W j) (bw : ∀ i j,B i≠W j) :
    Function.Injective (label A B W) := by
  rintro (i|(i|i)) (j|(j|j)) h
  · exact congrArg first (A.injective h)
  · exact (ab i j h).elim
  · exact (aw i j h).elim
  · exact (ab j i h.symm).elim
  · exact congrArg second (B.injective h)
  · exact (bw i j h).elim
  · exact (aw j i h.symm).elim
  · exact (bw j i h.symm).elim
  exact congrArg bridge (W.injective h)

theorem exhibits {a b w : Nat} (L : Layout a b w)
    (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (A : Fin a↪Fin 49) (B : Fin b↪Fin 49) (W : Fin w↪Fin 49)
    (ab : ∀ i j,A i≠B j) (aw : ∀ i j,A i≠W j) (bw : ∀ i j,B i≠W j)
    (cliqueA : ∀ i j,i≠j→colour (A i) (A j)=c)
    (cliqueB : ∀ i j,i≠j→colour (B i) (B j)=c)
    (attachA : ∀ i j,colour (W i) (A j)=c) (attachB : ∀ i j,colour (W i) (B j)=c) :
    MonochromaticCycle 13 colour := by
  have legal : ∀ x y : Position a b w,x≠y → good x y → colour (label A B W x) (label A B W y)=c := by
    rintro (i|(i|i)) (j|(j|j)) ne allowed
    · exact cliqueA i j (fun eq=>ne (congrArg first eq))
    · cases allowed
    · exact (symm _ _).trans (attachA j i)
    · cases allowed
    · exact cliqueB i j (fun eq=>ne (congrArg second eq))
    · exact (symm _ _).trans (attachB j i)
    · exact attachA i j
    · exact attachB i j
    cases allowed
  exact ⟨label A B W ∘ L.order,(distinct A B W ab aw bw).comp L.order.injective,c,fun i=>
    legal _ _ (fun eq=>next_ne (by decide : 2≤13) i (L.order.injective eq)) (L.links i)⟩

#print axioms layout
#print axioms exhibits
end Erdos556External.C13BridgeLayouts
