module
import all Erdos556External.ClosureContactFidelity

/-! Private #556, Christian Hissibini. Necessary actual secondary contact
for the common KR4.4 geometric consumer. Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxSynthPendingDepth 256 in
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 0 in
private theorem secondary_common_bits :
    ∀ (u0 u1 u2 u3 a0 a1 a2 a3 b0 b1 b2 b3 : Bool) (z : Fin 4),
      covers_path u0 u1 u2 u3 → covers_path a0 a1 a2 a3 → covers_path b0 b1 b2 b3 →
      (bit u0 u1 u2 u3 z && bit a0 a1 a2 a3 z)=true →
      (bit u0 u1 u2 u3 z && bit b0 b1 b2 b3 z)=true →
      (∀ i : Fin 4,(bit u0 u1 u2 u3 i && bit a0 a1 a2 a3 i)=true ∨
        (bit u0 u1 u2 u3 i && bit b0 b1 b2 b3 i)=true → i=z) →
      ∃ w : Fin 4,w≠z ∧ (bit a0 a1 a2 a3 w && bit b0 b1 b2 b3 w)=true := by
  decide

theorem Prepared.secondary_common_tail {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z) :
    ∃ w : Fin 4,w≠z ∧ P.commonTail (P.window.outer 0) (P.window.outer (Fin.last P.window.anchors)) w := by
  have bits := secondary_common_bits
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1)
    (P.blueContact (P.window.outer 0) 2) (P.blueContact (P.window.outer 0) 3)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 3) z
    (P.contact_covers_path covers u inside)
    (P.contact_covers_path covers _ (P.window.outer_mem 0))
    (P.contact_covers_path covers _ (P.window.outer_mem _))
    ((P.commonTail_iff_bits _ _ _).mp first) ((P.commonTail_iff_bits _ _ _).mp last)
    (by
      intro i either
      apply unique i
      rcases either with left | right
      · exact Or.inl ((P.commonTail_iff_bits _ _ _).mpr left)
      · exact Or.inr ((P.commonTail_iff_bits _ _ _).mpr right))
  obtain ⟨w,different,common⟩ := bits
  exact ⟨w,different,(P.commonTail_iff_bits _ _ _).mpr common⟩

theorem Prepared.contact_code_not_blue {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (absent : codeBit code i=false) :
    ¬(if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  intro edge
  have value := (P.blueContact_true w i).mpr edge
  rw [P.blueContact_code,equal,absent] at value
  contradiction

#check Prepared.secondary_common_tail
end Erdos556External.AlternatingCycleWindow
